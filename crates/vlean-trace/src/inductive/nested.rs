//! Expansion and restoration of nested inductive declarations: `elim_nested_inductive_fn` and
//! `elim_nested_inductive_result::restore_nested` of `kernel/inductive.cpp`.

use super::*;

use crate::expr::Store;

struct Auxiliary {
    /// The original container applied to its parameters, in the shared local context.
    nested: E,
    name: N,
    recipe: E,
    source_ctors: Vec<N>,
}

struct ExpandedBlock {
    types: Vec<ConstInfo>,
    ctors: Vec<ConstInfo>,
    auxiliary: Vec<Auxiliary>,
    params: Vec<E>,
    raw_ctors: Vec<E>,
}

struct Expansion<'a> {
    consts: &'a HashMap<N, ConstInfo>,
    names: &'a mut Vec<NameNode>,
    types: Vec<ConstInfo>,
    ctors: Vec<ConstInfo>,
    raw_ctors: Vec<E>,
    ctor_positions: HashMap<N, usize>,
    auxiliary: Vec<Auxiliary>,
    params: Vec<E>,
    lparams: Vec<N>,
    levels: Vec<L>,
    next_suffix: usize,
}

pub(crate) struct NestedCompilation {
    pub types: Vec<ConstInfo>,
    pub ctors: Vec<ConstInfo>,
    pub recs: Vec<ConstInfo>,
    pub public_recs: Vec<ConstInfo>,
    /// Unexpanded constructor types, in the private constructor array's order.
    pub raw_ctors: Vec<E>,
    pub recipes: Vec<(E, Vec<N>)>,
}

pub(crate) fn compile_for_recording(
    env: &mut Env,
    opts: Options,
    types: &[ConstInfo],
    ctors: &[ConstInfo],
    recs: &[ConstInfo],
) -> R<NestedCompilation> {
    let np = super::check_block_layout(types, ctors)?;
    let ExpandedBlock {
        types: mut expanded_types,
        ctors: mut expanded_ctors,
        auxiliary,
        raw_ctors,
        ..
    } = expand(env, types, ctors, np)?;
    check_nested_count(types, auxiliary.len())?;
    if auxiliary.is_empty() {
        return err("expected a nested inductive block");
    }
    let mut public_names: Vec<_> = types
        .iter()
        .map(|ty| intern(&mut env.names, NameNode::Str(ty.name, "rec".into())))
        .collect();
    for i in 1..=auxiliary.len() {
        public_names.push(intern(
            &mut env.names,
            NameNode::Str(types[0].name, format!("rec_{i}")),
        ));
    }
    let public_recs: Vec<_> = super::order_recursors(recs, &public_names)?
        .into_iter()
        .cloned()
        .collect();
    // Use a namespace absent from the entire exported name table, including later declarations.
    let mut suffix = env.names.len();
    let root = loop {
        let len = env.names.len();
        let root = intern(
            &mut env.names,
            NameNode::Str(0, format!("_vlean_nested_{suffix}")),
        );
        if env.names.len() != len {
            break root;
        }
        suffix += 1;
    };
    let mut names = HashMap::new();
    for (i, ty) in expanded_types.iter().enumerate() {
        let parent = intern(&mut env.names, NameNode::Num(root, i.to_string()));
        names.insert(ty.name, parent);
        let ConstKind::Induct { ctors, .. } = &ty.kind else {
            unreachable!()
        };
        for (j, &ctor) in ctors.iter().enumerate() {
            names.insert(
                ctor,
                intern(&mut env.names, NameNode::Num(parent, j.to_string())),
            );
        }
    }
    for c in expanded_types.iter_mut().chain(&mut expanded_ctors) {
        c.ty = env.store.replace_subterms(c.ty, |store, e| {
            let ExprNode::Const(name, levels) = store.node(e) else {
                return Ok(None);
            };
            Ok(names
                .get(&name)
                .map(|&new| store.mk(ExprNode::Const(new, levels))))
        })?;
        c.name = names[&c.name];
        match &mut c.kind {
            ConstKind::Induct { ctors, .. } => {
                for ctor in ctors {
                    *ctor = names[ctor];
                }
            }
            ConstKind::Ctor { induct, .. } => *induct = names[induct],
            _ => unreachable!(),
        }
    }
    let rec_names: Vec<_> = expanded_types
        .iter()
        .map(|ty| intern(&mut env.names, NameNode::Str(ty.name, "rec".into())))
        .collect();
    let generated = super::derive_members(
        env,
        opts,
        &expanded_types,
        &expanded_ctors,
        &rec_names,
        public_recs[0].lparams.first().copied(),
        0,
    );
    for name in names.values().chain(&rec_names) {
        env.consts.remove(name);
    }
    let mut generated = generated?;
    let recs = generated.split_off(expanded_types.len() + expanded_ctors.len());
    let ctors = generated.split_off(expanded_types.len());
    Ok(NestedCompilation {
        types: generated,
        ctors,
        recs,
        public_recs,
        raw_ctors,
        recipes: auxiliary
            .into_iter()
            .map(|a| (a.recipe, a.source_ctors))
            .collect(),
    })
}

pub(super) fn check(
    env: &mut Env,
    opts: Options,
    types: &[ConstInfo],
    ctors: &[ConstInfo],
    recs: &[ConstInfo],
) -> R<Outcome> {
    let num_params = super::check_block_layout(types, ctors)?;
    let originals: Vec<_> = types.iter().map(|t| t.name).collect();
    for c in types.iter().chain(ctors) {
        if env.store.has_fvar(c.ty) || env.store.has_loose_bvars(c.ty) {
            return err("declaration type has free or loose variables");
        }
        if env.store.any_subterm(c.ty, |node| {
            matches!(node, ExprNode::Const(name, _) | ExprNode::Proj(name, _, _) if reserved(&env.names, name))
        }) {
            return err("declaration uses the reserved _nested prefix");
        }
    }

    // Outside a nested specialization the ordinary kernel construction needs no rewriting.
    let has_candidate = ctors.iter().any(|c| {
        mentions(&env.store, c.ty, &originals)
            && env.store.any_subterm(c.ty, |node| {
                matches!(node, ExprNode::Const(n, _) if env.get(n).is_some_and(|c| matches!(c.kind, ConstKind::Induct { .. })))
            })
    });
    if !has_candidate {
        check_nested_count(types, 0)?;
        return super::check_block(env, opts, types, ctors, recs).map(|()| Outcome::Checked);
    }

    let checkpoint = env.store.checkpoint();
    let name_count = env.names.len();
    let quot_initialized = env.quot_initialized;
    let expanded = expand_and_check(env, opts, types, ctors, recs, num_params);
    // The transformation is private. Public constants always refer to the original export nodes.
    env.names.truncate(name_count);
    // A test-only capture of the generated members keeps their scratch nodes alive.
    if !lenient::capturing() {
        env.store.rollback(checkpoint);
    }
    env.quot_initialized = quot_initialized;
    if expanded? {
        for member in types.iter().chain(ctors).chain(recs) {
            env.add(member.clone());
        }
        Ok(Outcome::NestedChecked)
    } else {
        super::check_block(env, opts, types, ctors, recs).map(|()| Outcome::Checked)
    }
}

fn check_nested_count(types: &[ConstInfo], count: usize) -> R<()> {
    if !lenient::skip(Check::ExportedMembers) && types.iter().any(
        |t| !matches!(t.kind, ConstKind::Induct { num_nested, .. } if num_nested as usize == count),
    ) {
        return err("exported nested type count differs from the generated one");
    }
    Ok(())
}

/// Derive the temporary declaration. The caller owns the scratch store and names.
fn expand(
    env: &mut Env,
    types: &[ConstInfo],
    ctors: &[ConstInfo],
    num_params: u32,
) -> R<ExpandedBlock> {
    let nparams = num_params as usize;
    let lparams = types[0].lparams.clone();
    let levels = lparams.iter().map(|&p| env.store.levels.param(p)).collect();
    let (_, params) = open_binders(&mut env.store, types[0].ty, nparams, false)?;
    let mut expansion = Expansion {
        consts: &env.consts,
        names: &mut env.names,
        types: types.to_vec(),
        ctors: ctors.to_vec(),
        raw_ctors: ctors.iter().map(|c| c.ty).collect(),
        ctor_positions: ctors.iter().enumerate().map(|(i, c)| (c.name, i)).collect(),
        auxiliary: Vec::new(),
        params,
        lparams,
        levels,
        next_suffix: 1,
    };
    expansion.rewrite_constructors(&mut env.store)?;
    Ok(ExpandedBlock {
        types: expansion.types,
        ctors: expansion.ctors,
        auxiliary: expansion.auxiliary,
        params: expansion.params,
        raw_ctors: expansion.raw_ctors,
    })
}

fn expand_and_check(
    env: &mut Env,
    opts: Options,
    types: &[ConstInfo],
    ctors: &[ConstInfo],
    recs: &[ConstInfo],
    num_params: u32,
) -> R<bool> {
    let uniform = super::new_admission(env, opts, types, ctors)?.check_uniform_ind_occs();
    super::checked(Check::UniformOccurrences, uniform)?;
    let ExpandedBlock {
        types: expanded_types,
        ctors: expanded_ctors,
        auxiliary: nested,
        params,
        ..
    } = expand(env, types, ctors, num_params)?;
    let count = nested.len();
    check_nested_count(types, count)?;
    if count == 0 {
        return Ok(false);
    }
    let rec_names: Vec<_> = expanded_types
        .iter()
        .map(|t| intern(&mut env.names, NameNode::Str(t.name, "rec".into())))
        .collect();
    let mut restored_rec_names = rec_names[..types.len()].to_vec();
    for i in 1..=count {
        let suffix = format!("rec_{i}");
        restored_rec_names.push(intern(&mut env.names, NameNode::Str(types[0].name, suffix)));
    }
    let ordered_recs = super::order_recursors(recs, &restored_rec_names)?;
    let added: Vec<_> = expanded_types
        .iter()
        .chain(&expanded_ctors)
        .map(|c| c.name)
        .chain(rec_names.iter().copied())
        .collect();
    let mut seen = HashSet::new();
    if added
        .iter()
        .any(|&n| !seen.insert(n) || env.get(n).is_some())
    {
        return err("nested expansion has a conflicting member name");
    }
    let quot_initialized = env.quot_initialized;
    let result = super::derive_members(
        env,
        opts,
        &expanded_types,
        &expanded_ctors,
        &rec_names,
        ordered_recs[0].lparams.first().copied(),
        count as u32,
    );
    for n in added {
        env.consts.remove(&n);
    }
    env.quot_initialized = quot_initialized;
    let members = result?;
    let all: Vec<_> = types.iter().map(|c| c.name).collect();
    let rec_map: HashMap<_, _> = rec_names
        .iter()
        .zip(&restored_rec_names)
        .skip(types.len())
        .map(|(&a, &b)| (a, b))
        .collect();
    let aux_types: HashMap<_, _> = nested
        .iter()
        .map(|entry| (entry.name, entry.nested))
        .collect();
    let mut aux_ctors = HashMap::new();
    for ctor in &expanded_ctors[ctors.len()..] {
        let ConstKind::Ctor { induct, .. } = ctor.kind else {
            unreachable!("expanded constructor");
        };
        let template = aux_types[&induct];
        let head = env.store.app_fn(template);
        let ExprNode::Const(container, _) = env.store.node(head) else {
            unreachable!("nested container head");
        };
        let original = replace_prefix(&mut env.names, ctor.name, induct, container);
        aux_ctors.insert(ctor.name, (original, template));
    }
    let mut restore = Restore {
        store: &mut env.store,
        params: &params,
        types: &aux_types,
        ctors: &aux_ctors,
        recs: &rec_map,
    };
    let (generated_types, rest) = members.split_at(expanded_types.len());
    let (generated_ctors, generated_recs) = rest.split_at(expanded_ctors.len());
    for (g, expected) in generated_types.iter().zip(types) {
        let mut actual = g.clone();
        let ConstKind::Induct { all: members, .. } = &mut actual.kind else {
            unreachable!()
        };
        members.clone_from(&all);
        super::compare_member(&env.names, expected, &actual)?;
    }
    for (g, expected) in generated_ctors.iter().zip(ctors) {
        let mut actual = g.clone();
        actual.ty = restore.term(g.ty, false)?;
        super::compare_member(&env.names, expected, &actual)?;
    }
    for (g, expected) in generated_recs.iter().zip(ordered_recs) {
        let mut actual = g.clone();
        actual.name = rec_map.get(&g.name).copied().unwrap_or(g.name);
        actual.ty = restore.term(g.ty, true)?;
        let ConstKind::Rec {
            all: members,
            rules,
            ..
        } = &mut actual.kind
        else {
            unreachable!()
        };
        members.clone_from(&all);
        for rule in rules {
            if let Some((original, _)) = aux_ctors.get(&rule.ctor) {
                rule.ctor = *original;
            }
            rule.rhs = restore.term(rule.rhs, true)?;
        }
        super::compare_member(&env.names, expected, &actual)?;
    }

    // Only the original environment is visible during the safety checks after restoration.
    for member in types.iter().chain(ctors).chain(recs) {
        env.add(member.clone());
    }
    let result = (|| {
        let mut tc = TypeChecker::new(env, opts);
        for aux in nested {
            tc.check(aux.nested, &types[0].lparams)?;
        }
        for c in ctors.iter().chain(recs) {
            tc.check_constant_val(c)?;
            if let ConstKind::Rec { rules, .. } = &c.kind {
                for rule in rules {
                    tc.check(rule.rhs, &c.lparams)?;
                }
            }
        }
        Ok(true)
    })();
    for member in types.iter().chain(ctors).chain(recs) {
        env.consts.remove(&member.name);
    }
    match result {
        Err(_) if lenient::skip(Check::RestoredMembers) => Ok(true),
        result => result,
    }
}

impl Expansion<'_> {
    fn rewrite_constructors(&mut self, store: &mut Store) -> R<()> {
        let mut i = 0;
        while i < self.types.len() {
            let ConstKind::Induct { ctors, .. } = &self.types[i].kind else {
                unreachable!("inductive block layout checked");
            };
            for name in ctors.clone() {
                let j = self.ctor_positions[&name];
                let (body, params) =
                    open_binders(store, self.ctors[j].ty, self.params.len(), false)?;
                let body = store
                    .replace_subterms(body, |store, e| self.replace_nested(store, &params, e))?;
                self.ctors[j].ty = bind(store, &params, body, true);
            }
            i += 1;
        }
        Ok(())
    }

    fn replace_nested(&mut self, store: &mut Store, params: &[E], e: E) -> R<Option<E>> {
        if !matches!(store.node(e), ExprNode::App(..)) {
            return Ok(None);
        }
        let head = store.app_fn(e);
        let ExprNode::Const(name, lvls) = store.node(head) else {
            return Ok(None);
        };
        let Some(ConstInfo {
            kind: ConstKind::Induct {
                num_params, all, ..
            },
            ..
        }) = self.consts.get(&name)
        else {
            return Ok(None);
        };
        let args = store.app_args(e);
        let Some((container_params, indices)) = args.split_at_checked(*num_params as usize) else {
            return Ok(None);
        };
        let members = self.types.iter().map(|t| t.name).collect::<Vec<_>>();
        if !container_params
            .iter()
            .any(|&a| mentions(store, a, &members))
        {
            return Ok(None);
        }
        if container_params.iter().any(|&a| store.has_loose_bvars(a))
            && !lenient::skip(Check::NestedLooseBound)
        {
            return err("nested inductive parameters cannot contain local variables");
        }
        let applied = store.apps(head, container_params);
        let canonical = rebind(store, applied, params, &self.params);
        let target = if let Some(entry) = self.auxiliary.iter().find(|e| e.nested == canonical) {
            entry.name
        } else {
            let levels = store.llist(lvls).to_vec();
            let mut target = None;
            for &sibling in all {
                let specialized =
                    self.copy_container(store, sibling, &levels, params, container_params)?;
                if sibling == name {
                    target = Some(specialized);
                }
            }
            target.ok_or_else(|| {
                KernelError::operational("nested container is missing from its mutual block".into())
            })?
        };
        let aux = store.cnst(target, &self.levels);
        let aux = store.apps(aux, params);
        Ok(Some(store.apps(aux, indices)))
    }

    fn copy_container(
        &mut self,
        store: &mut Store,
        name: N,
        levels: &[L],
        params: &[E],
        container_params: &[E],
    ) -> R<N> {
        let Some(info) = self.consts.get(&name) else {
            return err("missing mutual member of nested container");
        };
        let ConstKind::Induct {
            ctors, num_params, ..
        } = &info.kind
        else {
            return err("nested container's mutual member is not an inductive type");
        };
        if info.lparams.len() != levels.len() || *num_params as usize != container_params.len() {
            return err("nested container has inconsistent parameters");
        }
        let template = store.cnst(name, levels);
        let template = store.apps(template, container_params);
        let recipe = bind(store, params, template, false);
        let nested = rebind(store, template, params, &self.params);
        let prefix = intern(self.names, NameNode::Str(0, "_nested".into()));
        let base = replace_prefix(self.names, name, 0, prefix);
        let aux = loop {
            let next = self.next_suffix;
            self.next_suffix += 1;
            let n = append_suffix(self.names, base, next);
            if !self.consts.contains_key(&n) {
                break n;
            }
        };
        let ty = specialize(store, info, levels, params, container_params)?;
        let mut ctor_names = Vec::with_capacity(ctors.len());
        for &name in ctors {
            let Some(c) = self.consts.get(&name) else {
                return err("missing constructor of nested container");
            };
            let ConstKind::Ctor { induct, cidx, .. } = c.kind else {
                return err("nested container member is not a constructor");
            };
            if induct != info.name || c.lparams.len() != levels.len() {
                return err("nested container constructor has an inconsistent parent or universes");
            }
            let eligible = match &self.names[c.name as usize] {
                NameNode::Num(parent, _) => *parent == info.name,
                NameNode::Str(parent, s) => {
                    *parent == info.name
                        && !(s.contains('_') && s.ends_with(|c: char| c.is_ascii_digit()))
                }
                NameNode::Anon => false,
            };
            if !eligible {
                return err("nested container constructor requires an unambiguous child name");
            }
            let name = replace_prefix(self.names, c.name, info.name, aux);
            let ty = specialize(store, c, levels, params, container_params)?;
            ctor_names.push(name);
            self.ctor_positions.insert(name, self.ctors.len());
            self.raw_ctors.push(ty);
            self.ctors.push(ConstInfo {
                name,
                lparams: self.lparams.clone(),
                ty,
                kind: ConstKind::Ctor {
                    induct: aux,
                    cidx,
                    num_params: params.len() as u32,
                    num_fields: 0,
                },
            });
        }
        self.auxiliary.push(Auxiliary {
            name: aux,
            nested,
            recipe,
            source_ctors: ctors.clone(),
        });
        self.types.push(ConstInfo {
            name: aux,
            lparams: self.lparams.clone(),
            ty,
            kind: ConstKind::Induct {
                num_params: params.len() as u32,
                num_indices: 0,
                all: vec![],
                ctors: ctor_names,
                is_rec: false,
                num_nested: 0,
            },
        });
        Ok(aux)
    }
}

fn specialize(store: &mut Store, c: &ConstInfo, levels: &[L], params: &[E], args: &[E]) -> R<E> {
    let mut body = store.instantiate_lparams(c.ty, &c.lparams, levels);
    for _ in args {
        let ExprNode::Pi(_, rest) = store.node(body) else {
            return err("nested container telescope lacks a parameter binder");
        };
        body = rest;
    }
    let body = store.instantiate_rev(body, args);
    Ok(bind(store, params, body, true))
}

struct Restore<'a> {
    store: &'a mut Store,
    params: &'a [E],
    types: &'a HashMap<N, E>,
    ctors: &'a HashMap<N, (N, E)>,
    recs: &'a HashMap<N, N>,
}

impl Restore<'_> {
    fn term(&mut self, expr: E, recursor: bool) -> R<E> {
        let pi = matches!(self.store.node(expr), ExprNode::Pi(..));
        let (body, params) = open_binders(self.store, expr, self.params.len(), recursor)?;
        let body = self.store.replace_subterms(body, |store, e| {
            if recursor {
                if let ExprNode::Const(name, levels) = store.node(e) {
                    if let Some(&restored) = self.recs.get(&name) {
                        return Ok(Some(store.mk(ExprNode::Const(restored, levels))));
                    }
                }
            }
            let head = store.app_fn(e);
            let ExprNode::Const(name, _) = store.node(head) else {
                return Ok(None);
            };
            let (ctor, nested) = if let Some(&nested) = self.types.get(&name) {
                (None, nested)
            } else if let Some(&(ctor, nested)) = self.ctors.get(&name) {
                (Some(ctor), nested)
            } else {
                return Ok(None);
            };
            let args = store.app_args(e);
            let Some(args) = args.get(params.len()..) else {
                return err("auxiliary type or constructor is missing parameters");
            };
            let nested = rebind(store, nested, self.params, &params);
            let applied = if let Some(ctor) = ctor {
                let head = store.app_fn(nested);
                let ExprNode::Const(_, levels) = store.node(head) else {
                    return err("nested container must have a constant head");
                };
                let head = store.mk(ExprNode::Const(ctor, levels));
                let params = store.app_args(nested);
                store.apps(head, &params)
            } else {
                nested
            };
            Ok(Some(store.apps(applied, args)))
        })?;
        Ok(bind(self.store, &params, body, pi))
    }
}

fn open_binders(store: &mut Store, mut e: E, count: usize, allow_lambda: bool) -> R<(E, Vec<E>)> {
    let mut params = Vec::new();
    for _ in 0..count {
        let (ty, body) = match store.node(e) {
            ExprNode::Pi(ty, body) => (ty, body),
            ExprNode::Lam(ty, body) if allow_lambda => (ty, body),
            _ => return err("nested inductive telescope lacks a parameter binder"),
        };
        let local = store.mk_fvar(ty, None);
        params.push(local);
        e = store.instantiate1(body, local);
    }
    Ok((e, params))
}

fn bind(store: &mut Store, params: &[E], body: E, pi: bool) -> E {
    let mut result = store.abstract_fvars(body, params);
    for (i, &local) in params.iter().enumerate().rev() {
        let domain = store.local_decl(local).expect("opened binder").ty;
        let domain = store.abstract_fvars(domain, &params[..i]);
        result = if pi {
            store.pi(domain, result)
        } else {
            store.lam(domain, result)
        };
    }
    result
}

fn rebind(store: &mut Store, e: E, from: &[E], to: &[E]) -> E {
    let body = store.abstract_fvars(e, from);
    store.instantiate_rev(body, to)
}

fn mentions(store: &Store, expr: E, members: &[N]) -> bool {
    store.any_subterm(
        expr,
        |node| matches!(node, ExprNode::Const(name, _) if members.contains(&name)),
    )
}

pub(super) fn has_macro_scopes(names: &[NameNode], mut name: N) -> bool {
    loop {
        match &names[name as usize] {
            NameNode::Anon => return false,
            NameNode::Str(_, s) => return s == "_hyg",
            NameNode::Num(parent, _) => name = *parent,
        }
    }
}

pub(crate) fn reserved(names: &[NameNode], mut name: N) -> bool {
    loop {
        match &names[name as usize] {
            NameNode::Anon => return false,
            NameNode::Str(0, root) => return root == "_nested",
            NameNode::Str(parent, _) | NameNode::Num(parent, _) => name = *parent,
        }
    }
}

fn intern(names: &mut Vec<NameNode>, name: NameNode) -> N {
    if let Some(i) = names.iter().position(|n| match (n, &name) {
        (NameNode::Str(p, s), NameNode::Str(q, t)) | (NameNode::Num(p, s), NameNode::Num(q, t)) => {
            p == q && s == t
        }
        (NameNode::Anon, NameNode::Anon) => true,
        _ => false,
    }) {
        return i as N;
    }
    let id = N::try_from(names.len()).expect("recorder auxiliary name index exceeds u32");
    names.push(name);
    id
}

fn append_suffix(names: &mut Vec<NameNode>, name: N, suffix: usize) -> N {
    let node = match &names[name as usize] {
        NameNode::Str(parent, stem) => NameNode::Str(*parent, format!("{stem}_{suffix}")),
        _ => NameNode::Str(name, format!("_{suffix}")),
    };
    intern(names, node)
}

fn replace_prefix(names: &mut Vec<NameNode>, name: N, from: N, to: N) -> N {
    fn replace(names: &mut Vec<NameNode>, name: N, from: N, to: N) -> Option<N> {
        if name == from {
            return Some(to);
        }
        let (parent, text, numeric) = match &names[name as usize] {
            NameNode::Anon => return None,
            NameNode::Str(parent, text) => (*parent, text.clone(), false),
            NameNode::Num(parent, text) => (*parent, text.clone(), true),
        };
        let parent = replace(names, parent, from, to)?;
        let segment = if numeric {
            NameNode::Num(parent, text)
        } else {
            NameNode::Str(parent, text)
        };
        Some(intern(names, segment))
    }
    replace(names, name, from, to).unwrap_or(name)
}
