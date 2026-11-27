use super::*;
use crate::{
    certificate::Boundary,
    env::{ConstInfo, ConstKind, Env},
    inductive::nested::NestedCompilation,
    tc::Options,
};
use vlean_cert::SlotKind;

mod expansion;
mod restoration;

type Fields = Vec<(&'static str, u64)>;

struct Nested<'a, 'env> {
    r: &'a mut Recording,
    tc: TypeChecker<'env>,
    boundary: &'a Boundary,
    copy: &'a NestedCompilation,
    base: Fields,
    originals: Vec<E>,
    shadows: Vec<E>,
    public_ctors: Vec<E>,
    shadow_ctors: Vec<E>,
    source_ctors: Vec<E>,
    ctor_recipes: Vec<E>,
    templates: Vec<E>,
    outer_levels: Vec<L>,
    outer_scope: Vec<N>,
    np: usize,
    private_rank: u64,
    cursor: usize,
    copied_lists: Vec<Option<(u64, u64, u64)>>,
    visits: Vec<(u64, usize, usize, usize)>,
    /// Each original type's constructor specification chain and the rank of its fact, and the
    /// block's specification chain.
    specs: Vec<(vlean_cert::Digest, u64)>,
    spec_chain: vlean_cert::Digest,
}

impl Recording {
    pub(crate) fn compile_nested(
        &mut self,
        env: &mut Env,
        types: &[ConstInfo],
        ctors: &[ConstInfo],
        recs: &[ConstInfo],
        opts: Options,
    ) -> R<NestedCompilation> {
        self.validate_retained_arena(env)?;
        // Native nested checking discards only its own scratch suffix. Its rollback
        // advances the arena generation even though every earlier recorder handle survives.
        let checkpoint = env.store.checkpoint();
        crate::inductive::add_inductive(env, opts, types.to_vec(), ctors.to_vec(), recs.to_vec())?;
        if env.store.checkpoint() != checkpoint {
            return Self::unsupported("nested validation did not restore its scratch arena");
        }
        if self.arena_retention.is_some() {
            self.arena_retention = Some(env.store.retention_stamp());
        }
        for member in types.iter().chain(ctors).chain(recs) {
            env.consts.remove(&member.name);
        }
        crate::inductive::nested::compile_for_recording(env, opts, types, ctors, recs)
    }

    pub(crate) fn admit_nested(
        &mut self,
        env: &mut Env,
        boundary: &Boundary,
        copy: &NestedCompilation,
        types: &[ConstInfo],
        ctors: &[ConstInfo],
        opts: Options,
    ) -> R<()> {
        self.admit_inductive_family(env, &copy.types, &copy.ctors, &copy.recs, opts, true)?;
        let rank = self.last_admission_rank;
        let mut tc = TypeChecker::new(env, opts);
        let entries = |tc: &mut TypeChecker<'_>, refs: &[ConstInfo]| {
            refs.iter()
                .map(|c| tc.env.store.cnst(c.name, &[]))
                .collect::<Vec<_>>()
        };
        let ordered_ctors = |tc: &mut TypeChecker<'_>, types: &[ConstInfo]| {
            types
                .iter()
                .flat_map(|t| match &t.kind {
                    ConstKind::Induct { ctors, .. } => ctors.as_slice(),
                    _ => unreachable!(),
                })
                .map(|&n| tc.env.store.cnst(n, &[]))
                .collect::<Vec<_>>()
        };
        let originals = entries(&mut tc, types);
        let shadows = entries(&mut tc, &copy.types);
        let public_ctors = ordered_ctors(&mut tc, types);
        let shadow_ctors = ordered_ctors(&mut tc, &copy.types);
        let source_ctors: Vec<_> = copy
            .recipes
            .iter()
            .flat_map(|(_, ns)| ns)
            .map(|&n| tc.env.store.cnst(n, &[]))
            .collect();
        let ctor_recipes = copy
            .recipes
            .iter()
            .flat_map(|(recipe, ns)| std::iter::repeat_n(*recipe, ns.len()))
            .collect::<Vec<_>>();
        let templates: Vec<_> = copy.recipes.iter().map(|&(recipe, _)| recipe).collect();
        let lps = types[0].lparams.clone();
        self.set_scope(lps.clone());
        let outer_levels: Vec<_> = lps.iter().map(|&n| tc.env.store.levels.param(n)).collect();
        let levels = self.record_level_params(&tc, &outer_levels, 0)?;
        let ConstKind::Induct { num_params, .. } = types[0].kind else {
            unreachable!()
        };
        let base = vec![
            ("block", self.expression_array(&originals)),
            ("shadows", self.expression_array(&shadows)),
            ("public_ctors", self.expression_array(&public_ctors)),
            ("shadow_ctors", self.expression_array(&shadow_ctors)),
            ("source_ctors", self.expression_array(&source_ctors)),
            ("ctor_recipes", self.expression_array(&ctor_recipes)),
            ("templates", self.expression_array(&templates)),
            ("levels", levels),
            ("np", u64::from(num_params)),
            ("private_rank", rank),
        ];
        let mut nested = Nested {
            r: self,
            tc,
            boundary,
            copy,
            base,
            originals,
            shadows,
            public_ctors,
            shadow_ctors,
            source_ctors,
            ctor_recipes,
            templates,
            outer_levels,
            outer_scope: lps,
            np: num_params as usize,
            private_rank: rank,
            cursor: 0,
            copied_lists: vec![None; copy.recipes.len()],
            visits: Vec::new(),
            specs: Vec::new(),
            spec_chain: [0; 8],
        };
        let compiled = nested.scan()?;
        let (root_rank, root) = nested.specification(types, ctors, compiled)?;
        nested.restore_and_publish(types, ctors, compiled, root_rank, root)
    }
}

impl Nested<'_, '_> {
    fn value(&self, key: &str) -> u64 {
        self.base
            .iter()
            .rev()
            .find(|(name, _)| *name == key)
            .expect("nested context entry")
            .1
    }

    fn emit(
        &mut self,
        name: &str,
        fields: &[(&str, u64)],
        digests: &[(&str, vlean_cert::Digest)],
        premises: &[(usize, u64)],
        floor: u64,
    ) -> R<u64> {
        let outer = name.starts_with("nested-restore-")
            || name.starts_with("nested-recursor-")
            || name.starts_with("nested-publish-")
            || matches!(name, "nested-map-seal" | "adm-nested-block");
        self.emit_scoped(
            name,
            fields,
            digests,
            premises,
            floor,
            outer.then(|| self.outer_scope.clone()).as_deref(),
        )
    }

    fn emit_scoped(
        &mut self,
        name: &str,
        fields: &[(&str, u64)],
        digests: &[(&str, vlean_cert::Digest)],
        premises: &[(usize, u64)],
        floor: u64,
        source: Option<&[N]>,
    ) -> R<u64> {
        let schema = vlean_cert::schema::catalog()
            .rule(name)
            .expect("nested proof rule");
        let mut fields: vlean_cert::Fields = self
            .base
            .iter()
            .copied()
            .chain(fields.iter().copied())
            .filter(|(name, _)| schema.fields.contains_key(*name))
            .map(|(name, value)| (name.to_owned(), Field::Integer(value)))
            .chain(
                digests
                    .iter()
                    .map(|(name, value)| (name.to_string(), Field::Digest(*value))),
            )
            .collect();
        if name == "nested-copy-ctor" {
            let Field::Integer(parent) = fields["c"] else {
                unreachable!()
            };
            let Field::Integer(index) = fields["i"] else {
                unreachable!()
            };
            let block = self.boundary.block_opening(parent as N)?;
            fields.insert("specs".into(), Field::Digests(block.specs.to_vec()));
            fields.insert(
                "member".into(),
                Field::Digests(block.specifications[index as usize].clone()),
            );
        }
        self.r.push_fields(
            name,
            fields,
            premises,
            schema.ranked,
            floor,
            (Some(&self.tc), source),
        )
    }

    fn slot_name(&self, e: E) -> N {
        let ExprNode::Const(name, _) = self.tc.env.store.node(e) else {
            unreachable!()
        };
        name
    }

    fn raw_open(&mut self, term: E, pi: bool) -> R<(E, Vec<E>)> {
        let mut locals = Vec::new();
        let mut body = term;
        for i in 0..self.np {
            let (ty, rest) = match self.tc.env.store.node(body) {
                ExprNode::Pi(ty, rest) if pi => (ty, rest),
                ExprNode::Lam(ty, rest) if !pi => (ty, rest),
                _ => return Recording::unsupported("nested term lacks an outer parameter binder"),
            };
            let x = self.r.fresh(&mut self.tc, ty, i as u64)?;
            body = self.r.instantiate(&mut self.tc, rest, &[x], 0)?;
            locals.push(x);
        }
        let closed = self.r.close_telescope(&mut self.tc, body, &locals, pi)?;
        if closed != term {
            return Recording::unsupported("nested parameter opening changed the original term");
        }
        self.r.ordered_locals(&self.tc, &locals, 0)?;
        Ok((body, locals))
    }

    fn binder_tail(&mut self, term: E, count: usize, pi: bool) -> R<E> {
        let mut frames = Vec::new();
        let mut current = term;
        for n in (1..=count).rev() {
            let body = match self.tc.env.store.node(current) {
                ExprNode::Pi(_, b) if pi => b,
                ExprNode::Lam(_, b) if !pi => b,
                _ => return Recording::unsupported("missing syntactic parameter binder"),
            };
            frames.push((current, body, n as u64));
            current = body;
        }
        let (nil, step) = if pi {
            ("pi-tail-nil", "pi-tail-step")
        } else {
            ("lam-tail-nil", "lam-tail-step")
        };
        self.r
            .provide_structural(&self.tc, nil, &[("t", current as u64)])?;
        for (cursor, body, n) in frames.into_iter().rev() {
            self.r.provide_structural(
                &self.tc,
                step,
                &[
                    ("t", cursor as u64),
                    ("body", body as u64),
                    ("tail", current as u64),
                    ("n", n),
                ],
            )?;
        }
        Ok(current)
    }

    fn reverse(&mut self, xs: &[E]) -> R<Vec<E>> {
        let mut reversed = Vec::new();
        let mut p = 0;
        let mut prev = 0;
        self.r
            .provide_structural(&self.tc, "reverse-nil", &[("xs", 0)])?;
        for &x in xs {
            let args = self.r.expression_array(&[x]);
            let out = self.r.concat_with(Some(&self.tc), &[x], &reversed)?;
            let xs = self.r.expression_snoc(p, x);
            self.r.provide_structural(
                &self.tc,
                "reverse-snoc",
                &[
                    ("xs", xs),
                    ("p", p),
                    ("x", x as u64),
                    ("prev", prev),
                    ("out", out),
                    ("args", args),
                    ("nil", 0),
                ],
            )?;
            reversed.insert(0, x);
            p = xs;
            prev = out;
        }
        Ok(reversed)
    }

    fn clear(&mut self, e: E, hidden: u64) -> R<()> {
        let key = self.r.key("scope-clear", &[], vec![e as u64, hidden]);
        if self.r.memo.contains_key(&key) {
            return Ok(());
        }
        match self.tc.env.store.node(e) {
            ExprNode::Const(n, _) => {
                self.clear_slot(n, hidden)?;
            }
            ExprNode::Proj(n, _, x) => {
                self.clear_slot(n, hidden)?;
                self.clear(x, hidden)?;
            }
            ExprNode::App(a, b) | ExprNode::Pi(a, b) | ExprNode::Lam(a, b) => {
                self.clear(a, hidden)?;
                self.clear(b, hidden)?;
            }
            ExprNode::Let(a, v, b) => {
                self.clear(a, hidden)?;
                self.clear(v, hidden)?;
                self.clear(b, hidden)?;
            }
            ExprNode::FVar(_) => self.clear(self.tc.env.store.local_decl(e).unwrap().ty, hidden)?,
            _ => {}
        }
        self.r.provide_structural(
            &self.tc,
            "scope-clear",
            &[("e", e as u64), ("hidden", hidden)],
        )?;
        self.r.memo_insert(key, 1);
        Ok(())
    }

    fn clear_slot(&mut self, name: N, hidden: u64) -> R<()> {
        if self.r.record_member(&self.tc, name, hidden)? != 0 {
            return Recording::unsupported("private inductive slot escaped restoration");
        }
        Ok(())
    }
}
