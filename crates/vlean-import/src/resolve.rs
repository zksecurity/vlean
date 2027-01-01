//! Which declarations have an address, and the dependencies, axioms and size of each. No hash is
//! computed here: a declaration has an address exactly when every constant and universe parameter
//! in its hashed terms resolves.
use super::*;
use crate::digest::{Digests, Output};
use crate::parallel::Dependencies;
use rustc_hash::FxHashSet;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

pub(crate) const NONE: u32 = u32::MAX;

/// How a declaration mentions a name.
mod mention {
    /// By a constant in the terms that determine the axiom set. In a block these are the types
    /// of the inductives and constructors, whose own inductives are block-relative.
    pub const AXIOMS: u8 = 1;
    /// In a hashed term. A theorem's value is not hashed.
    pub const HASHED: u8 = 2;
    /// By a projection in the types of a block's inductives and constructors.
    pub const SPEC_PROJ: u8 = 4;
}

/// What a declaration's terms contain.
struct Terms {
    /// Distinct names, ascending, with their `mention` flags.
    mentions: Vec<(u32, u8)>,
    /// Distinct expression nodes.
    size: u64,
    /// A hashed term has a universe parameter that its declaration does not bind.
    unbound: bool,
}

/// A set of row indices that is emptied after every declaration.
struct Visited {
    bits: Vec<u64>,
    list: Vec<u32>,
}
impl Visited {
    fn new(len: usize) -> Self {
        Self {
            bits: vec![0; len.div_ceil(64)],
            list: Vec::new(),
        }
    }
    fn insert(&mut self, x: u32) -> bool {
        let (word, bit) = (&mut self.bits[x as usize / 64], 1 << (x % 64));
        let new = *word & bit == 0;
        if new {
            *word |= bit;
            self.list.push(x);
        }
        new
    }
    fn clear(&mut self) {
        for x in self.list.drain(..) {
            self.bits[x as usize / 64] = 0;
        }
    }
}

/// Finds everything that the terms of one declaration contain.
struct Walker<'a> {
    tables: &'a Tables,
    /// Rows that some hashed term contains.
    hashed: &'a [AtomicU64],
    exprs: Visited,
    param_exprs: Visited,
    levels: Visited,
    stack: Vec<u32>,
}

impl<'a> Walker<'a> {
    fn new(tables: &'a Tables, hashed: &'a [AtomicU64]) -> Self {
        Self {
            tables,
            hashed,
            exprs: Visited::new(tables.exprs.len()),
            param_exprs: Visited::new(tables.exprs.len()),
            levels: Visited::new(tables.levels.len()),
            stack: Vec::new(),
        }
    }

    /// Visit the rows below `roots` that no earlier walk of this declaration reached.
    fn walk(
        &mut self,
        roots: impl IntoIterator<Item = u32>,
        constant: u8,
        projection: u8,
        mentions: &mut Vec<(u32, u8)>,
    ) {
        self.stack.extend(roots);
        while let Some(x) = self.stack.pop() {
            if !self.exprs.insert(x) {
                continue;
            }
            if constant & mention::HASHED != 0 {
                let (word, bit) = (&self.hashed[x as usize / 64], 1 << (x % 64));
                // Threads share the popular rows, so avoid writing to them.
                if word.load(Relaxed) & bit == 0 {
                    word.fetch_or(bit, Relaxed);
                }
            }
            match self.tables.exprs[x as usize] {
                ExprNode::Const(n, _) => mentions.push((n, constant)),
                ExprNode::Proj(n, _, _) => mentions.push((n, projection)),
                _ => {}
            }
            self.stack.extend(self.tables.children(x));
        }
    }

    /// Whether `params` binds every universe parameter below `roots`.
    fn bound(&mut self, roots: impl IntoIterator<Item = u32>, params: &[u32]) -> bool {
        let t = self.tables;
        let has_param = |x: &u32| t.expr_has_param[*x as usize];
        let mut bound = true;
        self.stack.extend(roots.into_iter().filter(has_param));
        while let Some(x) = self.stack.pop() {
            if !self.param_exprs.insert(x) {
                continue;
            }
            let levels = match &t.exprs[x as usize] {
                ExprNode::Sort(l) => std::slice::from_ref(l),
                ExprNode::Const(_, us) => &t.level_lists[*us as usize],
                _ => {
                    self.stack.extend(t.children(x).filter(has_param));
                    continue;
                }
            };
            bound &= t.unbound_param(levels, params, &mut self.levels).is_none();
        }
        self.param_exprs.clear();
        self.levels.clear();
        bound
    }

    fn terms(&mut self, unit: &Unit) -> Terms {
        use mention::*;
        let mut mentions = Vec::new();
        let mut unbound = false;
        match unit {
            Unit::Simple {
                kind,
                params,
                ty,
                value,
                ..
            } => {
                let hashed_value = value.filter(|_| *kind != Kind::Theorem);
                let hashed = [Some(*ty), hashed_value].into_iter().flatten();
                self.walk(hashed.clone(), AXIOMS | HASHED, HASHED, &mut mentions);
                self.walk(*value, AXIOMS, 0, &mut mentions);
                unbound = !self.bound(hashed, params);
            }
            Unit::Quot(d) => {
                self.walk([d.ty], AXIOMS | HASHED, HASHED, &mut mentions);
                unbound = !self.bound([d.ty], &d.level_params);
            }
            Unit::Block(d) => {
                let spec = d.types.iter().map(|t| t.ty);
                let spec = spec.chain(d.ctors.iter().map(|c| c.ty));
                let params = &d.types[0].level_params;
                let projection = HASHED | SPEC_PROJ;
                self.walk(spec.clone(), AXIOMS | HASHED, projection, &mut mentions);
                unbound |= !self.bound(spec, params);
                for r in &d.recs {
                    let roots = std::iter::once(r.ty).chain(r.rules.iter().map(|rule| rule.rhs));
                    self.walk(roots.clone(), HASHED, HASHED, &mut mentions);
                    unbound |= !self.bound(roots, &r.level_params);
                    mentions.extend(r.rules.iter().map(|rule| (rule.ctor, HASHED)));
                }
            }
            Unit::Dropped(..) | Unit::Unproved(_) => {}
        }
        let size = self.exprs.list.len() as u64;
        self.exprs.clear();
        mentions.sort_unstable();
        mentions.dedup_by(|next, kept| {
            let same = next.0 == kept.0;
            if same {
                kept.1 |= next.1;
            }
            same
        });
        Terms {
            mentions: mentions.into_boxed_slice().into_vec(),
            size,
            unbound,
        }
    }
}

impl Tables {
    pub(crate) fn children(&self, x: u32) -> impl DoubleEndedIterator<Item = u32> {
        let children = match self.exprs[x as usize] {
            ExprNode::App(a, b) | ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => {
                [Some(a), Some(b), None]
            }
            ExprNode::Let(a, b, c) => [Some(a), Some(b), Some(c)],
            ExprNode::Proj(_, _, a) | ExprNode::MData(a) => [Some(a), None, None],
            _ => [None; 3],
        };
        children.into_iter().flatten()
    }

    /// The leftmost parameter below `levels` that is not in `params`. Levels in `seen` are bound.
    fn unbound_param(&self, levels: &[u32], params: &[u32], seen: &mut Visited) -> Option<u32> {
        let mut stack: Vec<_> = levels.iter().rev().copied().collect();
        while let Some(l) = stack.pop() {
            if !self.level_has_param[l as usize] || !seen.insert(l) {
                continue;
            }
            match self.levels[l as usize] {
                LevelNode::Zero => {}
                LevelNode::Succ(a) => stack.push(a),
                LevelNode::Max(a, b) | LevelNode::IMax(a, b) => stack.extend([b, a]),
                LevelNode::Param(p) if params.contains(&p) => {}
                LevelNode::Param(p) => return Some(p),
            }
        }
        None
    }

    /// The first name below `root` that does not resolve, in the order of a hash computation
    /// that visits the last child first.
    fn first_unresolved(
        &self,
        root: u32,
        params: &[u32],
        resolves: impl Fn(u32, bool) -> bool,
    ) -> Option<u32> {
        let mut done = FxHashSet::default();
        let mut levels = Visited::new(self.levels.len());
        let mut stack = vec![(root, false)];
        while let Some((x, expanded)) = stack.pop() {
            if done.contains(&x) {
                continue;
            }
            if !expanded {
                stack.push((x, true));
                stack.extend(self.children(x).map(|c| (c, false)));
                continue;
            }
            done.insert(x);
            let (list, reference) = match &self.exprs[x as usize] {
                ExprNode::Sort(l) => (std::slice::from_ref(l), None),
                ExprNode::Const(n, us) => (&*self.level_lists[*us as usize], Some((*n, false))),
                ExprNode::Proj(n, ..) => (&[][..], Some((*n, true))),
                _ => continue,
            };
            let unresolved = self.unbound_param(list, params, &mut levels).or_else(|| {
                reference
                    .filter(|&(n, proj)| !resolves(n, proj))
                    .map(|r| r.0)
            });
            if unresolved.is_some() {
                return unresolved;
            }
        }
        None
    }

    /// The first name that keeps `unit` from having an address.
    fn unresolved(&self, unit: &Unit, visible: impl Fn(u32) -> bool) -> u32 {
        let found = match unit {
            Unit::Simple {
                kind,
                params,
                ty,
                value,
                ..
            } => [Some(*ty), value.filter(|_| *kind != Kind::Theorem)]
                .into_iter()
                .flatten()
                .find_map(|e| self.first_unresolved(e, params, |n, _| visible(n))),
            Unit::Block(d) => {
                let params = &d.types[0].level_params;
                let types: FxHashSet<_> = d.types.iter().map(|t| t.name).collect();
                let members: FxHashSet<_> = d.member_names().collect();
                let ctors: FxHashMap<_, _> = d.ctors.iter().map(|c| (c.name, c.ty)).collect();
                let member = |n| visible(n) || members.contains(&n);
                d.types
                    .iter()
                    .flat_map(|t| std::iter::once(t.ty).chain(t.ctors.iter().map(|c| ctors[c])))
                    .find_map(|e| {
                        self.first_unresolved(e, params, |n, proj| {
                            visible(n) || !proj && types.contains(&n)
                        })
                    })
                    .or_else(|| {
                        d.recs.iter().find_map(|r| {
                            let term =
                                |e| self.first_unresolved(e, &r.level_params, |n, _| member(n));
                            term(r.ty).or_else(|| {
                                r.rules.iter().find_map(|rule| {
                                    if member(rule.ctor) {
                                        term(rule.rhs)
                                    } else {
                                        Some(rule.ctor)
                                    }
                                })
                            })
                        })
                    })
            }
            Unit::Quot(_) | Unit::Dropped(..) | Unit::Unproved(_) => None,
        };
        found.expect("a declaration without an address has an unresolved name")
    }
}

/// Interned axiom sets and their unions.
struct AxiomSets<'a> {
    sets: &'a mut Vec<Vec<u32>>,
    ids: FxHashMap<Vec<u32>, u32>,
    unions: FxHashMap<(u32, u32), u32>,
}
impl<'a> AxiomSets<'a> {
    fn new(sets: &'a mut Vec<Vec<u32>>) -> Self {
        Self {
            ids: std::iter::once((vec![], 0)).collect(),
            unions: FxHashMap::default(),
            sets,
        }
    }

    fn intern(&mut self, set: Vec<u32>) -> u32 {
        *self.ids.entry(set).or_insert_with_key(|set| {
            self.sets.push(set.clone());
            (self.sets.len() - 1) as u32
        })
    }

    fn union(&mut self, a: u32, b: u32) -> u32 {
        if a == b || b == 0 {
            return a;
        }
        if a == 0 {
            return b;
        }
        let key = (a.min(b), a.max(b));
        if let Some(&c) = self.unions.get(&key) {
            return c;
        }
        let mut v = self.sets[a as usize].clone();
        v.extend(&self.sets[b as usize]);
        v.sort_unstable();
        v.dedup();
        let c = self.intern(v);
        self.unions.insert(key, c);
        c
    }
}

/// A declaration to hash.
#[derive(Clone, Copy)]
pub(crate) struct Job<'a> {
    pub unit: &'a Unit,
    /// The declaration index of its first member.
    pub first: u32,
}

/// The members of a block in the order of their declaration indices, with roles.
pub(crate) fn block_members(
    d: &InductiveDecl,
) -> impl Iterator<Item = (u32, Kind, vh::inductive::Member)> + '_ {
    let member = |role, i: usize, j: usize| vh::inductive::Member {
        role,
        i: i as u64,
        j: j as u64,
    };
    let types = d
        .types
        .iter()
        .enumerate()
        .map(move |(i, t)| (t.name, Kind::Inductive, member(vh::role::INDUCTIVE, i, 0)));
    let ctors = d.types.iter().enumerate().flat_map(move |(i, t)| {
        t.ctors.iter().enumerate().map(move |(j, c)| {
            let position = member(vh::role::CONSTRUCTOR, i, j);
            (*c, Kind::Constructor, position)
        })
    });
    let recs = d
        .recs
        .iter()
        .enumerate()
        .map(move |(i, r)| (r.name, Kind::Recursor, member(vh::role::RECURSOR, i, 0)));
    types.chain(ctors).chain(recs)
}

impl Import {
    /// Address the declarations of `tables`. References resolve to earlier declarations only.
    pub(crate) fn resolve(
        &mut self,
        tables: Tables,
        mut openings: Option<&mut Vec<(u32, openings::Opening)>>,
    ) {
        let hashed: Vec<_> = (0..tables.exprs.len().div_ceil(64))
            .map(|_| AtomicU64::new(0))
            .collect();
        let terms = parallel::map(
            &tables.units,
            || Walker::new(&tables, &hashed),
            |walker, unit| walker.terms(unit),
        );

        let is_eq = |n: &NameNode| matches!(n, NameNode::Str(0, s) if s == "Eq");
        let eq = self.names.iter().position(is_eq).map(|n| n as u32);
        let mut decl_of = vec![NONE; self.names.len()];
        let mut jobs: Vec<Job> = Vec::with_capacity(tables.units.len());
        let mut job_of: Vec<u32> = Vec::new();
        let mut dependencies = Dependencies::default();
        let mut contexts: FxHashMap<&[u32], u32> = FxHashMap::default();
        let mut sets = AxiomSets::new(&mut self.axiom_sets);
        let mut needs = Vec::new();
        for (unit, terms) in tables.units.iter().zip(terms) {
            use mention::*;
            let first = self.decls.len() as u32;
            let visible = |n: u32| decl_of[n as usize] != NONE;
            let (name, params) = match unit {
                Unit::Dropped(names, reason, counter) => {
                    self.skipped.units.push((names.clone(), reason.clone()));
                    *self.skipped.unsafe_or_partial.entry(counter).or_default() += 1;
                    continue;
                }
                Unit::Unproved(name) => {
                    let reason = "the export leaves out the proof".into();
                    self.skipped.units.push((vec![*name], reason));
                    continue;
                }
                Unit::Simple { name, params, .. } => (*name, params),
                Unit::Quot(d) => (d.name, &d.level_params),
                Unit::Block(d) => {
                    if d.types.iter().any(|t| t.num_nested > 0) {
                        // Keep the coverage bucket for exports requiring nested admission.
                        *self
                            .skipped
                            .unsupported
                            .entry("nested inductive block")
                            .or_default() += 1;
                    }
                    (d.types[0].name, &d.types[0].level_params)
                }
            };
            let missing = |&&(n, flags): &&(u32, u8)| !visible(n) && flags & HASHED != 0;
            let mut missing = terms.mentions.iter().filter(missing).peekable();
            let resolved = !terms.unbound
                && match unit {
                    // Only a block can refer to itself.
                    Unit::Block(d) if missing.peek().is_some() => {
                        let members: FxHashMap<_, _> =
                            block_members(d).map(|(n, kind, _)| (n, kind)).collect();
                        missing.all(|(n, flags)| match members.get(n) {
                            Some(Kind::Inductive) => flags & SPEC_PROJ == 0,
                            Some(_) => flags & (AXIOMS | SPEC_PROJ) == 0,
                            None => false,
                        })
                    }
                    _ => missing.next().is_none(),
                };
            needs.clear();
            if let Unit::Quot(_) = unit {
                let eq = eq.map_or(NONE, |n| decl_of[n as usize]);
                if eq == NONE || !resolved {
                    if eq != NONE {
                        self.skipped
                            .units
                            .push((vec![name], "unaddressable quotient".into()));
                    }
                    self.skipped.unresolved.push((name, 0));
                    continue;
                }
                needs.push(job_of[eq as usize]);
            } else if !resolved {
                let n = tables.unresolved(unit, visible);
                let names = match unit {
                    Unit::Block(d) => d.member_names().collect(),
                    _ => vec![name],
                };
                let reason = format!("unaddressable dependency {}", name_string(&self.names, n));
                self.skipped.units.push((names, reason));
                self.skipped.unresolved.push((name, n));
                continue;
            }

            let mut axioms = 0;
            let mut deps = Vec::with_capacity(terms.mentions.len());
            for (n, flags) in &terms.mentions {
                let d = decl_of[*n as usize];
                if d == NONE {
                    continue;
                }
                deps.push(d);
                if flags & AXIOMS != 0 {
                    axioms = sets.union(axioms, self.decls[d as usize].axioms);
                }
                if flags & HASHED != 0 {
                    needs.push(job_of[d as usize]);
                }
            }
            if let Unit::Simple {
                axioms: Some(names),
                ..
            } = unit
            {
                // The initial tree fixes this set. The statement's constants add nothing to it.
                let mut set: Vec<_> = names.iter().map(|&n| decl_of[n as usize]).collect();
                set.sort_unstable();
                assert!(set.last() != Some(&NONE), "axiom declared after its use");
                axioms = sets.intern(set);
            }
            deps.sort_unstable();
            deps.shrink_to_fit();
            let job = jobs.len() as u32;
            let mut push = |name, kind, axioms, deps, block| {
                decl_of[name as usize] = self.decls.len() as u32;
                job_of.push(job);
                self.decls.push(Decl {
                    name,
                    kind,
                    address: vh::ZERO,
                    info: vh::ZERO,
                    axioms,
                    deps,
                    block,
                    size: terms.size,
                });
            };
            match unit {
                Unit::Simple { kind, .. } => {
                    if *kind == Kind::Axiom {
                        // An axiom's set contains itself.
                        let own = sets.intern(vec![first]);
                        axioms = sets.union(axioms, own);
                    }
                    push(name, *kind, axioms, deps, None);
                }
                Unit::Quot(_) => push(name, Kind::Quotient, axioms, deps, None),
                Unit::Block(d) => {
                    let block = self.blocks.len() as u32;
                    for (name, kind, _) in block_members(d) {
                        push(name, kind, axioms, deps.clone(), Some(block));
                    }
                    self.blocks.push(BlockStats {
                        address: vh::ZERO,
                        interfaces: vh::ZERO,
                        member_specs: vec![],
                        specifications: vec![],
                        universes: params.len() as u64,
                        params: d.types[0].num_params,
                        types: d.types.len(),
                        ctors: d.ctors.len(),
                        recs: d.recs.len(),
                        nested: d.types.iter().any(|t| t.num_nested > 0),
                        size: terms.size,
                    });
                }
                Unit::Dropped(..) | Unit::Unproved(_) => unreachable!(),
            }
            dependencies.push(&mut needs);
            jobs.push(Job { unit, first });
            let mut intern = |params| {
                let next = contexts.len() as u32;
                contexts.entry(params).or_insert(next);
            };
            intern(params);
            if let Unit::Block(d) = unit {
                d.recs.iter().for_each(|r| intern(&r.level_params));
            }
        }
        drop(job_of);
        self.by_name = self
            .decls
            .iter()
            .enumerate()
            .map(|(i, d)| (d.name, i as u32))
            .collect();
        let digests = Digests {
            capture: openings.is_some(),
            tables: &tables,
            names: &self.names,
            decl_of: &decl_of,
            contexts: &contexts,
            eq,
        };
        for computed in digests.compute(&jobs, &dependencies, hashed, self.decls.len()) {
            if let Some(out) = &mut openings {
                out.extend(computed.openings);
            }
            self.name_digests.extend(computed.names);
            for (job, output) in computed.outputs {
                let first = jobs[job as usize].first as usize;
                match output {
                    Output::Simple(found) => {
                        self.decls[first].address = found.address;
                        self.decls[first].info = found.info;
                    }
                    Output::Block {
                        address,
                        interfaces,
                        member_specs,
                        specifications,
                        members,
                    } => {
                        let index = self.decls[first].block.unwrap();
                        let block = &mut self.blocks[index as usize];
                        block.address = address;
                        block.interfaces = interfaces;
                        block.member_specs = member_specs;
                        block.specifications = specifications;
                        for (decl, found) in self.decls[first..].iter_mut().zip(members) {
                            decl.address = found.address;
                            decl.info = found.info;
                        }
                    }
                }
            }
        }
    }
}
