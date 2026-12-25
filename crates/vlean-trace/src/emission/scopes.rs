use super::*;
use crate::expr::Store;
use identity::{Key, Sort};
use indexmap::IndexSet;
use rustc_hash::{FxBuildHasher, FxHashMap, FxHashSet};
use std::cell::RefCell;

/// An interned sorted set of arena handles or names; zero is the empty set.
type SetId = u32;

/// The free variables and universe parameters written in an expression itself.
/// The carried types and values of its free variables are not included.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Support {
    pub fvars: SetId,
    pub params: SetId,
}

/// Supports depend only on immutable arena nodes, so they outlive a validation
/// pass and a witness rollback. Local declarations and free-variable mappings
/// are never cached here: each pass reads them again.
#[derive(Default)]
pub(super) struct Supports {
    arena: Option<crate::expr::ArenaRetention>,
    sets: IndexSet<Box<[u32]>, FxBuildHasher>,
    unions: FxHashMap<(SetId, SetId), SetId>,
    exprs: FxHashMap<E, Support>,
    levels: FxHashMap<L, SetId>,
}

thread_local! {
    static SUPPORTS: RefCell<Supports> = RefCell::new(Supports::default());
}

/// Lend the supports of this arena, discarding those of another arena or of
/// handles that an arena rollback may have reassigned.
pub(super) fn with_supports<T>(store: &Store, f: impl FnOnce(&mut Supports) -> T) -> T {
    SUPPORTS.with_borrow_mut(|supports| {
        if !supports.arena.as_ref().is_some_and(|a| store.retains(a)) {
            *supports = Supports {
                arena: Some(store.retention_stamp()),
                ..Supports::default()
            };
            supports.sets.insert(Box::default());
        }
        f(supports)
    })
}

impl Supports {
    pub fn set(&self, id: SetId) -> &[u32] {
        &self.sets[id as usize]
    }

    fn intern(&mut self, set: &[u32]) -> SetId {
        let id = match self.sets.get_index_of(set) {
            Some(id) => id,
            None => self.sets.insert_full(set.into()).0,
        };
        SetId::try_from(id).expect("support index exceeds u32")
    }

    fn union(&mut self, a: SetId, b: SetId) -> SetId {
        if a == b || b == 0 {
            return a;
        }
        if a == 0 {
            return b;
        }
        let key = (a.min(b), a.max(b));
        if let Some(&id) = self.unions.get(&key) {
            return id;
        }
        let (mut x, mut y) = (self.set(a), self.set(b));
        let mut out = Vec::with_capacity(x.len() + y.len());
        while let (Some(&p), Some(&q)) = (x.first(), y.first()) {
            out.push(p.min(q));
            x = &x[usize::from(p <= q)..];
            y = &y[usize::from(q <= p)..];
        }
        out.extend_from_slice(x);
        out.extend_from_slice(y);
        let id = self.intern(&out);
        self.unions.insert(key, id);
        id
    }

    fn join(&mut self, a: Support, b: Support) -> Support {
        Support {
            fvars: self.union(a.fvars, b.fvars),
            params: self.union(a.params, b.params),
        }
    }

    fn level(&mut self, store: &Store, l: L) -> SetId {
        if !store.levels.has_param(l) {
            return 0;
        }
        if let Some(&id) = self.levels.get(&l) {
            return id;
        }
        let id = match store.levels.node(l) {
            LevelNode::Param(n) => self.intern(&[n]),
            LevelNode::Succ(a) => self.level(store, a),
            LevelNode::Max(a, b) | LevelNode::IMax(a, b) => {
                let (a, b) = (self.level(store, a), self.level(store, b));
                self.union(a, b)
            }
            LevelNode::Zero => 0,
        };
        self.levels.insert(l, id);
        id
    }

    pub fn expr(&mut self, store: &Store, e: E) -> Support {
        if !store.has_lparam(e) && !store.has_fvar(e) {
            return Support::default();
        }
        if let Some(&support) = self.exprs.get(&e) {
            return support;
        }
        #[cfg(feature = "recorder-metrics")]
        super::metrics::update(|m| m.scope_expression_nodes += 1);
        let support = match store.node(e) {
            ExprNode::FVar(_) => Support {
                fvars: self.intern(&[e]),
                params: 0,
            },
            ExprNode::Sort(l) => Support {
                fvars: 0,
                params: self.level(store, l),
            },
            ExprNode::Const(_, ls) => {
                let mut params = 0;
                for &l in store.llist(ls) {
                    let l = self.level(store, l);
                    params = self.union(params, l);
                }
                Support { fvars: 0, params }
            }
            ExprNode::App(a, b) | ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => {
                let (a, b) = (self.expr(store, a), self.expr(store, b));
                self.join(a, b)
            }
            ExprNode::Let(a, b, c) => {
                let (a, b) = (self.expr(store, a), self.expr(store, b));
                let ab = self.join(a, b);
                let c = self.expr(store, c);
                self.join(ab, c)
            }
            ExprNode::Proj(_, _, e) => self.expr(store, e),
            _ => Support::default(),
        };
        self.exprs.insert(e, support);
        support
    }

    /// Universe parameters reachable from an expression, including through the
    /// types and values of its locals. `carried` memoizes one pass's locals.
    fn reachable(
        &mut self,
        store: &Store,
        support: Support,
        carried: &mut FxHashMap<SetId, SetId>,
    ) -> SetId {
        if support.fvars == 0 {
            return support.params;
        }
        let mut params = 0;
        let mut seen = FxHashSet::default();
        let mut pending = vec![support.fvars];
        while let Some(set) = pending.pop() {
            if let Some(&known) = carried.get(&set) {
                params = self.union(params, known);
                continue;
            }
            for i in 0..self.set(set).len() {
                let x = self.set(set)[i];
                if !seen.insert(x) {
                    continue;
                }
                let Some(local) = store.local_decl(x) else {
                    continue;
                };
                for e in std::iter::once(local.ty).chain(local.value) {
                    let inner = self.expr(store, e);
                    params = self.union(params, inner.params);
                    if inner.fvars != 0 {
                        pending.push(inner.fvars);
                    }
                }
            }
        }
        carried.insert(support.fvars, params);
        self.union(params, support.params)
    }
}

fn duplicate_params(scope: &[N]) -> bool {
    if scope.len() <= 16 {
        return (1..scope.len()).any(|i| scope[..i].contains(&scope[i]));
    }
    let mut seen = FxHashSet::default();
    !scope.iter().all(|p| seen.insert(*p))
}

fn check_declared(params: &[N], declared: &[N], duplicate: bool) -> R<()> {
    if duplicate {
        return Err(KernelError::operational(
            "duplicate universe level parameter".into(),
        ));
    }
    if !params.iter().all(|p| declared.contains(p)) {
        return Err(KernelError::operational(
            "undeclared universe parameter in recorded operation".into(),
        ));
    }
    Ok(())
}

/// One validation pass. Mappings, arrays and the arena are immutable throughout,
/// so its fields share free-variable bounds, array prefixes and scope checks.
struct Validation<'a, 'tc> {
    recording: &'a Recording,
    tc: &'a TypeChecker<'tc>,
    supports: &'a mut Supports,
    scopes: IndexSet<&'a [N], FxBuildHasher>,
    duplicates: Vec<bool>,
    bounds: fvars::Bounds,
    carried: FxHashMap<SetId, SetId>,
    cells: FxHashSet<(Sort, u64, usize)>,
    declared: FxHashSet<(SetId, usize)>,
}

impl<'a, 'tc> Validation<'a, 'tc> {
    fn new(recording: &'a Recording, tc: &'a TypeChecker<'tc>, supports: &'a mut Supports) -> Self {
        Self {
            recording,
            tc,
            supports,
            scopes: Default::default(),
            duplicates: Vec::new(),
            bounds: Default::default(),
            carried: Default::default(),
            cells: Default::default(),
            declared: Default::default(),
        }
    }

    fn scope(&mut self, scope: &'a [N]) -> usize {
        let (id, new) = self.scopes.insert_full(scope);
        if new {
            self.duplicates.push(duplicate_params(scope));
        }
        id
    }

    fn expr(&mut self, e: E) -> R<SetId> {
        let store = &self.tc.env.store;
        let support = self.supports.expr(store, e);
        self.recording
            .fvb_in(self.tc, e, self.supports, &mut self.bounds)?;
        Ok(self.supports.reachable(store, support, &mut self.carried))
    }

    /// Check every free variable before the universe scope, as separate
    /// traversals would. An error ends the pass, so a visited cell is valid.
    fn field(&mut self, sort: Sort, id: u64, scope: usize) -> R<()> {
        #[cfg(feature = "recorder-metrics")]
        super::metrics::update(|m| m.row_scope_fields += 1);
        let store = &self.tc.env.store;
        let mut params = 0;
        match sort {
            Sort::Expr => params = self.expr(id as E)?,
            Sort::Level => params = self.supports.level(store, id as L),
            Sort::ExprArray => {
                let mut p = id;
                while let Some((prev, e)) = self.recording.expression_arrays[p as usize] {
                    if !self.cells.insert((sort, p, scope)) {
                        break;
                    }
                    let entry = self.expr(e)?;
                    params = self.supports.union(params, entry);
                    p = prev;
                }
            }
            Sort::LevelArray => {
                let mut p = id;
                while let Some((prev, l)) = self.recording.level_arrays[p as usize] {
                    if !self.cells.insert((sort, p, scope)) {
                        break;
                    }
                    let entry = self.supports.level(store, l);
                    params = self.supports.union(params, entry);
                    p = prev;
                }
            }
        }
        if self.declared.insert((params, scope)) {
            check_declared(
                self.supports.set(params),
                self.scopes[scope],
                self.duplicates[scope],
            )?;
        }
        Ok(())
    }
}

impl Recording {
    /// Resolve each operation's parameter order from its explicit declaration
    /// context, or from its reachable parameters when the kernel has no context.
    pub(crate) fn operation_scope(
        tc: &TypeChecker<'_>,
        exprs: &[E],
        levels: &[L],
        declared: Option<&[N]>,
    ) -> R<Vec<N>> {
        #[cfg(feature = "recorder-metrics")]
        super::metrics::update(|m| m.scope_calls += 1);
        #[cfg(feature = "recorder-metrics")]
        let start = std::time::Instant::now();
        let store = &tc.env.store;
        let result = with_supports(store, |supports| {
            let mut carried = FxHashMap::default();
            let mut params = 0;
            for &e in exprs {
                let support = supports.expr(store, e);
                let e = supports.reachable(store, support, &mut carried);
                params = supports.union(params, e);
            }
            for &l in levels {
                let l = supports.level(store, l);
                params = supports.union(params, l);
            }
            let params = supports.set(params);
            match declared {
                Some(declared) => {
                    check_declared(params, declared, duplicate_params(declared))?;
                    Ok(declared.to_vec())
                }
                None => Ok(params.to_vec()),
            }
        });
        #[cfg(feature = "recorder-metrics")]
        super::metrics::update(|m| m.scope_ns += start.elapsed().as_nanos() as u64);
        result
    }

    pub(crate) fn scope_mark(&mut self) -> usize {
        if let Some(c) = &mut self.counts {
            // The checker takes the recording out while a hook executes.
            // Nested search transactions may still undo part of this set.
            debug_assert!(c.checking.is_none());
            c.checking = Some(Default::default());
        }
        self.rules.len()
    }

    pub(crate) fn validate_scopes(&mut self, tc: &TypeChecker<'_>, start: usize) -> R<()> {
        if let Some(checking) = self.counts.as_mut().and_then(|c| c.checking.take()) {
            let c = self.counts.as_ref().unwrap();
            return with_supports(&tc.env.store, |supports| {
                let mut pass = Validation::new(self, tc, supports);
                for field in checking {
                    let (sort, id, scope) = c.fields[field];
                    let scope = pass.scope(&c.scopes[scope]);
                    pass.field(sort, id, scope)?;
                }
                Ok(())
            });
        }
        self.validate_events(tc, &self.rules[start..])
    }

    pub(super) fn validate_events(&self, tc: &TypeChecker<'_>, events: &[RecordedRule]) -> R<()> {
        with_supports(&tc.env.store, |supports| {
            let mut pass = Validation::new(self, tc, supports);
            let mut checked = FxHashSet::default();
            // Consecutive events mostly share their contexts.
            let mut last = [None; 2];
            for event in events {
                let mut values = event.instance.fields.iter();
                for object in providers::Object::all(&event.instance.rule) {
                    let scope = match object.source {
                        true => event.source_scope.as_deref().ok_or_else(|| {
                            KernelError::operational("missing source parameter scope".into())
                        })?,
                        false => &event.scope,
                    };
                    let (_, value) = values
                        .find(|(name, _)| *name == object.name)
                        .expect("checked rule shape");
                    let Field::Integer(id) = *value else {
                        continue;
                    };
                    let scope = match last[usize::from(object.source)] {
                        Some((known, index)) if known == scope => index,
                        _ => {
                            let index = pass.scope(scope);
                            last[usize::from(object.source)] = Some((scope, index));
                            index
                        }
                    };
                    let key = Key::new(object.sort, id, scope as u32);
                    if checked.insert(key) {
                        pass.field(object.sort, id, scope)?;
                    }
                }
            }
            Ok(())
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::Env, tc::Options};
    use std::collections::{BTreeSet, HashSet};

    const OPTIONS: Options = Options {
        unfold_theorems: false,
    };

    /// The parameters found by an unshared traversal of one operation.
    fn plain_params(store: &Store, exprs: &[E], levels: &[L]) -> BTreeSet<N> {
        let (mut exprs, mut levels) = (exprs.to_vec(), levels.to_vec());
        let (mut seen, mut params) = (HashSet::new(), BTreeSet::new());
        while let Some(e) = exprs.pop() {
            if !seen.insert(e) {
                continue;
            }
            match store.node(e) {
                ExprNode::Sort(l) => levels.push(l),
                ExprNode::Const(_, ls) => levels.extend(store.llist(ls)),
                ExprNode::FVar(_) => {
                    let local = store.local_decl(e).unwrap();
                    exprs.push(local.ty);
                    exprs.extend(local.value);
                }
                ExprNode::App(a, b) | ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => {
                    exprs.extend([a, b])
                }
                ExprNode::Let(a, b, c) => exprs.extend([a, b, c]),
                ExprNode::Proj(_, _, e) => exprs.push(e),
                _ => (),
            }
        }
        while let Some(l) = levels.pop() {
            match store.levels.node(l) {
                LevelNode::Param(n) => {
                    params.insert(n);
                }
                LevelNode::Succ(a) => levels.push(a),
                LevelNode::Max(a, b) | LevelNode::IMax(a, b) => levels.extend([a, b]),
                LevelNode::Zero => (),
            }
        }
        params
    }

    fn plain_scope(tc: &TypeChecker<'_>, es: &[E], ls: &[L], scope: &[N]) -> Result<(), String> {
        if scope.iter().collect::<HashSet<_>>().len() != scope.len() {
            return Err("duplicate universe level parameter".into());
        }
        if !plain_params(&tc.env.store, es, ls)
            .iter()
            .all(|p| scope.contains(p))
        {
            return Err("undeclared universe parameter in recorded operation".into());
        }
        Ok(())
    }

    fn plain_field(
        r: &Recording,
        tc: &TypeChecker<'_>,
        sort: Sort,
        id: u64,
        scope: &[N],
    ) -> Result<(), String> {
        let (mut es, mut ls) = (vec![], vec![]);
        let mut p = id;
        match sort {
            Sort::Expr => es.push(id as E),
            Sort::Level => ls.push(id as L),
            Sort::ExprArray => {
                while let Some((prev, e)) = r.expression_arrays[p as usize] {
                    es.push(e);
                    p = prev;
                }
            }
            Sort::LevelArray => {
                while let Some((prev, l)) = r.level_arrays[p as usize] {
                    ls.push(l);
                    p = prev;
                }
            }
        }
        for &e in &es {
            r.fvb_traversal(tc, e).map_err(|e| e.0)?;
        }
        plain_scope(tc, &es, &ls, scope)
    }

    struct Random(u64);
    impl Random {
        fn below(&mut self, n: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 >> 16) as usize % n
        }
        fn pick(&mut self, xs: &[u32]) -> u32 {
            xs[self.below(xs.len())]
        }
    }

    /// Grow an arena with parameters, nested local types and, sometimes, the
    /// malformed locals and mappings that validation must reject.
    fn grow(rng: &mut Random, store: &mut Store, r: &mut Recording) -> (Vec<E>, Vec<L>) {
        let mut levels = vec![0];
        for n in [10, 20, 30] {
            levels.push(store.levels.param(n));
        }
        for _ in 0..6 {
            let (a, b) = (rng.pick(&levels), rng.pick(&levels));
            levels.push(match rng.below(3) {
                0 => store.levels.mk(LevelNode::Succ(a)),
                1 => store.levels.mk(LevelNode::Max(a, b)),
                _ => store.levels.mk(LevelNode::IMax(a, b)),
            });
        }
        let mut exprs = vec![store.sort(0), store.mk(ExprNode::BVar(0))];
        let malformed = rng.below(2) == 0;
        for _ in 0..40 {
            let (a, b, c) = (rng.pick(&exprs), rng.pick(&exprs), rng.pick(&exprs));
            let (l, m) = (rng.pick(&levels), rng.pick(&levels));
            exprs.push(match rng.below(9) {
                0 => store.sort(l),
                1 => store.cnst(7, &[l, m]),
                2 => store.app(a, b),
                3 => store.lam(a, b),
                4 => store.pi(a, b),
                5 => store.mk(ExprNode::Let(a, b, c)),
                6 => store.mk(ExprNode::Proj(7, 0, a)),
                _ => {
                    let flaw = if malformed { rng.below(24) } else { 24 };
                    if store.lbr(a) != 0 && flaw != 0 {
                        continue;
                    }
                    let x = store.mk_fvar(a, (flaw == 1).then_some(b));
                    let level = r.free_variables.len() as u64;
                    let info = match flaw {
                        2 => FreeVariable { level: 0, ty: a },
                        3 => FreeVariable { level, ty: b },
                        4 => FreeVariable {
                            level: u64::MAX,
                            ty: a,
                        },
                        _ => FreeVariable { level, ty: a },
                    };
                    if flaw != 5 {
                        r.fvar_insert(x, info);
                    }
                    x
                }
            });
        }
        (exprs, levels)
    }

    #[test]
    fn shared_validation_agrees_with_separate_traversals() {
        let mut rng = Random(0x9e37_79b9_7f4a_7c15);
        let mut env = Env::default();
        let base = env.store.checkpoint();
        let mut outcomes = std::collections::BTreeMap::<String, usize>::new();
        for _ in 0..1500 {
            // Every round reassigns the handles of the preceding one.
            env.store.rollback(base);
            let mut r = Recording::new();
            let (exprs, levels) = grow(&mut rng, &mut env.store, &mut r);
            let tc = TypeChecker::new(&mut env, OPTIONS);
            for &e in &exprs {
                assert_eq!(
                    r.fvb(&tc, e).map_err(|e| e.0),
                    r.fvb_traversal(&tc, e).map_err(|e| e.0)
                );
            }
            let scopes: [&[N]; 5] = [
                &[10, 20, 30],
                &[30, 10, 20, 40],
                &[10, 20],
                &[],
                &[10, 20, 30, 10],
            ];
            let valid = rng.below(2) == 0;
            let mut fields = vec![];
            for _ in 0..12 {
                let es: Vec<_> = (0..rng.below(4)).map(|_| rng.pick(&exprs)).collect();
                let ls: Vec<_> = (0..rng.below(4)).map(|_| rng.pick(&levels)).collect();
                let scope = scopes[rng.below(if valid { 2 } else { 5 })];
                assert_eq!(
                    Recording::operation_scope(&tc, &es, &ls, Some(scope)).map_err(|e| e.0),
                    plain_scope(&tc, &es, &ls, scope).map(|()| scope.to_vec())
                );
                assert_eq!(
                    Recording::operation_scope(&tc, &es, &ls, None).unwrap(),
                    Vec::from_iter(plain_params(&tc.env.store, &es, &ls))
                );
                fields.push(match rng.below(4) {
                    0 => (Sort::Expr, rng.pick(&exprs).into(), scope),
                    1 => (Sort::Level, rng.pick(&levels).into(), scope),
                    2 => (Sort::ExprArray, r.expression_array(&es), scope),
                    _ => (Sort::LevelArray, r.level_array(&ls), scope),
                });
            }
            let expected = fields
                .iter()
                .try_for_each(|&(sort, id, scope)| plain_field(&r, &tc, sort, id, scope));
            let actual = with_supports(&tc.env.store, |supports| {
                let mut pass = Validation::new(&r, &tc, supports);
                fields.iter().try_for_each(|&(sort, id, scope)| {
                    let scope = pass.scope(scope);
                    pass.field(sort, id, scope)
                })
            })
            .map_err(|e| e.0);
            assert_eq!(actual, expected);
            let outcome = expected.err().unwrap_or_default();
            let kind = outcome.trim_end_matches(|c: char| c.is_ascii_digit());
            *outcomes.entry(kind.into()).or_default() += 1;
        }
        for kind in [
            "",
            "unmapped kernel free variable ",
            "invalid carried free-variable type",
            "free-variable type exceeds its level",
            "free-variable bound overflow",
            "duplicate universe level parameter",
            "undeclared universe parameter in recorded operation",
        ] {
            assert!(outcomes.contains_key(kind), "{kind:?} not in {outcomes:?}");
        }
    }

    #[test]
    fn witness_rollback_and_changed_locals_are_seen_by_the_next_pass() {
        let mut env = Env::default();
        let ty = env.store.sort(0);
        let x = env.store.mk_fvar(ty, None);
        let y = env.store.mk_fvar(x, None);
        let e = env.store.app(y, y);
        let tc = TypeChecker::new(&mut env, OPTIONS);
        let mut r = Recording::new();
        r.register_fvar(&tc, x, 0).unwrap();
        let failed: R<()> = r.attempt(|r| {
            r.register_fvar(&tc, y, 1)?;
            assert_eq!(r.fvb(&tc, e)?, 2);
            Err(KernelError::operational("discard this branch".into()))
        });
        assert!(failed.is_err());
        assert!(r.fvb(&tc, e).unwrap_err().0.contains("unmapped"));
        r.register_fvar(&tc, y, 5).unwrap();
        assert_eq!(r.fvb(&tc, e).unwrap(), 6);

        // A cyclic local context is rejected, not followed.
        tc.env.store.lctx[0].ty = e;
        r.fvar_insert(x, FreeVariable { level: 0, ty: e });
        assert_eq!(r.fvb(&tc, e).unwrap_err().0, "cyclic free-variable type");
        assert!(Recording::operation_scope(&tc, &[e], &[], None).is_ok());

        tc.env.store.lctx[0] = crate::expr::LocalDecl {
            ty,
            value: Some(ty),
        };
        r.fvar_insert(x, FreeVariable { level: 0, ty });
        assert_eq!(
            r.fvb(&tc, e).unwrap_err().0,
            "invalid carried free-variable type"
        );
    }

    #[test]
    fn recorded_and_counted_rows_check_each_field_in_its_own_scope() {
        let mut env = Env::default();
        let u = env.store.levels.param(10);
        let v = env.store.levels.param(20);
        let tc = TypeChecker::new(&mut env, OPTIONS);
        for counted in [false, true] {
            for (source, target, ok) in [(10, 20, true), (10, 30, false), (30, 20, false)] {
                let mut r = Recording::new();
                if counted {
                    r.counts = Some(Default::default());
                }
                r.scope = vec![target];
                let start = r.scope_mark();
                let (vs, us) = (r.level_array(&[u, u]), r.level_array(&[v]));
                let fields = [("vs", vs), ("us", us), ("vs_prime", us)];
                r.push_in_scope(
                    "linsta-nil",
                    &fields,
                    &[],
                    false,
                    0,
                    (None, Some(&[source])),
                )
                .unwrap();
                let result = r.validate_scopes(&tc, start);
                assert_eq!(result.is_ok(), ok, "{counted} {source} {target}");
            }
        }
    }
}
