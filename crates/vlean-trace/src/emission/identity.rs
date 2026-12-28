//! Positional identities for certificate objects. Closed arena nodes are already
//! interned. For open nodes, intern the constructor and its translated children.
use super::*;
use crate::expr::Store;
use indexmap::{IndexMap, IndexSet};
use rustc_hash::FxBuildHasher;

pub(crate) type Id = u64;
const INTERNED: Id = 1 << 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Sort {
    Expr,
    Level,
    ExprArray,
    LevelArray,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Node {
    Param(usize),
    Succ(Id),
    Max(Id, Id),
    IMax(Id, Id),
    FVar(E, u64, Id),
    Opening(u64, Id),
    Sort(Id),
    Const(N, Id),
    App(Id, Id),
    Lam(Id, Id),
    Pi(Id, Id),
    Let(Id, Id, Id),
    Proj(N, u32, Id),
    Snoc(Sort, Id, Id),
}

pub(crate) struct Inputs<'a> {
    pub store: &'a Store,
    pub locals: &'a HashMap<E, FreeVariable>,
    pub openings: &'a IndexSet<E, FxBuildHasher>,
    pub expressions: &'a [Option<(u64, E)>],
    pub levels: &'a [Option<(u64, L)>],
}

/// An open input packed into one word: two bits of sort, thirty of scope index, then the handle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct Key(u64);

impl Key {
    pub fn new(sort: Sort, raw: u64, scope: u32) -> Self {
        // Expression and level handles are 32 bits wide; only an array index could be longer.
        let raw = match sort {
            Sort::Expr | Sort::Level => raw as u32,
            Sort::ExprArray | Sort::LevelArray => u32::try_from(raw).expect("array index"),
        };
        Self((sort as u64) << 62 | u64::from(scope) << 32 | u64::from(raw))
    }
}

/// A scope index guess, compared with the scope before use. It is no part of the state.
#[derive(Clone, Copy, Default, Debug)]
struct Hint(usize);
impl PartialEq for Hint {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}
impl Eq for Hint {}

#[derive(Clone, Copy)]
struct Scope<'a> {
    index: u32,
    names: &'a [N],
}

#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub(crate) struct Identities {
    active_locals: std::collections::HashSet<E, FxBuildHasher>,
    scopes: IndexSet<Vec<N>, FxBuildHasher>,
    last_scope: Hint,
    nodes: IndexSet<Node, FxBuildHasher>,
    inputs: IndexMap<Key, Id, FxBuildHasher>,
}

/// Inputs whose handle is already their identity in every scope.
fn is_closed(sort: Sort, raw: u64, data: &Inputs<'_>) -> bool {
    match sort {
        Sort::Expr => !data.store.has_fvar(raw as E) && !data.store.has_lparam(raw as E),
        Sort::Level => !data.store.levels.has_param(raw as L),
        Sort::ExprArray | Sort::LevelArray => raw == 0,
    }
}

impl Identities {
    pub fn mark(&self) -> [usize; 3] {
        [self.scopes.len(), self.nodes.len(), self.inputs.len()]
    }

    pub fn rollback(&mut self, [scopes, nodes, inputs]: [usize; 3]) {
        self.inputs.truncate(inputs);
        self.nodes.truncate(nodes);
        self.scopes.truncate(scopes);
    }

    fn intern(&mut self, node: Node) -> Id {
        INTERNED + self.nodes.insert_full(node).0 as Id
    }

    pub fn scope_index(&mut self, scope: &[N]) -> u32 {
        let Hint(last) = self.last_scope;
        if self.scopes.get_index(last).is_none_or(|s| s != scope) {
            let index = match self.scopes.get_index_of(scope) {
                Some(index) => index,
                None => self.scopes.insert_full(scope.to_vec()).0,
            };
            assert!(index < 1 << 30, "universe scope index");
            self.last_scope = Hint(index);
        }
        self.last_scope.0 as u32
    }

    pub fn id(&mut self, sort: Sort, raw: u64, scope: &[N], data: &Inputs<'_>) -> R<Id> {
        if is_closed(sort, raw, data) {
            return Ok(raw);
        }
        let index = self.scope_index(scope);
        let names = scope;
        self.open_id(sort, raw, Scope { index, names }, data)
    }

    fn child(&mut self, sort: Sort, raw: u32, scope: Scope<'_>, data: &Inputs<'_>) -> R<Id> {
        let raw = u64::from(raw);
        if is_closed(sort, raw, data) {
            return Ok(raw);
        }
        self.open_id(sort, raw, scope, data)
    }

    fn open_id(&mut self, sort: Sort, raw: u64, scope: Scope<'_>, data: &Inputs<'_>) -> R<Id> {
        let key = Key::new(sort, raw, scope.index);
        if let Some(&id) = self.inputs.get(&key) {
            return Ok(id);
        }
        let node = match sort {
            Sort::Expr => self.expression(raw as E, scope, data)?,
            Sort::Level => self.level(raw as L, scope, data)?,
            Sort::ExprArray => {
                return self.array(sort, raw, data.expressions, Sort::Expr, scope, data)
            }
            Sort::LevelArray => {
                return self.array(sort, raw, data.levels, Sort::Level, scope, data)
            }
        };
        let id = self.intern(node);
        self.inputs.insert(key, id);
        Ok(id)
    }

    fn expression(&mut self, e: E, scope: Scope<'_>, data: &Inputs<'_>) -> R<Node> {
        let mut child = |s, x: u32| self.child(s, x, scope, data);
        Ok(match data.store.node(e) {
            ExprNode::FVar(_) => {
                let var = data.locals.get(&e).ok_or_else(|| {
                    KernelError::operational("unmapped kernel free variable".into())
                })?;
                if !self.active_locals.insert(e) {
                    return Err(KernelError::operational("cyclic free-variable type".into()));
                }
                let ty = self.child(Sort::Expr, var.ty, scope, data);
                self.active_locals.remove(&e);
                let ty = ty?;
                if data.openings.contains(&e) {
                    Node::Opening(var.level, ty)
                } else {
                    Node::FVar(e, var.level, ty)
                }
            }
            ExprNode::Sort(l) => Node::Sort(child(Sort::Level, l)?),
            ExprNode::Const(n, ll) => {
                let mut prefix = 0;
                for &l in data.store.llist(ll) {
                    let entry = self.child(Sort::Level, l, scope, data)?;
                    prefix = self.intern(Node::Snoc(Sort::LevelArray, prefix, entry));
                }
                Node::Const(n, prefix)
            }
            ExprNode::App(a, b) => Node::App(child(Sort::Expr, a)?, child(Sort::Expr, b)?),
            ExprNode::Pi(a, b) => Node::Pi(child(Sort::Expr, a)?, child(Sort::Expr, b)?),
            ExprNode::Lam(a, b) => Node::Lam(child(Sort::Expr, a)?, child(Sort::Expr, b)?),
            ExprNode::Let(a, b, c) => Node::Let(
                child(Sort::Expr, a)?,
                child(Sort::Expr, b)?,
                child(Sort::Expr, c)?,
            ),
            ExprNode::Proj(n, i, e) => Node::Proj(n, i, child(Sort::Expr, e)?),
            _ => unreachable!("closed expression"),
        })
    }

    fn level(&mut self, l: L, scope: Scope<'_>, data: &Inputs<'_>) -> R<Node> {
        let mut child = |x: L| self.child(Sort::Level, x, scope, data);
        Ok(match data.store.levels.node(l) {
            LevelNode::Param(n) => {
                Node::Param(
                    scope.names.iter().position(|&p| p == n).ok_or_else(|| {
                        KernelError::operational("unbound universe parameter".into())
                    })?,
                )
            }
            LevelNode::Succ(a) => Node::Succ(child(a)?),
            LevelNode::Max(a, b) => Node::Max(child(a)?, child(b)?),
            LevelNode::IMax(a, b) => Node::IMax(child(a)?, child(b)?),
            LevelNode::Zero => unreachable!("closed level"),
        })
    }

    /// The caller has already missed `last` in the memo.
    fn array(
        &mut self,
        sort: Sort,
        last: u64,
        cells: &[Option<(u64, u32)>],
        entry_sort: Sort,
        scope: Scope<'_>,
        data: &Inputs<'_>,
    ) -> R<Id> {
        let cell = |p: u64| cells[p as usize].expect("nonempty snoc cell");
        // Usually only the last cell is new, and this stays empty.
        let mut later = Vec::new();
        let mut current = last;
        let (mut previous, mut entry) = cell(last);
        let mut prefix = loop {
            if previous == 0 {
                break 0;
            }
            if let Some(&id) = self.inputs.get(&Key::new(sort, previous, scope.index)) {
                break id;
            }
            later.push((current, entry));
            current = previous;
            (previous, entry) = cell(current);
        };
        loop {
            let entry_id = self.child(entry_sort, entry, scope, data)?;
            prefix = self.intern(Node::Snoc(sort, prefix, entry_id));
            self.inputs
                .insert(Key::new(sort, current, scope.index), prefix);
            match later.pop() {
                Some(next) => (current, entry) = next,
                None => return Ok(prefix),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Fixture {
        env: crate::env::Env,
        locals: HashMap<E, FreeVariable>,
        openings: IndexSet<E, FxBuildHasher>,
        expressions: Vec<Option<(u64, E)>>,
        levels: Vec<Option<(u64, L)>>,
        inputs: Vec<(Sort, u64)>,
    }

    impl Fixture {
        fn new() -> Self {
            let mut env = crate::env::Env::default();
            let s = &mut env.store;
            let (u, v) = (s.levels.param(17), s.levels.param(19));
            let levels: Vec<L> = [
                LevelNode::Succ(u),
                LevelNode::Max(u, v),
                LevelNode::Max(v, u),
                LevelNode::IMax(u, v),
            ]
            .into_iter()
            .map(|n| s.levels.mk(n))
            .chain([0, u, v])
            .collect();
            let sorts: Vec<E> = levels.iter().map(|&l| s.sort(l)).collect();
            let mut es = sorts.clone();
            let mut locals = HashMap::new();
            let mut openings = IndexSet::default();
            for (i, &ty) in sorts.iter().enumerate() {
                for level in 0..2 {
                    let x = s.mk_fvar(ty, None);
                    locals.insert(x, FreeVariable { level, ty });
                    if i % 2 == 0 {
                        openings.insert(x);
                    }
                    es.push(x);
                }
            }
            es.push(s.cnst(5, &[]));
            es.push(s.cnst(5, &[u, v]));
            es.push(s.cnst(5, &[v, u]));
            for i in 0..es.len() {
                let (a, b) = (es[i], es[(i * 7 + 3) % es.len()]);
                es.push(s.app(a, b));
                es.push(s.lam(a, b));
                es.push(s.pi(b, a));
            }
            let mut expressions = vec![None];
            for (i, &e) in es.iter().enumerate() {
                expressions.push(Some((i as u64 / 2, e)));
            }
            let mut level_arrays = vec![None];
            for i in 0..40 {
                level_arrays.push(Some((i / 2, levels[i as usize % levels.len()])));
            }
            let inputs = (es.iter().map(|&e| (Sort::Expr, e.into())))
                .chain(levels.iter().map(|&l| (Sort::Level, l.into())))
                .chain((0..expressions.len() as u64).map(|a| (Sort::ExprArray, a)))
                .chain((0..level_arrays.len() as u64).map(|a| (Sort::LevelArray, a)))
                .collect();
            Self {
                env,
                locals,
                openings,
                expressions,
                levels: level_arrays,
                inputs,
            }
        }

        fn data(&self) -> Inputs<'_> {
            Inputs {
                store: &self.env.store,
                locals: &self.locals,
                openings: &self.openings,
                expressions: &self.expressions,
                levels: &self.levels,
            }
        }

        /// The object an identity stands for, written out without sharing.
        fn show(&self, sort: Sort, raw: u64, scope: &[N]) -> String {
            let e = |x: E| self.show(Sort::Expr, x.into(), scope);
            let l = |x: L| self.show(Sort::Level, x.into(), scope);
            match sort {
                Sort::Expr => match self.env.store.node(raw as E) {
                    ExprNode::FVar(_) => {
                        let FreeVariable { level, ty } = self.locals[&(raw as E)];
                        if self.openings.contains(&(raw as E)) {
                            format!("(open {level} {})", e(ty))
                        } else {
                            format!("(fvar {raw} {level} {})", e(ty))
                        }
                    }
                    ExprNode::Sort(a) => format!("(sort {})", l(a)),
                    ExprNode::Const(n, ll) => {
                        let ls: Vec<_> = self.env.store.llist(ll).iter().map(|&x| l(x)).collect();
                        format!("(const {n} {ls:?})")
                    }
                    ExprNode::App(a, b) => format!("(app {} {})", e(a), e(b)),
                    ExprNode::Lam(a, b) => format!("(lam {} {})", e(a), e(b)),
                    ExprNode::Pi(a, b) => format!("(pi {} {})", e(a), e(b)),
                    _ => unreachable!("not in the fixture"),
                },
                Sort::Level => match self.env.store.levels.node(raw as L) {
                    LevelNode::Zero => "0".into(),
                    LevelNode::Param(n) => {
                        format!("#{}", scope.iter().position(|&p| p == n).unwrap())
                    }
                    LevelNode::Succ(a) => format!("(succ {})", l(a)),
                    LevelNode::Max(a, b) => format!("(max {} {})", l(a), l(b)),
                    LevelNode::IMax(a, b) => format!("(imax {} {})", l(a), l(b)),
                },
                Sort::ExprArray => match self.expressions[raw as usize] {
                    None => "[]".into(),
                    Some((p, x)) => format!("{}; {}", self.show(sort, p, scope), e(x)),
                },
                Sort::LevelArray => match self.levels[raw as usize] {
                    None => "[]".into(),
                    Some((p, x)) => format!("{}; {}", self.show(sort, p, scope), l(x)),
                },
            }
        }
    }

    #[test]
    fn identities_agree_exactly_with_the_objects_across_scopes_and_rollbacks() {
        let f = Fixture::new();
        let scopes: [&[N]; 3] = [&[17, 19], &[19, 17], &[17, 19, 23]];
        let mut ids = Identities::default();
        let mut mark = ids.mark();
        let mut before = ids.clone();
        // The first two passes are undone, after an odd and an even number of scope changes.
        for pass in 0..3 {
            let mut objects = HashMap::new();
            let mut seen = HashMap::new();
            // Visit arrays from the end first, so that long prefixes are pending.
            for (i, &(sort, raw)) in f.inputs.iter().rev().enumerate() {
                for k in 0..=(pass + 1) {
                    let scope = scopes[(i + k) % scopes.len()];
                    let id = ids.id(sort, raw, scope, &f.data()).unwrap();
                    assert_eq!(ids.id(sort, raw, scope, &f.data()).unwrap(), id);
                    // The sort is known from the field, so identities need not separate sorts.
                    let object = (sort, f.show(sort, raw, scope));
                    assert_eq!(*objects.entry(object.clone()).or_insert(id), id);
                    assert_eq!(seen.entry((sort, id)).or_insert(object.clone()), &object);
                }
            }
            if pass < 2 {
                ids.rollback(mark);
                assert_eq!(ids, before);
                // Continue from a nonempty state on the next pass.
                if pass == 0 {
                    ids.id(Sort::Expr, f.inputs[1].1, scopes[1], &f.data())
                        .unwrap();
                    mark = ids.mark();
                    before = ids.clone();
                }
            }
        }
    }

    #[test]
    fn a_scope_removed_by_rollback_is_not_found_again_by_its_index() {
        let mut f = Fixture::new();
        let param = f.env.store.levels.param(17).into();
        let mut ids = Identities::default();
        let mark = ids.mark();
        let first = ids.id(Sort::Level, param, &[17, 19], &f.data()).unwrap();
        ids.rollback(mark);
        ids.id(Sort::Level, param, &[19, 17], &f.data()).unwrap();
        // The other scope now has the index of the removed one.
        assert_eq!(ids.scopes.get_index(0), Some(&vec![19, 17]));
        assert_eq!(
            ids.nodes.get_index(0),
            Some(&Node::Param(1)),
            "stale position"
        );
        let again = ids.id(Sort::Level, param, &[17, 19], &f.data()).unwrap();
        assert_eq!((first, again), (INTERNED, INTERNED + 1));
    }

    #[test]
    fn malformed_inputs_fail_every_time_and_leave_the_memo_usable() {
        let mut f = Fixture::new();
        let s = &mut f.env.store;
        let ty = s.sort(0);
        let (x, y) = (s.mk_fvar(ty, None), s.mk_fvar(ty, None));
        let pair = s.app(x, y);
        let u = s.levels.param(17);
        let param = s.sort(u);
        let mut ids = Identities::default();
        let error = |ids: &mut Identities, f: &Fixture, e: E| {
            ids.id(Sort::Expr, e.into(), &[], &f.data()).unwrap_err().0
        };
        for _ in 0..2 {
            assert_eq!(error(&mut ids, &f, pair), "unmapped kernel free variable");
            assert_eq!(error(&mut ids, &f, param), "unbound universe parameter");
        }
        f.locals.insert(x, FreeVariable { level: 0, ty: y });
        f.locals.insert(y, FreeVariable { level: 1, ty: x });
        for _ in 0..2 {
            assert_eq!(error(&mut ids, &f, pair), "cyclic free-variable type");
            assert!(ids.active_locals.is_empty());
        }
        f.locals.insert(y, FreeVariable { level: 0, ty });
        ids.id(Sort::Expr, pair.into(), &[], &f.data()).unwrap();
    }

    #[test]
    fn long_arrays_are_identified_without_recursion() {
        let mut f = Fixture::new();
        let n = 200_000;
        let e = f.inputs[7].1 as E;
        f.expressions = std::iter::once(None)
            .chain((0..n).map(|p| Some((p, e))))
            .collect();
        let mut ids = Identities::default();
        let scope = [17, 19];
        let id = ids.id(Sort::ExprArray, n, &scope, &f.data()).unwrap();
        let prefix = ids.id(Sort::ExprArray, n - 1, &scope, &f.data()).unwrap();
        assert_ne!(id, prefix);
        assert!(ids.id(Sort::ExprArray, 1, &scope, &f.data()).unwrap() < prefix);
    }
}
