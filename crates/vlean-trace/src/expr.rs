//! Port of `kernel/expr.cpp`, `instantiate.cpp`, `abstract.cpp`, `replace_fn.cpp`, and the free
//! variable part of `local_ctx.cpp`.
//!
//! Expressions are hash-consed into one arena. Binder names, binder info, and metadata are not
//! represented: the kernel's equality (`expr_eq_fn` without binder-info comparison) ignores them.

use num_bigint::BigUint;
use rustc_hash::FxHashMap;
use std::sync::Arc;

use crate::index::NodeIndex;
use crate::level::{Levels, L};

/// Hash-consing index with an optional immutable input prefix. After fork,
/// inserts resize only the worker's scratch table. Rollback across the split
/// is supported for callers retaining a checkpoint older than the freeze.
#[derive(Clone)]
pub(crate) struct InternIndex<K, V> {
    scratch: FxHashMap<K, V>,
    input: Arc<FxHashMap<K, V>>,
}
impl<K, V> Default for InternIndex<K, V> {
    fn default() -> Self {
        Self {
            scratch: FxHashMap::default(),
            input: Arc::default(),
        }
    }
}
impl<K: Eq + std::hash::Hash + Clone, V: Clone> InternIndex<K, V> {
    pub(crate) fn freeze(&mut self) {
        if self.input.is_empty() {
            self.input = Arc::new(std::mem::take(&mut self.scratch));
        }
    }
    pub(crate) fn release_empty_scratch(&mut self) {
        if self.scratch.is_empty() {
            self.scratch = FxHashMap::default();
        }
    }

    pub(crate) fn get<Q: Eq + std::hash::Hash + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        K: std::borrow::Borrow<Q>,
    {
        self.scratch.get(key).or_else(|| self.input.get(key))
    }
    pub(crate) fn insert(&mut self, key: K, value: V) {
        self.scratch.insert(key, value);
    }
    pub(crate) fn remove(&mut self, key: &K) {
        if self.scratch.remove(key).is_none() {
            Arc::make_mut(&mut self.input).remove(key);
        }
    }
}

/// Imported nodes keep their original indices in every worker. Appending a
/// derived node never copies the input and rollback usually touches only the tail.
#[derive(Clone)]
struct Arena<T> {
    input: Arc<Vec<T>>,
    tail: Vec<T>,
}
impl<T> Default for Arena<T> {
    fn default() -> Self {
        Self {
            input: Arc::default(),
            tail: Vec::new(),
        }
    }
}
impl<T: Clone> Arena<T> {
    fn freeze(&mut self) {
        if self.input.is_empty() {
            self.input = Arc::new(std::mem::take(&mut self.tail));
        }
    }
    fn len(&self) -> usize {
        self.input.len() + self.tail.len()
    }
    fn push(&mut self, value: T) {
        self.tail.push(value);
    }
    fn truncate(&mut self, len: usize) {
        self.tail.truncate(len.saturating_sub(self.input.len()));
        if len < self.input.len() {
            Arc::make_mut(&mut self.input).truncate(len);
        }
    }
}
impl<T> std::ops::Index<usize> for Arena<T> {
    type Output = T;
    fn index(&self, i: usize) -> &T {
        if i < self.input.len() {
            &self.input[i]
        } else {
            &self.tail[i - self.input.len()]
        }
    }
}

pub type E = u32;
/// Level-list identifier.
pub type LL = u32;
/// Name identifier (export name index).
pub type N = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExprNode {
    BVar(u32),
    FVar(u32),
    Sort(L),
    Const(N, LL),
    App(E, E),
    Lam(E, E),
    Pi(E, E),
    Let(E, E, E),
    Proj(N, u32, E),
    /// Index into `Store::nats`.
    NatLit(u32),
    /// Index into `Store::strs`.
    StrLit(u32),
}

/// A free variable's local declaration (`local_decl`).
#[derive(Clone, Copy, Debug)]
pub struct LocalDecl {
    pub ty: E,
    pub value: Option<E>,
}

#[derive(Default)]
pub struct Store {
    pub levels: Levels,
    nodes: Arena<ExprNode>,
    lbr: Arena<u32>,
    has_fvar: Arena<bool>,
    has_lparam: Arena<bool>,
    /// Nodes outside `input_index`.
    map: FxHashMap<ExprNode, E>,
    /// The nodes of `nodes.input`.
    input_index: Arc<NodeIndex>,
    llists: Arena<Box<[L]>>,
    llist_map: InternIndex<Box<[L]>, LL>,
    pub nats: Vec<BigUint>,
    nat_map: InternIndex<BigUint, u32>,
    pub strs: Vec<String>,
    str_map: InternIndex<String, u32>,
    /// Local context: free variable id -> declaration (`local_ctx`). Ids are never reused.
    pub lctx: Vec<LocalDecl>,
    retention_token: Arc<()>,
    rollback_revision: u64,
}

/// Sizes of the arenas at a point in time (`Store::checkpoint`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Checkpoint {
    levels: usize,
    nodes: usize,
    llists: usize,
    nats: usize,
    strs: usize,
    lctx: usize,
}

/// A batch's live arena identity, sizes, and rollback revisions. Keeping identity
/// tokens alive also prevents a replacement arena from reusing their addresses.
#[derive(Clone, Debug)]
pub(crate) struct ArenaRetention {
    store: Arc<()>,
    levels: Arc<()>,
    sizes: Checkpoint,
    store_revision: u64,
    level_revision: u64,
}
impl PartialEq for ArenaRetention {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.store, &other.store)
            && Arc::ptr_eq(&self.levels, &other.levels)
            && self.sizes == other.sizes
            && self.store_revision == other.store_revision
            && self.level_revision == other.level_revision
    }
}
impl Eq for ArenaRetention {}

impl Store {
    pub(crate) fn for_worker(&self) -> Self {
        Self {
            levels: self.levels.for_worker(),
            nodes: self.nodes.clone(),
            lbr: self.lbr.clone(),
            has_fvar: self.has_fvar.clone(),
            has_lparam: self.has_lparam.clone(),
            map: self.map.clone(),
            input_index: self.input_index.clone(),
            llists: self.llists.clone(),
            llist_map: self.llist_map.clone(),
            nats: self.nats.clone(),
            nat_map: self.nat_map.clone(),
            strs: self.strs.clone(),
            str_map: self.str_map.clone(),
            lctx: self.lctx.clone(),
            // Retention stamps from another worker must never match.
            ..Default::default()
        }
    }

    /// The imported nodes. Rolling back into them replaces the shared allocation.
    pub(crate) fn input(&self) -> &Arc<Vec<ExprNode>> {
        &self.nodes.input
    }

    pub(crate) fn retention_stamp(&self) -> ArenaRetention {
        ArenaRetention {
            store: self.retention_token.clone(),
            levels: self.levels.retention_token().clone(),
            sizes: self.checkpoint(),
            store_revision: self.rollback_revision,
            level_revision: self.levels.rollback_revision(),
        }
    }
    pub(crate) fn retains(&self, stamp: &ArenaRetention) -> bool {
        let now = self.checkpoint();
        let old = stamp.sizes;
        Arc::ptr_eq(&self.retention_token, &stamp.store)
            && Arc::ptr_eq(self.levels.retention_token(), &stamp.levels)
            && self.rollback_revision == stamp.store_revision
            && self.levels.rollback_revision() == stamp.level_revision
            && now.nodes >= old.nodes
            && now.levels >= old.levels
            && now.lctx >= old.lctx
            && now.llists >= old.llists
            && now.nats >= old.nats
            && now.strs >= old.strs
    }

    pub fn checkpoint(&self) -> Checkpoint {
        Checkpoint {
            levels: self.levels.checkpoint(),
            nodes: self.nodes.len(),
            llists: self.llists.len(),
            nats: self.nats.len(),
            strs: self.strs.len(),
            lctx: self.lctx.len(),
        }
    }

    /// Callers must not keep identifiers created after `cp`.
    pub fn rollback(&mut self, cp: Checkpoint) {
        if cp.nodes < self.nodes.len()
            || cp.llists < self.llists.len()
            || cp.nats < self.nats.len()
            || cp.strs < self.strs.len()
            || cp.lctx < self.lctx.len()
        {
            self.rollback_revision = self
                .rollback_revision
                .checked_add(1)
                .expect("store rollback revision overflow");
        }
        for i in cp.nodes..self.nodes.len() {
            self.map.remove(&self.nodes[i]);
        }
        let keeps_input = cp.nodes >= self.nodes.input.len();
        self.nodes.truncate(cp.nodes);
        if !keeps_input {
            self.input_index = Arc::new(NodeIndex::new(&self.nodes.input));
        }
        self.lbr.truncate(cp.nodes);
        self.has_fvar.truncate(cp.nodes);
        self.has_lparam.truncate(cp.nodes);
        for i in cp.llists..self.llists.len() {
            self.llist_map.remove(&self.llists[i]);
        }
        self.llists.truncate(cp.llists);
        for i in cp.nats..self.nats.len() {
            self.nat_map.remove(&self.nats[i]);
        }
        self.nats.truncate(cp.nats);
        for i in cp.strs..self.strs.len() {
            self.str_map.remove(&self.strs[i]);
        }
        self.strs.truncate(cp.strs);
        self.lctx.truncate(cp.lctx);
        self.levels.rollback(cp.levels);
    }

    pub fn new() -> Self {
        Self {
            levels: Levels::new(),
            ..Default::default()
        }
    }

    /// Install the nodes of an export as the input of an empty store. They are distinct and refer
    /// only to earlier ones. `lbr` and `has_lparam` hold their properties.
    pub(crate) fn set_input(&mut self, nodes: Vec<ExprNode>, lbr: Vec<u32>, has_lparam: Vec<bool>) {
        assert!(self.is_empty());
        self.input_index = Arc::new(NodeIndex::new(&nodes));
        self.has_fvar.input = Arc::new(vec![false; nodes.len()]);
        self.nodes.input = Arc::new(nodes);
        self.lbr.input = Arc::new(lbr);
        self.has_lparam.input = Arc::new(has_lparam);
    }

    pub fn node(&self, e: E) -> ExprNode {
        self.nodes[e as usize]
    }
    /// `get_loose_bvar_range`
    pub fn lbr(&self, e: E) -> u32 {
        self.lbr[e as usize]
    }
    pub fn has_loose_bvars(&self, e: E) -> bool {
        self.lbr(e) > 0
    }
    pub fn has_fvar(&self, e: E) -> bool {
        self.has_fvar[e as usize]
    }
    /// `has_param_univ`
    pub fn has_lparam(&self, e: E) -> bool {
        self.has_lparam[e as usize]
    }
    pub fn llist(&self, l: LL) -> &[L] {
        &self.llists[l as usize]
    }
    pub fn len(&self) -> usize {
        self.nodes.len()
    }
    pub fn is_empty(&self) -> bool {
        self.nodes.len() == 0
    }

    pub fn mk_llist(&mut self, ls: &[L]) -> LL {
        if let Some(&i) = self.llist_map.get(ls) {
            return i;
        }
        let i = LL::try_from(self.llists.len()).expect("recorder level-list index exceeds u32");
        self.llists.push(ls.into());
        self.llist_map.insert(ls.into(), i);
        i
    }

    /// Keep the loaded export's expression index on shared, read-only pages when
    /// coverage workers fork. Per-declaration hash insertions then touch a small
    /// scratch table, even when the input index has millions of buckets.
    pub fn separate_input_index(&mut self) {
        if self.nodes.input.is_empty() {
            self.nodes.freeze();
            self.input_index = Arc::new(NodeIndex::new(&self.nodes.input));
            self.map = FxHashMap::default();
        }
        self.lbr.freeze();
        self.has_fvar.freeze();
        self.has_lparam.freeze();
        self.llists.freeze();
        self.llist_map.freeze();
        self.nat_map.freeze();
        self.str_map.freeze();
        self.levels.freeze_index();
    }

    /// Reclaim empty hash tables after a one-shot recorder has rolled back.
    /// The frozen input index and all live identifiers are unchanged.
    pub fn release_empty_scratch_indices(&mut self) {
        if self.map.is_empty() {
            self.map = FxHashMap::default();
        }
        self.llist_map.release_empty_scratch();
        self.nat_map.release_empty_scratch();
        self.str_map.release_empty_scratch();
        self.levels.release_empty_scratch_index();
    }

    pub fn mk(&mut self, n: ExprNode) -> E {
        if let Some(&e) = self.map.get(&n) {
            return e;
        }
        // Every imported expression refers only to earlier nodes. In particular
        // substitution results with a fresh child cannot hit the large shared
        // table, even when every other argument was in the export.
        let input = self.nodes.input.len();
        if input > 0 {
            let imported = match n {
                ExprNode::App(a, b) | ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => {
                    (a.max(b) as usize) < input
                }
                ExprNode::Let(a, b, c) => (a.max(b).max(c) as usize) < input,
                ExprNode::Proj(_, _, e) => (e as usize) < input,
                _ => true,
            };
            if imported {
                if let Some(e) = self.input_index.get(&n, &self.nodes.input) {
                    return e;
                }
            }
        }
        let (lbr, fv, lp) = match n {
            ExprNode::BVar(i) => (i + 1, false, false),
            ExprNode::FVar(_) => (0, true, false),
            ExprNode::Sort(l) => (0, false, self.levels.has_param(l)),
            ExprNode::Const(_, ls) => (
                0,
                false,
                self.llist(ls).iter().any(|&l| self.levels.has_param(l)),
            ),
            ExprNode::App(f, a) => (
                self.lbr(f).max(self.lbr(a)),
                self.has_fvar(f) || self.has_fvar(a),
                self.has_lparam(f) || self.has_lparam(a),
            ),
            ExprNode::Lam(t, b) | ExprNode::Pi(t, b) => (
                self.lbr(t).max(self.lbr(b).saturating_sub(1)),
                self.has_fvar(t) || self.has_fvar(b),
                self.has_lparam(t) || self.has_lparam(b),
            ),
            ExprNode::Let(t, v, b) => (
                self.lbr(t)
                    .max(self.lbr(v))
                    .max(self.lbr(b).saturating_sub(1)),
                self.has_fvar(t) || self.has_fvar(v) || self.has_fvar(b),
                self.has_lparam(t) || self.has_lparam(v) || self.has_lparam(b),
            ),
            ExprNode::Proj(_, _, e) => (self.lbr(e), self.has_fvar(e), self.has_lparam(e)),
            ExprNode::NatLit(_) | ExprNode::StrLit(_) => (0, false, false),
        };
        let e = E::try_from(self.nodes.len()).expect("recorder expression index exceeds u32");
        self.nodes.push(n);
        self.lbr.push(lbr);
        self.has_fvar.push(fv);
        self.has_lparam.push(lp);
        self.map.insert(n, e);
        e
    }

    pub fn bvar(&mut self, i: u32) -> E {
        self.mk(ExprNode::BVar(i))
    }
    pub fn sort(&mut self, l: L) -> E {
        self.mk(ExprNode::Sort(l))
    }
    pub fn cnst(&mut self, n: N, ls: &[L]) -> E {
        let ll = self.mk_llist(ls);
        self.mk(ExprNode::Const(n, ll))
    }
    pub fn app(&mut self, f: E, a: E) -> E {
        self.mk(ExprNode::App(f, a))
    }
    pub fn lam(&mut self, t: E, b: E) -> E {
        self.mk(ExprNode::Lam(t, b))
    }
    pub fn pi(&mut self, t: E, b: E) -> E {
        self.mk(ExprNode::Pi(t, b))
    }
    pub fn nat_lit(&mut self, n: BigUint) -> E {
        let i = self.nat_index(n);
        self.mk(ExprNode::NatLit(i))
    }
    pub(crate) fn nat_index(&mut self, n: BigUint) -> u32 {
        match self.nat_map.get(&n) {
            Some(&i) => i,
            None => {
                let i = u32::try_from(self.nats.len())
                    .expect("recorder natural literal index exceeds u32");
                self.nats.push(n.clone());
                self.nat_map.insert(n, i);
                i
            }
        }
    }
    pub(crate) fn nat_digits(&self, i: u32) -> Vec<u32> {
        let mut digits: Vec<_> = self.nats[i as usize]
            .to_bytes_le()
            .chunks(3)
            .map(|b| {
                b.iter()
                    .enumerate()
                    .fold(0, |word, (i, b)| word | u32::from(*b) << (8 * i))
            })
            .collect();
        if digits.last() == Some(&0) {
            digits.pop();
        }
        digits
    }
    pub fn str_lit(&mut self, s: String) -> E {
        let i = self.str_index(s);
        self.mk(ExprNode::StrLit(i))
    }
    pub(crate) fn str_index(&mut self, s: String) -> u32 {
        match self.str_map.get(&s) {
            Some(&i) => i,
            None => {
                let i = u32::try_from(self.strs.len())
                    .expect("recorder string literal index exceeds u32");
                self.strs.push(s.clone());
                self.str_map.insert(s, i);
                i
            }
        }
    }
    /// `mk_app(f, args)`
    pub fn apps(&mut self, mut f: E, args: &[E]) -> E {
        for &a in args {
            f = self.app(f, a);
        }
        f
    }

    /// `mk_local_decl`: a fresh free variable with type `ty` (and a value for `let`).
    pub fn mk_fvar(&mut self, ty: E, value: Option<E>) -> E {
        let id = u32::try_from(self.lctx.len()).expect("recorder local context index exceeds u32");
        self.lctx.push(LocalDecl { ty, value });
        self.mk(ExprNode::FVar(id))
    }
    pub fn local_decl(&self, fvar: E) -> Option<LocalDecl> {
        match self.node(fvar) {
            ExprNode::FVar(id) => self.lctx.get(id as usize).copied(),
            _ => None,
        }
    }

    /// `get_app_fn`
    pub fn app_fn(&self, mut e: E) -> E {
        while let ExprNode::App(f, _) = self.node(e) {
            e = f;
        }
        e
    }
    /// `get_app_args`
    pub fn app_args(&self, mut e: E) -> Vec<E> {
        let mut args = vec![];
        while let ExprNode::App(f, a) = self.node(e) {
            args.push(a);
            e = f;
        }
        args.reverse();
        args
    }
    /// `get_app_num_args`
    pub fn app_num_args(&self, mut e: E) -> usize {
        let mut n = 0;
        while let ExprNode::App(f, _) = self.node(e) {
            n += 1;
            e = f;
        }
        n
    }

    /// Visit the syntax tree, without reading the types of free variables.
    pub(crate) fn any_subterm(&self, root: E, mut predicate: impl FnMut(ExprNode) -> bool) -> bool {
        let mut seen = rustc_hash::FxHashSet::default();
        let mut pending = vec![root];
        while let Some(e) = pending.pop() {
            if !seen.insert(e) {
                continue;
            }
            let node = self.node(e);
            if predicate(node) {
                return true;
            }
            match node {
                ExprNode::App(f, a) | ExprNode::Pi(f, a) | ExprNode::Lam(f, a) => {
                    pending.extend([f, a]);
                }
                ExprNode::Let(t, v, b) => pending.extend([t, v, b]),
                ExprNode::Proj(_, _, a) => pending.push(a),
                _ => {}
            }
        }
        false
    }

    /// `replace_fn`, with an (expression, offset) cache.
    pub(crate) fn replace_subterms(
        &mut self,
        root: E,
        mut rewrite: impl FnMut(&mut Store, E) -> crate::tc::R<Option<E>>,
    ) -> crate::tc::R<E> {
        let mut error = None;
        let result = self.replace(
            root,
            0,
            &mut |store, e, _| {
                if error.is_some() {
                    return Some(e);
                }
                match rewrite(store, e) {
                    Ok(replacement) => replacement,
                    Err(err) => {
                        error = Some(err);
                        Some(e)
                    }
                }
            },
            &mut FxHashMap::default(),
        );
        error.map_or(Ok(result), Err)
    }

    fn replace(
        &mut self,
        e: E,
        offset: u32,
        f: &mut dyn FnMut(&mut Store, E, u32) -> Option<E>,
        cache: &mut FxHashMap<(E, u32), E>,
    ) -> E {
        if let Some(&r) = cache.get(&(e, offset)) {
            return r;
        }
        let r = if let Some(r) = f(self, e, offset) {
            r
        } else {
            match self.node(e) {
                ExprNode::App(a, b) => {
                    let a2 = self.replace(a, offset, f, cache);
                    let b2 = self.replace(b, offset, f, cache);
                    self.mk(ExprNode::App(a2, b2))
                }
                ExprNode::Lam(t, b) => {
                    let t2 = self.replace(t, offset, f, cache);
                    let b2 = self.replace(b, offset + 1, f, cache);
                    self.mk(ExprNode::Lam(t2, b2))
                }
                ExprNode::Pi(t, b) => {
                    let t2 = self.replace(t, offset, f, cache);
                    let b2 = self.replace(b, offset + 1, f, cache);
                    self.mk(ExprNode::Pi(t2, b2))
                }
                ExprNode::Let(t, v, b) => {
                    let t2 = self.replace(t, offset, f, cache);
                    let v2 = self.replace(v, offset, f, cache);
                    let b2 = self.replace(b, offset + 1, f, cache);
                    self.mk(ExprNode::Let(t2, v2, b2))
                }
                ExprNode::Proj(s, i, a) => {
                    let a2 = self.replace(a, offset, f, cache);
                    self.mk(ExprNode::Proj(s, i, a2))
                }
                _ => e,
            }
        };
        cache.insert((e, offset), r);
        r
    }

    /// `lift_loose_bvars(e, s, d)`
    pub fn lift_loose_bvars_from(&mut self, e: E, s: u32, d: u32) -> E {
        if d == 0 || s >= self.lbr(e) {
            return e;
        }
        let mut cache = FxHashMap::default();
        self.replace(
            e,
            0,
            &mut |st, m, offset| {
                let s1 = s + offset;
                if s1 >= st.lbr(m) {
                    return Some(m);
                }
                if let ExprNode::BVar(i) = st.node(m) {
                    if i >= s1 {
                        return Some(st.bvar(i + d));
                    }
                }
                None
            },
            &mut cache,
        )
    }
    pub fn lift_loose_bvars(&mut self, e: E, d: u32) -> E {
        self.lift_loose_bvars_from(e, 0, d)
    }

    /// `lower_loose_bvars(e, s, d)`
    pub fn lower_loose_bvars_from(&mut self, e: E, s: u32, d: u32) -> E {
        if d == 0 || s >= self.lbr(e) {
            return e;
        }
        let mut cache = FxHashMap::default();
        self.replace(
            e,
            0,
            &mut |st, m, offset| {
                let s1 = s + offset;
                if s1 >= st.lbr(m) {
                    return Some(m);
                }
                if let ExprNode::BVar(i) = st.node(m) {
                    if i >= s1 {
                        return Some(st.bvar(i - d));
                    }
                }
                None
            },
            &mut cache,
        )
    }
    pub fn lower_loose_bvars(&mut self, e: E, d: u32) -> E {
        self.lower_loose_bvars_from(e, d, d)
    }

    pub fn has_loose_bvar(&self, e: E, i: u32) -> bool {
        if i >= self.lbr(e) {
            return false;
        }
        match self.node(e) {
            ExprNode::BVar(j) => j == i,
            ExprNode::App(a, b) => self.has_loose_bvar(a, i) || self.has_loose_bvar(b, i),
            ExprNode::Lam(t, b) | ExprNode::Pi(t, b) => {
                self.has_loose_bvar(t, i) || self.has_loose_bvar(b, i + 1)
            }
            ExprNode::Let(t, v, b) => {
                self.has_loose_bvar(t, i)
                    || self.has_loose_bvar(v, i)
                    || self.has_loose_bvar(b, i + 1)
            }
            ExprNode::Proj(_, _, a) => self.has_loose_bvar(a, i),
            _ => false,
        }
    }

    /// `instantiate(a, s, n, subst)`: bound variable `s + j` becomes `subst[j]` for `j < n`, higher
    /// indices are lowered by `n`.
    pub fn instantiate_from(&mut self, a: E, s: u32, subst: &[E]) -> E {
        let n = u32::try_from(subst.len()).expect("recorder substitution length exceeds u32");
        if s >= self.lbr(a) || n == 0 {
            return a;
        }
        let mut cache = FxHashMap::default();
        self.replace(
            a,
            0,
            &mut |st, m, offset| {
                let s1 = s + offset;
                if s1 >= st.lbr(m) {
                    return Some(m);
                }
                if let ExprNode::BVar(i) = st.node(m) {
                    if i >= s1 {
                        if i < s1 + n {
                            let v = subst[(i - s1) as usize];
                            return Some(st.lift_loose_bvars(v, offset));
                        } else {
                            return Some(st.bvar(i - n));
                        }
                    }
                }
                None
            },
            &mut cache,
        )
    }
    /// `instantiate(e, n, s)`
    pub fn instantiate(&mut self, a: E, subst: &[E]) -> E {
        self.instantiate_from(a, 0, subst)
    }
    /// `instantiate(e, s)` with one value
    pub fn instantiate1(&mut self, a: E, v: E) -> E {
        self.instantiate_from(a, 0, &[v])
    }

    /// `instantiate_rev(a, n, subst)`: bound variable `j` becomes `subst[n - j - 1]`.
    pub fn instantiate_rev(&mut self, a: E, subst: &[E]) -> E {
        if !self.has_loose_bvars(a) || subst.is_empty() {
            return a;
        }
        let n = u32::try_from(subst.len()).expect("recorder substitution length exceeds u32");
        let mut cache = FxHashMap::default();
        self.replace(
            a,
            0,
            &mut |st, m, offset| {
                if offset >= st.lbr(m) {
                    return Some(m);
                }
                if let ExprNode::BVar(i) = st.node(m) {
                    if i >= offset {
                        if i < offset + n {
                            let v = subst[(n - (i - offset) - 1) as usize];
                            return Some(st.lift_loose_bvars(v, offset));
                        } else {
                            return Some(st.bvar(i - n));
                        }
                    }
                }
                None
            },
            &mut cache,
        )
    }

    /// `abstract(e, n, subst)`: free variable `subst[i]` becomes `bvar(offset + n - i - 1)`.
    pub fn abstract_fvars(&mut self, e: E, subst: &[E]) -> E {
        if !self.has_fvar(e) {
            return e;
        }
        let n = u32::try_from(subst.len()).expect("recorder substitution length exceeds u32");
        let mut cache = FxHashMap::default();
        self.replace(
            e,
            0,
            &mut |st, m, offset| {
                if !st.has_fvar(m) {
                    return Some(m);
                }
                if let ExprNode::FVar(_) = st.node(m) {
                    let mut i = n;
                    while i > 0 {
                        i -= 1;
                        if subst[i as usize] == m {
                            return Some(st.bvar(offset + n - i - 1));
                        }
                    }
                    return Some(m);
                }
                None
            },
            &mut cache,
        )
    }

    pub fn instantiate_lparams(&mut self, e: E, lps: &[u32], ls: &[L]) -> E {
        if !self.has_lparam(e) {
            return e;
        }
        let mut cache = FxHashMap::default();
        self.replace(
            e,
            0,
            &mut |st, m, _| {
                if !st.has_lparam(m) {
                    return Some(m);
                }
                match st.node(m) {
                    ExprNode::Const(c, us) => {
                        let us: Vec<L> = st.llist(us).to_vec();
                        let new: Vec<L> = us
                            .iter()
                            .map(|&u| st.levels.instantiate(u, lps, ls))
                            .collect();
                        Some(st.cnst(c, &new))
                    }
                    ExprNode::Sort(l) => {
                        let l2 = st.levels.instantiate(l, lps, ls);
                        Some(st.sort(l2))
                    }
                    _ => None,
                }
            },
            &mut cache,
        )
    }

    pub fn cheap_beta_reduce(&mut self, e: E) -> E {
        if !matches!(self.node(e), ExprNode::App(..)) {
            return e;
        }
        let mut f = self.app_fn(e);
        if !matches!(self.node(f), ExprNode::Lam(..)) {
            return e;
        }
        let args = self.app_args(e);
        let mut i = 0;
        while let ExprNode::Lam(_, b) = self.node(f) {
            if i >= args.len() {
                break;
            }
            i += 1;
            f = b;
        }
        if !self.has_loose_bvars(f) {
            self.apps(f, &args[i..])
        } else if let ExprNode::BVar(j) = self.node(f) {
            let h = args[i - j as usize - 1];
            self.apps(h, &args[i..])
        } else {
            e
        }
    }

    /// `apply_beta(f, num_rev_args, rev_args, preserve_data = false, zeta = false)` with the
    /// arguments in application order.
    pub fn apply_beta(&mut self, f: E, args: &[E]) -> E {
        let mut rev: Vec<E> = args.to_vec();
        rev.reverse();
        self.apply_beta_rec(f, 0, &rev)
    }

    fn apply_beta_rec(&mut self, e: E, i: usize, rev: &[E]) -> E {
        let n = rev.len();
        if let ExprNode::Lam(_, b) = self.node(e) {
            if i + 1 < n {
                return self.apply_beta_rec(b, i + 1, rev);
            } else {
                return self.instantiate(b, rev);
            }
        }
        let m = n - i;
        let body = self.instantiate_from(e, 0, &rev[m..]);
        let mut args: Vec<E> = rev[..m].to_vec();
        args.reverse();
        self.apps(body, &args)
    }

    pub fn is_head_beta(&self, e: E) -> bool {
        matches!(self.node(e), ExprNode::App(..))
            && matches!(self.node(self.app_fn(e)), ExprNode::Lam(..))
    }

    pub fn head_beta_reduce(&mut self, e: E) -> E {
        if !self.is_head_beta(e) {
            return e;
        }
        let f = self.app_fn(e);
        let args = self.app_args(e);
        let r = self.apply_beta(f, &args);
        self.head_beta_reduce(r)
    }
}

#[cfg(test)]
mod coverage_store_tests {
    use super::*;

    #[test]
    fn rollback_across_the_forked_index_keeps_interned_ids_valid() {
        let mut store = Store::new();
        let first = store.bvar(0);
        let cp = store.checkpoint();
        let second = store.bvar(1);
        store.separate_input_index();
        assert_eq!(store.bvar(1), second);
        let mut worker = store.for_worker();
        assert!(!worker.retains(&store.retention_stamp()));
        assert!(Arc::ptr_eq(&worker.nodes.input, &store.nodes.input));
        let id = store.app(first, second);
        let derived = store.app(id, first);
        assert_eq!(store.app(id, first), derived);
        store.separate_input_index();
        assert_eq!(store.app(id, first), derived);
        assert_eq!(worker.app(second, first), id);
        assert_ne!(worker.node(id), store.node(id));
        store.rollback(cp);
        assert_eq!(store.bvar(0), first);
        assert_eq!(store.sort(crate::level::ZERO), second);
        assert_ne!(store.bvar(1), second);
        assert_eq!(worker.bvar(1), second);
        assert_eq!(worker.node(second), ExprNode::BVar(1));
    }
}
