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

#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub(crate) struct Identities {
    active_locals: std::collections::HashSet<E, FxBuildHasher>,
    scopes: IndexSet<Vec<N>, FxBuildHasher>,
    nodes: IndexSet<Node, FxBuildHasher>,
    inputs: IndexMap<(Sort, u64, usize), Id, FxBuildHasher>,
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

    pub fn id(&mut self, sort: Sort, raw: u64, scope: &[N], data: &Inputs<'_>) -> R<Id> {
        match sort {
            Sort::Expr if !data.store.has_fvar(raw as E) && !data.store.has_lparam(raw as E) => {
                return Ok(raw)
            }
            Sort::Level if !data.store.levels.has_param(raw as L) => return Ok(raw),
            Sort::ExprArray | Sort::LevelArray if raw == 0 => return Ok(0),
            _ => (),
        }
        let scope_id = self
            .scopes
            .get_index_of(scope)
            .unwrap_or_else(|| self.scopes.insert_full(scope.to_vec()).0);
        let key = (sort, raw, scope_id);
        if let Some(&id) = self.inputs.get(&key) {
            return Ok(id);
        }
        let mut child = |s, x: u32| self.id(s, u64::from(x), scope, data);
        let node = match sort {
            Sort::Expr => match data.store.node(raw as E) {
                ExprNode::FVar(_) => {
                    let var = data.locals.get(&(raw as E)).ok_or_else(|| {
                        KernelError::operational("unmapped kernel free variable".into())
                    })?;
                    if !self.active_locals.insert(raw as E) {
                        return Err(KernelError::operational("cyclic free-variable type".into()));
                    }
                    let ty = self.id(Sort::Expr, var.ty.into(), scope, data);
                    self.active_locals.remove(&(raw as E));
                    let ty = ty?;
                    if data.openings.contains(&(raw as E)) {
                        Node::Opening(var.level, ty)
                    } else {
                        Node::FVar(raw as E, var.level, ty)
                    }
                }
                ExprNode::Sort(l) => Node::Sort(child(Sort::Level, l)?),
                ExprNode::Const(n, ll) => {
                    let mut prefix = 0;
                    for &l in data.store.llist(ll) {
                        let entry = self.id(Sort::Level, l.into(), scope, data)?;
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
            },
            Sort::Level => match data.store.levels.node(raw as L) {
                LevelNode::Param(n) => {
                    Node::Param(scope.iter().position(|&p| p == n).ok_or_else(|| {
                        KernelError::operational("unbound universe parameter".into())
                    })?)
                }
                LevelNode::Succ(a) => Node::Succ(child(Sort::Level, a)?),
                LevelNode::Max(a, b) => Node::Max(child(Sort::Level, a)?, child(Sort::Level, b)?),
                LevelNode::IMax(a, b) => Node::IMax(child(Sort::Level, a)?, child(Sort::Level, b)?),
                LevelNode::Zero => unreachable!("closed level"),
            },
            Sort::ExprArray | Sort::LevelArray => {
                let (cells, entry_sort) = if sort == Sort::ExprArray {
                    (data.expressions, Sort::Expr)
                } else {
                    (data.levels, Sort::Level)
                };
                let mut pending = Vec::new();
                let mut p = raw;
                let mut prefix = loop {
                    if p == 0 {
                        break 0;
                    }
                    if let Some(&id) = self.inputs.get(&(sort, p, scope_id)) {
                        break id;
                    }
                    let (prev, entry) = cells[p as usize].expect("nonempty snoc cell");
                    pending.push((p, entry));
                    p = prev;
                };
                for (cell, entry) in pending.into_iter().rev() {
                    let entry = self.id(entry_sort, entry.into(), scope, data)?;
                    prefix = self.intern(Node::Snoc(sort, prefix, entry));
                    self.inputs.insert((sort, cell, scope_id), prefix);
                }
                return Ok(prefix);
            }
        };
        let id = self.intern(node);
        self.inputs.insert(key, id);
        Ok(id)
    }
}
