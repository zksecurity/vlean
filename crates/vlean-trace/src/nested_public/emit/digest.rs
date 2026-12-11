//! Digests of certificate terms, as the reference checker computes them
//! (`crates/vlean-refcheck/src/digest.rs`): `ExprHash` of a closed expression, its universe
//! arrays and levels, and `BlockHash`, an expression with the constants of a block read by
//! position. The seal's rows carry these digests in their digest columns (the specification fold,
//! the recursor seeds and rule chains), which both checkers recompute.

use std::collections::HashMap;

use vlean_cert::{self as c, ArrayNode, ExprNode, LevelNode};
use vlean_hash::{self as h, Digest};

use super::sink::{Id, Sink};

/// Row positions of the certificate's store ids.
#[derive(Default)]
struct Positions {
    exprs: HashMap<Id, usize>,
    levels: HashMap<Id, usize>,
    level_arrays: HashMap<Id, usize>,
    expr_arrays: HashMap<Id, usize>,
    slots: HashMap<Id, usize>,
}

fn positions<T>(store: &c::Store<T>) -> HashMap<Id, usize> {
    store
        .rows
        .iter()
        .enumerate()
        .map(|(i, row)| (row.id(store.providers).expect("a valid store id"), i))
        .collect()
}

impl Positions {
    fn of(cert: &c::Certificate) -> Positions {
        let s = &cert.stores;
        Positions {
            exprs: positions(&s.expressions),
            levels: positions(&s.levels),
            level_arrays: positions(&s.level_arrays),
            expr_arrays: positions(&s.expression_arrays),
            slots: positions(&cert.slots),
        }
    }
}

/// Digest caches over one sink's certificate. Stores only grow, so cached digests stay valid; the
/// row positions are re-read when an id is new.
#[derive(Default)]
pub struct Digests {
    at: Positions,
    exprs: HashMap<Id, Digest>,
    levels: HashMap<Id, Digest>,
    level_arrays: HashMap<Id, Digest>,
    block: HashMap<(Id, Id), Digest>,
}

impl Digests {
    fn refresh(&mut self, sink: &dyn Sink) {
        self.at = Positions::of(sink.certificate());
    }

    /// The node of the expression `id`.
    pub fn node(&mut self, sink: &dyn Sink, id: Id) -> ExprNode {
        if !self.at.exprs.contains_key(&id) {
            self.refresh(sink);
        }
        let s = &sink.certificate().stores.expressions;
        s.rows[self.at.exprs[&id]].node.node.clone()
    }

    fn level_node(&mut self, sink: &dyn Sink, id: Id) -> LevelNode {
        if !self.at.levels.contains_key(&id) {
            self.refresh(sink);
        }
        sink.certificate().stores.levels.rows[self.at.levels[&id]]
            .node
            .node
            .clone()
    }

    /// The entries of the level array `id`, in order.
    fn level_entries(&mut self, sink: &dyn Sink, id: Id) -> Vec<Id> {
        let mut out = vec![];
        let mut id = id;
        loop {
            if !self.at.level_arrays.contains_key(&id) {
                self.refresh(sink);
            }
            let s = &sink.certificate().stores.level_arrays;
            match s.rows[self.at.level_arrays[&id]].node.node {
                ArrayNode::Nil => break,
                ArrayNode::Snoc { prefix, entry } => {
                    out.push(entry);
                    id = prefix;
                }
            }
        }
        out.reverse();
        out
    }

    /// The entries of the expression array `id`, in order.
    pub fn expr_entries(&mut self, sink: &dyn Sink, id: Id) -> Vec<Id> {
        let mut out = vec![];
        let mut id = id;
        loop {
            if !self.at.expr_arrays.contains_key(&id) {
                self.refresh(sink);
            }
            let s = &sink.certificate().stores.expression_arrays;
            match s.rows[self.at.expr_arrays[&id]].node.node {
                ArrayNode::Nil => break,
                ArrayNode::Snoc { prefix, entry } => {
                    out.push(entry);
                    id = prefix;
                }
            }
        }
        out.reverse();
        out
    }

    /// The slot `id` of the certificate.
    pub fn slot(&mut self, sink: &dyn Sink, id: Id) -> c::Slot {
        if !self.at.slots.contains_key(&id) {
            self.refresh(sink);
        }
        sink.certificate().slots.rows[self.at.slots[&id]].node.clone()
    }

    /// The digest of the level `id`.
    pub fn level(&mut self, sink: &dyn Sink, id: Id) -> Digest {
        if let Some(d) = self.levels.get(&id) {
            return *d;
        }
        let d = match self.level_node(sink, id) {
            LevelNode::Zero => h::level_zero(),
            LevelNode::Param { index } => h::level_param(index).expect("a level parameter"),
            LevelNode::Succ { level } => h::level_succ(&self.level(sink, level)),
            LevelNode::Max { left, right } => {
                h::level_max(&self.level(sink, left), &self.level(sink, right))
            }
            LevelNode::Imax { left, right } => {
                h::level_imax(&self.level(sink, left), &self.level(sink, right))
            }
        };
        self.levels.insert(id, d);
        d
    }

    /// The digest of the level array `id`.
    pub fn levels(&mut self, sink: &dyn Sink, id: Id) -> Digest {
        if let Some(d) = self.level_arrays.get(&id) {
            return *d;
        }
        let ds: Vec<Digest> = self
            .level_entries(sink, id)
            .into_iter()
            .map(|l| self.level(sink, l))
            .collect();
        let d = h::level_list(&ds).expect("a level list");
        self.level_arrays.insert(id, d);
        d
    }

    /// `ExprHash(id)`: the digest of the closed expression `id`, constants by their addresses.
    pub fn expr(&mut self, sink: &dyn Sink, id: Id) -> Digest {
        if let Some(d) = self.exprs.get(&id) {
            return *d;
        }
        let d = match self.node(sink, id) {
            ExprNode::Bvar { index } => h::expr_bvar(index).expect("a bound variable"),
            ExprNode::Fvar { .. } => panic!("the digest of a free variable"),
            ExprNode::Sort { level } => h::expr_sort(&self.level(sink, level)),
            ExprNode::Const { slot, levels } => {
                h::expr_const(&h::from_u32s(sink.address(slot)), &self.levels(sink, levels))
            }
            ExprNode::App { function, argument } => {
                h::expr_app(&self.expr(sink, function), &self.expr(sink, argument))
            }
            ExprNode::Lam { domain, body } => {
                h::expr_lam(&self.expr(sink, domain), &self.expr(sink, body))
            }
            ExprNode::Pi { domain, body } => {
                h::expr_pi(&self.expr(sink, domain), &self.expr(sink, body))
            }
            ExprNode::Let { ty, value, body } => h::expr_let(
                &self.expr(sink, ty),
                &self.expr(sink, value),
                &self.expr(sink, body),
            ),
            ExprNode::Proj {
                structure,
                index,
                target,
            } => h::expr_proj(
                &h::from_u32s(sink.address(structure)),
                index,
                &self.expr(sink, target),
            )
            .expect("a projection"),
            ExprNode::Nat { digits } => h::expr_nat_digits(&digits).expect("a natural"),
            ExprNode::Str { value } => h::expr_str(&value).expect("a string"),
        };
        self.exprs.insert(id, d);
        d
    }

    /// `BlockHash(block, id)`: the digest of `id` with the constants of the expression array
    /// `block` (each `const(slot, _)`) read by their positions.
    pub fn block_expr(&mut self, sink: &dyn Sink, block: Id, id: Id) -> Digest {
        if let Some(d) = self.block.get(&(block, id)) {
            return *d;
        }
        let mut own = HashMap::new();
        for (i, e) in self.expr_entries(sink, block).into_iter().enumerate() {
            if let ExprNode::Const { slot, .. } = self.node(sink, e) {
                own.entry(slot).or_insert(i as u64);
            }
        }
        let d = self.relative(sink, block, &own, id);
        self.block.insert((block, id), d);
        d
    }

    fn relative(
        &mut self,
        sink: &dyn Sink,
        block: Id,
        own: &HashMap<Id, u64>,
        id: Id,
    ) -> Digest {
        if let Some(d) = self.block.get(&(block, id)) {
            return *d;
        }
        let sub = |x: &mut Self, e| x.relative(sink, block, own, e);
        let d = match self.node(sink, id) {
            ExprNode::Const { slot, levels } if own.contains_key(&slot) => {
                h::expr_self(own[&slot], &self.levels(sink, levels)).expect("a block constant")
            }
            ExprNode::App { function, argument } => {
                h::expr_app(&sub(self, function), &sub(self, argument))
            }
            ExprNode::Lam { domain, body } => h::expr_lam(&sub(self, domain), &sub(self, body)),
            ExprNode::Pi { domain, body } => h::expr_pi(&sub(self, domain), &sub(self, body)),
            ExprNode::Let { ty, value, body } => {
                h::expr_let(&sub(self, ty), &sub(self, value), &sub(self, body))
            }
            ExprNode::Proj {
                structure,
                index,
                target,
            } => {
                assert!(
                    !own.contains_key(&structure),
                    "a projection names a type of its own block"
                );
                let t = sub(self, target);
                h::expr_proj(&h::from_u32s(sink.address(structure)), index, &t)
                    .expect("a projection")
            }
            _ => self.expr(sink, id),
        };
        self.block.insert((block, id), d);
        d
    }
}
