use crate::expr::InternIndex;
use std::sync::Arc;

pub type L = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum LevelNode {
    Zero,
    Succ(L),
    Max(L, L),
    IMax(L, L),
    Param(u32),
}

impl LevelNode {
    fn kind(&self) -> u8 {
        match self {
            LevelNode::Zero => 0,
            LevelNode::Succ(_) => 1,
            LevelNode::Max(..) => 2,
            LevelNode::IMax(..) => 3,
            LevelNode::Param(_) => 4,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MaxCase {
    Explicit,
    Same,
    ZeroLeft,
    ZeroRight,
    AbsorbRight,
    AbsorbLeft,
    Offset,
    Plain,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IMaxCase {
    NotZero,
    ZeroRight,
    ZeroLeft,
    OneLeft,
    Same,
    Plain,
}

#[derive(Default)]
pub struct Levels {
    nodes: Vec<LevelNode>,
    depth: Vec<u32>,
    has_param: Vec<bool>,
    map: InternIndex<LevelNode, L>,
    retention_token: Arc<()>,
    rollback_revision: u64,
}

pub const ZERO: L = 0;

impl Levels {
    pub(crate) fn freeze_index(&mut self) {
        self.map.freeze();
    }
    pub fn new() -> Self {
        let mut s = Self::default();
        let z = s.mk(LevelNode::Zero);
        assert_eq!(z, ZERO);
        s
    }

    pub(crate) fn retention_token(&self) -> &Arc<()> {
        &self.retention_token
    }
    pub(crate) fn rollback_revision(&self) -> u64 {
        self.rollback_revision
    }

    pub fn checkpoint(&self) -> usize {
        self.nodes.len()
    }
    pub fn rollback(&mut self, n: usize) {
        if n < self.nodes.len() {
            self.rollback_revision = self
                .rollback_revision
                .checked_add(1)
                .expect("level rollback revision overflow");
        }
        for i in n..self.nodes.len() {
            self.map.remove(&self.nodes[i]);
        }
        self.nodes.truncate(n);
        self.depth.truncate(n);
        self.has_param.truncate(n);
    }

    pub fn node(&self, l: L) -> LevelNode {
        self.nodes[l as usize]
    }
    pub fn depth(&self, l: L) -> u32 {
        self.depth[l as usize]
    }
    pub fn has_param(&self, l: L) -> bool {
        self.has_param[l as usize]
    }

    pub fn mk(&mut self, n: LevelNode) -> L {
        if let Some(&l) = self.map.get(&n) {
            return l;
        }
        let (d, p) = match n {
            LevelNode::Zero => (0, false),
            LevelNode::Param(_) => (0, true),
            LevelNode::Succ(a) => (self.depth(a) + 1, self.has_param(a)),
            LevelNode::Max(a, b) | LevelNode::IMax(a, b) => (
                self.depth(a).max(self.depth(b)) + 1,
                self.has_param(a) || self.has_param(b),
            ),
        };
        let l = self.nodes.len() as L;
        self.nodes.push(n);
        self.depth.push(d);
        self.has_param.push(p);
        self.map.insert(n, l);
        l
    }

    pub fn succ(&mut self, l: L) -> L {
        self.mk(LevelNode::Succ(l))
    }
    pub fn param(&mut self, n: u32) -> L {
        self.mk(LevelNode::Param(n))
    }
    pub fn one(&mut self) -> L {
        self.succ(ZERO)
    }

    pub fn is_explicit(&self, l: L) -> bool {
        match self.node(l) {
            LevelNode::Zero => true,
            LevelNode::Succ(a) => self.is_explicit(a),
            _ => false,
        }
    }

    pub fn to_offset(&self, mut l: L) -> (L, u32) {
        let mut k = 0;
        while let LevelNode::Succ(a) = self.node(l) {
            l = a;
            k += 1;
        }
        (l, k)
    }

    pub fn max_case(&self, l1: L, l2: L) -> MaxCase {
        if self.is_explicit(l1) && self.is_explicit(l2) {
            return MaxCase::Explicit;
        }
        if l1 == l2 {
            return MaxCase::Same;
        }
        if l1 == ZERO {
            return MaxCase::ZeroLeft;
        }
        if l2 == ZERO {
            return MaxCase::ZeroRight;
        }
        if let LevelNode::Max(a, b) = self.node(l2) {
            if a == l1 || b == l1 {
                return MaxCase::AbsorbRight;
            }
        }
        if let LevelNode::Max(a, b) = self.node(l1) {
            if a == l2 || b == l2 {
                return MaxCase::AbsorbLeft;
            }
        }
        if self.to_offset(l1).0 == self.to_offset(l2).0 {
            return MaxCase::Offset;
        }
        MaxCase::Plain
    }

    pub fn max(&mut self, l1: L, l2: L) -> L {
        match self.max_case(l1, l2) {
            MaxCase::Explicit => {
                if self.depth(l1) >= self.depth(l2) {
                    l1
                } else {
                    l2
                }
            }
            MaxCase::Same | MaxCase::ZeroRight | MaxCase::AbsorbLeft => l1,
            MaxCase::ZeroLeft | MaxCase::AbsorbRight => l2,
            MaxCase::Offset => {
                if self.to_offset(l1).1 > self.to_offset(l2).1 {
                    l1
                } else {
                    l2
                }
            }
            MaxCase::Plain => self.mk(LevelNode::Max(l1, l2)),
        }
    }

    pub fn is_not_zero(&self, l: L) -> bool {
        match self.node(l) {
            LevelNode::Zero | LevelNode::Param(_) => false,
            LevelNode::Succ(_) => true,
            LevelNode::Max(a, b) => self.is_not_zero(a) || self.is_not_zero(b),
            LevelNode::IMax(_, b) => self.is_not_zero(b),
        }
    }

    pub fn imax_case(&mut self, l1: L, l2: L) -> IMaxCase {
        if self.is_not_zero(l2) {
            return IMaxCase::NotZero;
        }
        if l2 == ZERO {
            return IMaxCase::ZeroRight;
        }
        let one = self.one();
        if l1 == ZERO {
            return IMaxCase::ZeroLeft;
        }
        if l1 == one {
            return IMaxCase::OneLeft;
        }
        if l1 == l2 {
            return IMaxCase::Same;
        }
        IMaxCase::Plain
    }

    pub fn imax(&mut self, l1: L, l2: L) -> L {
        match self.imax_case(l1, l2) {
            IMaxCase::NotZero => self.max(l1, l2),
            IMaxCase::ZeroRight | IMaxCase::ZeroLeft | IMaxCase::OneLeft => l2,
            IMaxCase::Same => l1,
            IMaxCase::Plain => self.mk(LevelNode::IMax(l1, l2)),
        }
    }

    pub fn instantiate(&mut self, l: L, ps: &[u32], ls: &[L]) -> L {
        if !self.has_param(l) {
            return l;
        }
        match self.node(l) {
            LevelNode::Param(n) => match ps.iter().position(|&p| p == n) {
                Some(i) if i < ls.len() => ls[i],
                _ => l,
            },
            LevelNode::Succ(a) => {
                let a2 = self.instantiate(a, ps, ls);
                self.succ(a2)
            }
            LevelNode::Max(a, b) | LevelNode::IMax(a, b) => {
                let a2 = self.instantiate(a, ps, ls);
                let b2 = self.instantiate(b, ps, ls);
                if matches!(self.node(l), LevelNode::Max(..)) {
                    self.max(a2, b2)
                } else {
                    self.imax(a2, b2)
                }
            }
            LevelNode::Zero => l,
        }
    }

    pub fn undef_param(&self, l: L, ps: &[u32]) -> Option<u32> {
        if !self.has_param(l) {
            return None;
        }
        match self.node(l) {
            LevelNode::Param(n) => (!ps.contains(&n)).then_some(n),
            LevelNode::Succ(a) => self.undef_param(a, ps),
            LevelNode::Max(a, b) | LevelNode::IMax(a, b) => {
                self.undef_param(a, ps).or_else(|| self.undef_param(b, ps))
            }
            LevelNode::Zero => None,
        }
    }

    fn mk_succ_n(&mut self, mut l: L, k: u32) -> L {
        for _ in 0..k {
            l = self.succ(l);
        }
        l
    }

    pub fn is_norm_lt(&self, a: L, b: L, order: &[u32]) -> bool {
        if a == b {
            return false;
        }
        let (l1, k1) = self.to_offset(a);
        let (l2, k2) = self.to_offset(b);
        if l1 != l2 {
            let (n1, n2) = (self.node(l1), self.node(l2));
            if n1.kind() != n2.kind() {
                return n1.kind() < n2.kind();
            }
            match (n1, n2) {
                (LevelNode::Param(x), LevelNode::Param(y)) => {
                    Self::param_rank(x, order) < Self::param_rank(y, order)
                }
                (LevelNode::Max(a1, b1), LevelNode::Max(a2, b2))
                | (LevelNode::IMax(a1, b1), LevelNode::IMax(a2, b2)) => {
                    if a1 != a2 {
                        self.is_norm_lt(a1, a2, order)
                    } else {
                        self.is_norm_lt(b1, b2, order)
                    }
                }
                _ => unreachable!(),
            }
        } else {
            k1 < k2
        }
    }

    fn param_rank(n: u32, order: &[u32]) -> (usize, u32) {
        match order.iter().position(|&p| p == n) {
            Some(i) => (i, 0),
            None => (order.len(), n),
        }
    }

    pub(crate) fn push_max_args(&self, l: L, r: &mut Vec<L>) {
        if let LevelNode::Max(a, b) = self.node(l) {
            self.push_max_args(a, r);
            self.push_max_args(b, r);
        } else {
            r.push(l);
        }
    }

    fn max_list(&mut self, args: &[L]) -> L {
        let n = args.len();
        if n == 1 {
            return args[0];
        }
        let mut r = self.max(args[n - 2], args[n - 1]);
        let mut i = n - 2;
        while i > 0 {
            i -= 1;
            r = self.max(args[i], r);
        }
        r
    }

    pub fn normalize(&mut self, l: L, order: &[u32]) -> L {
        let (r, k) = self.to_offset(l);
        match self.node(r) {
            LevelNode::Succ(_) => unreachable!(),
            LevelNode::Zero | LevelNode::Param(_) => l,
            LevelNode::IMax(a, b) => {
                let l1 = self.normalize(a, order);
                let l2 = self.normalize(b, order);
                let im = self.imax(l1, l2);
                self.mk_succ_n(im, k)
            }
            LevelNode::Max(..) => {
                let mut todo = vec![];
                let mut args = vec![];
                self.push_max_args(r, &mut todo);
                for a in todo {
                    let na = self.normalize(a, order);
                    self.push_max_args(na, &mut args);
                }
                args.sort_by(|&a, &b| {
                    if self.is_norm_lt(a, b, order) {
                        std::cmp::Ordering::Less
                    } else if self.is_norm_lt(b, a, order) {
                        std::cmp::Ordering::Greater
                    } else {
                        std::cmp::Ordering::Equal
                    }
                });
                let mut rargs: Vec<L> = vec![];
                let mut i = 0;
                if self.is_explicit(args[i]) {
                    while i + 1 < args.len() && self.is_explicit(args[i + 1]) {
                        i += 1;
                    }
                    let kk = self.to_offset(args[i]).1;
                    let mut j = i + 1;
                    while j < args.len() {
                        if self.to_offset(args[j]).1 >= kk {
                            break;
                        }
                        j += 1;
                    }
                    if j < args.len() {
                        i += 1;
                    }
                }
                rargs.push(args[i]);
                let mut p_prev = self.to_offset(args[i]);
                i += 1;
                while i < args.len() {
                    let p_curr = self.to_offset(args[i]);
                    if p_prev.0 == p_curr.0 {
                        if p_prev.1 < p_curr.1 {
                            p_prev = p_curr;
                            rargs.pop();
                            rargs.push(args[i]);
                        }
                    } else {
                        p_prev = p_curr;
                        rargs.push(args[i]);
                    }
                    i += 1;
                }
                for a in rargs.iter_mut() {
                    *a = self.mk_succ_n(*a, k);
                }
                self.max_list(&rargs)
            }
        }
    }

    pub fn is_equivalent(&mut self, a: L, b: L, order: &[u32]) -> bool {
        a == b || self.normalize(a, order) == self.normalize(b, order)
    }

    fn is_geq_core(&mut self, l1: L, l2: L, order: &[u32]) -> bool {
        if l1 == l2 || l2 == ZERO {
            return true;
        }
        if let LevelNode::Max(a, b) = self.node(l2) {
            return self.is_geq(l1, a, order) && self.is_geq(l1, b, order);
        }
        if let LevelNode::Max(a, b) = self.node(l1) {
            if self.is_geq(a, l2, order) || self.is_geq(b, l2, order) {
                return true;
            }
        }
        if let LevelNode::IMax(a, b) = self.node(l2) {
            return self.is_geq(l1, a, order) && self.is_geq(l1, b, order);
        }
        if let LevelNode::IMax(_, b) = self.node(l1) {
            return self.is_geq(b, l2, order);
        }
        let p1 = self.to_offset(l1);
        let p2 = self.to_offset(l2);
        if p1.0 == p2.0 || p2.0 == ZERO {
            return p1.1 >= p2.1;
        }
        if p1.1 == p2.1 && p1.1 > 0 {
            return self.is_geq(p1.0, p2.0, order);
        }
        false
    }

    pub fn is_geq(&mut self, l1: L, l2: L, order: &[u32]) -> bool {
        let a = self.normalize(l1, order);
        let b = self.normalize(l2, order);
        self.is_geq_core(a, b, order)
    }
}
