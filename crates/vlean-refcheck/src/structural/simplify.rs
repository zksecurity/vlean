//! The kernel's universe instantiation and level constructors (`docs/rules.md` section 3.10).
//!
//! `LInstLS` mirrors the kernel's `instantiate` on levels with freshly allocated arguments: a
//! `max` or `imax` node that mentions a parameter is rebuilt with `mk_max` or `mk_imax`, one
//! without parameters is kept. `LMaxS` and `LIMaxS` are exactly `mk_max` and `mk_imax`: each rule
//! is one branch, and the branches whose result could differ from an earlier branch carry the
//! evidence (`LLt` facts, kinds and the `positive` flag) that no earlier branch applies.

use vlean_cert::{ArrayNode, Id, LevelNode, RuleInstance};

use super::{Fact, LevelShape, Structural};
use crate::{natural, number, require, Error, Result, Stores};

pub(super) fn is_simplifying(rule: &str) -> bool {
    ["linstls-", "linstas-", "loffset-", "lmax-", "limax-"]
        .iter()
        .any(|prefix| rule.starts_with(prefix))
}

impl Structural {
    /// `p` and `q` differ structurally: `LLt(p, q)` if `d` is 0, `LLt(q, p)` if `d` is 1.
    pub(super) fn distinct(&self, p: Id, q: Id, d: u64) -> Result<()> {
        match d {
            0 => self.premise(Fact::LLt(p, q)),
            1 => self.premise(Fact::LLt(q, p)),
            _ => Err(Error("direction is not a bit".into())),
        }
    }

    pub(super) fn validate_simplifying(
        &self,
        row: &RuleInstance,
        stores: &Stores<'_>,
    ) -> Result<()> {
        use Fact::*;
        let rule = row.rule.as_str();
        let n = |name| number(&row.fields, name);
        let level = |name| stores.levels.get(n(name)).map(|l| &l.node);
        let is_zero = |name| level(name).map(|node| *node == LevelNode::Zero);
        let premise = |fact| self.premise(fact);
        match rule {
            "linstls-skip" => require(
                stores.levels.get(n("l"))?.lpb == 0,
                "level skip has parameters",
            )?,
            "linstls-param" => {
                require(
                    *level("l")? == LevelNode::Param { index: n("i") },
                    "level parameter mismatch",
                )?;
                premise(LGet(n("us"), n("i"), n("u")))?;
            }
            "linstls-succ" => {
                require(
                    *level("l")? == LevelNode::Succ { level: n("a") }
                        && *level("l_prime")?
                            == LevelNode::Succ {
                                level: n("a_prime"),
                            },
                    "level instantiation successor mismatch",
                )?;
                premise(LInstLS(n("a"), n("us"), n("a_prime")))?;
            }
            "linstls-max" | "linstls-imax" => {
                let max = rule == "linstls-max";
                let shape = if max {
                    LevelShape::Max
                } else {
                    LevelShape::Imax
                };
                require(
                    *level("l")? == shape.node(n("a"), n("b")),
                    "level instantiation input shape mismatch",
                )?;
                require(
                    stores.levels.get(n("l"))?.lpb > 0,
                    "instantiation keeps a node without parameters",
                )?;
                let (a, b) = (n("a_prime"), n("b_prime"));
                premise(LInstLS(n("a"), n("us"), a))?;
                premise(LInstLS(n("b"), n("us"), b))?;
                premise(if max {
                    LMaxS(a, b, n("l_prime"))
                } else {
                    LIMaxS(a, b, n("l_prime"))
                })?;
            }
            "linstas-nil" => require(
                stores.level_arrays.get(n("vs"))?.node == ArrayNode::Nil
                    && stores.level_arrays.get(n("vs_prime"))?.node == ArrayNode::Nil,
                "expected empty level arrays",
            )?,
            "linstas-snoc" => {
                require(
                    stores.level_arrays.get(n("vs"))?.node
                        == ArrayNode::Snoc {
                            prefix: n("p"),
                            entry: n("u"),
                        }
                        && stores.level_arrays.get(n("vs_prime"))?.node
                            == ArrayNode::Snoc {
                                prefix: n("p_prime"),
                                entry: n("u_prime"),
                            },
                    "universe instantiation snoc mismatch",
                )?;
                premise(LInstAS(n("p"), n("us"), n("p_prime")))?;
                premise(LInstLS(n("u"), n("us"), n("u_prime")))?;
            }
            "loffset-base" => require(
                !matches!(level("l")?, LevelNode::Succ { .. }),
                "level offset base is a successor",
            )?,
            "loffset-succ" => {
                require(
                    *level("l")? == LevelNode::Succ { level: n("a") },
                    "level offset step requires a successor",
                )?;
                natural(n("k") + 1)?;
                premise(LOffset(n("a"), n("base"), n("k")))?;
            }
            "lmax-explicit" | "lmax-offset" => {
                let (ka, kb) = (n("ka"), n("kb"));
                if rule == "lmax-explicit" {
                    premise(LOffset(n("a"), n("base_a"), ka))?;
                    premise(LOffset(n("b"), n("base_b"), kb))?;
                    require(
                        is_zero("base_a")? && is_zero("base_b")?,
                        "explicit maximum requires two numerals",
                    )?;
                } else {
                    premise(LOffset(n("a"), n("base"), ka))?;
                    premise(LOffset(n("b"), n("base"), kb))?;
                }
                require(
                    n("out") == if ka >= kb { n("a") } else { n("b") },
                    "maximum of offsets must be the larger offset",
                )?;
            }
            "lmax-same" | "limax-same" => (),
            "lmax-zero-l" | "limax-zero-l" => require(is_zero("a")?, "left argument is not zero")?,
            "lmax-zero-r" | "limax-zero-r" => require(is_zero("b")?, "right argument is not zero")?,
            "lmax-absorb-r" | "lmax-absorb-l" => {
                let (outer, inner) = if rule == "lmax-absorb-r" {
                    ("b", "a")
                } else {
                    ("a", "b")
                };
                let (x, y) = (n("x"), n("y"));
                require(
                    *level(outer)? == LevelShape::Max.node(x, y)
                        && (n(inner) == x || n(inner) == y),
                    "absorbed argument is not a child of the other maximum",
                )?;
            }
            "lmax-plain" => {
                let (a, b) = (n("a"), n("b"));
                require(
                    *level("out")? == LevelShape::Max.node(a, b),
                    "maximum result is not the maximum node",
                )?;
                require(
                    !is_zero("a")? && !is_zero("b")?,
                    "maximum with zero simplifies",
                )?;
                premise(LOffset(a, n("base_a"), n("ka")))?;
                premise(LOffset(b, n("base_b"), n("kb")))?;
                require(
                    ["d_al", "d_ar", "d_bl", "d_br"]
                        .iter()
                        .all(|bit| n(bit) <= 1),
                    "direction is not a bit",
                )?;
                self.distinct(n("base_a"), n("base_b"), n("d_base"))?;
                for (outer, inner, bits) in [(b, a, ["d_bl", "d_br"]), (a, b, ["d_al", "d_ar"])] {
                    if let LevelNode::Max { left, right } = stores.levels.get(outer)?.node {
                        self.distinct(inner, left, n(bits[0]))?;
                        self.distinct(inner, right, n(bits[1]))?;
                    }
                }
            }
            "limax-pos" => {
                require(
                    stores.level_flags(n("b"))?.1,
                    "imax right argument is not syntactically nonzero",
                )?;
                premise(LMaxS(n("a"), n("b"), n("out")))?;
            }
            "limax-one-l" => require(
                *level("a")? == LevelNode::Succ { level: n("z") }
                    && is_zero("z")?
                    && !stores.level_flags(n("b"))?.1,
                "left argument is not one, or the right one is positive",
            )?,
            "limax-plain" => {
                let (a, b) = (n("a"), n("b"));
                require(
                    *level("out")? == LevelShape::Imax.node(a, b),
                    "imax result is not the imax node",
                )?;
                let one = match *level("a")? {
                    LevelNode::Succ { level } => stores.levels.get(level)?.node == LevelNode::Zero,
                    _ => false,
                };
                require(
                    !stores.level_flags(b)?.1 && !is_zero("b")? && !is_zero("a")? && !one,
                    "imax simplifies",
                )?;
                self.distinct(a, b, n("d"))?;
            }
            _ => return Err(Error("unsupported unranked rule".into())),
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    //! The executable form of the exactness principle of `docs/rules.md` section 3.10: over a
    //! small universe of stored levels (with two identifiers for zero and for one parameter),
    //! every row of every combination and offset rule that the reference checker accepts, given
    //! premises that are true, concludes the level the kernel's constructor builds.
    use super::*;
    use rustc_hash::FxHashMap;
    use vlean_cert::{
        AxiomSet, Certificate, Field, Id, Level, LevelArray, Row, Slot, SlotKind, SlotRole, Store,
    };
    use vlean_hash as hash;

    fn store<T>(nodes: impl IntoIterator<Item = T>) -> Store<T> {
        Store {
            providers: 1,
            rows: nodes
                .into_iter()
                .enumerate()
                .map(|(seq, node)| Row {
                    seq: seq as u64,
                    tag: 0,
                    node,
                })
                .collect(),
        }
    }

    struct Universe {
        nodes: Vec<LevelNode>,
    }

    impl Universe {
        fn add(&mut self, node: LevelNode) -> Id {
            self.nodes.push(node);
            self.nodes.len() as Id - 1
        }

        fn certificate(&self) -> Certificate {
            let lpb = |nodes: &[LevelNode]| {
                let mut out: Vec<u64> = Vec::new();
                for node in nodes {
                    out.push(match *node {
                        LevelNode::Zero => 0,
                        LevelNode::Param { index } => index + 1,
                        LevelNode::Succ { level } => out[level as usize],
                        LevelNode::Max { left, right } | LevelNode::Imax { left, right } => {
                            out[left as usize].max(out[right as usize])
                        }
                    });
                }
                out
            };
            let bounds = lpb(&self.nodes);
            let slot = Slot {
                kind: SlotKind::Axiom,
                u: 0,
                ty: 0,
                value: None,
                name: [0; 8],
                name_components: vec![],
                ax: 0,
                role: SlotRole::Imported,
            };
            Certificate {
                boundary: None,
                slots: store([slot]),
                stores: vlean_cert::Stores {
                    expressions: store([vlean_cert::Expression {
                        node: vlean_cert::ExprNode::Sort { level: 0 },
                        lbr: 0,
                        fvb: 0,
                        lpb: 0,
                        ax: 0,
                    }]),
                    levels: store(self.nodes.iter().zip(bounds).map(|(node, lpb)| Level {
                        node: node.clone(),
                        lpb,
                    })),
                    expression_arrays: store([]),
                    level_arrays: store([LevelArray {
                        node: ArrayNode::Nil,
                        len: 0,
                        lpb: 0,
                    }]),
                    axiom_sets: vec![AxiomSet {
                        id: 0,
                        digest: hash::to_u32s(&hash::axiom_set(&[]).unwrap()),
                        addresses: Some(vec![]),
                    }],
                },
                imports: vec![],
                exports: vec![],
                rules: vec![],
            }
        }
    }

    fn row(rule: &str, fields: &[(&str, u64)]) -> RuleInstance {
        RuleInstance {
            rule: rule.into(),
            fields: fields
                .iter()
                .map(|&(key, value)| (key.into(), Field::Integer(value)))
                .collect(),
            rank: None,
        }
    }

    /// The universe: zero twice, `u` twice, `v`, successors, and every `max` and `imax` of a
    /// small pool. The first `small` levels are the arguments of rules that also range over
    /// a result.
    fn universe() -> (Universe, Vec<Id>, Vec<Id>) {
        use LevelNode::*;
        let mut u = Universe { nodes: vec![] };
        let z0 = u.add(Zero);
        let z1 = u.add(Zero);
        let p0 = u.add(Param { index: 0 });
        let p0b = u.add(Param { index: 0 });
        let p1 = u.add(Param { index: 1 });
        let one = u.add(Succ { level: z0 });
        let one_b = u.add(Succ { level: z1 });
        let su = u.add(Succ { level: p0 });
        let sv = u.add(Succ { level: p1 });
        let two = u.add(Succ { level: one });
        let ssu = u.add(Succ { level: su });
        let pool = [z0, z1, p0, p0b, p1, one, one_b, su];
        let _ = (sv, two);
        let arguments = [(p0, p1), (p1, p0), (su, p0), (one, p0), (p0, z0)];
        let mut small: Vec<Id> = (0..u.nodes.len() as Id).collect();
        let mut max_uv = None;
        for &a in &pool {
            for &b in &pool {
                let max = u.add(Max { left: a, right: b });
                let imax = u.add(Imax { left: a, right: b });
                if arguments.contains(&(a, b)) {
                    small.extend([max, imax]);
                }
                if (a, b) == (p0, p1) {
                    max_uv = Some(max);
                }
            }
        }
        // A nested maximum, for absorption on both sides.
        let nested = u.add(Max {
            left: max_uv.unwrap(),
            right: p0,
        });
        small.push(nested);
        let all = (0..u.nodes.len() as Id).collect();
        let _ = ssu;
        (u, small, all)
    }

    /// The kernel's result of `mk_max` or `mk_imax` (`kernel/level.cpp`): one argument, or a
    /// new node of the arguments.
    #[derive(Clone, Copy, Debug, PartialEq)]
    enum Built {
        Left,
        Right,
        Max,
        Imax,
    }

    impl Universe {
        fn same(&self, a: Id, b: Id) -> bool {
            use LevelNode::*;
            match (&self.nodes[a as usize], &self.nodes[b as usize]) {
                (Zero, Zero) => true,
                (Param { index: i }, Param { index: j }) => i == j,
                (Succ { level: x }, Succ { level: y }) => self.same(*x, *y),
                (Max { left: a, right: b }, Max { left: c, right: d })
                | (Imax { left: a, right: b }, Imax { left: c, right: d }) => {
                    self.same(*a, *c) && self.same(*b, *d)
                }
                _ => false,
            }
        }

        fn offset(&self, mut l: Id) -> (Id, u64) {
            let mut k = 0;
            while let LevelNode::Succ { level } = self.nodes[l as usize] {
                l = level;
                k += 1;
            }
            (l, k)
        }

        fn is_zero(&self, l: Id) -> bool {
            self.nodes[l as usize] == LevelNode::Zero
        }

        fn rank(&self, l: Id) -> u8 {
            match self.nodes[l as usize] {
                LevelNode::Zero => 0,
                LevelNode::Succ { .. } => 1,
                LevelNode::Max { .. } => 2,
                LevelNode::Imax { .. } => 3,
                LevelNode::Param { .. } => 4,
            }
        }

        /// `is_norm_lt`, parameters by index.
        fn norm_lt(&self, a: Id, b: Id) -> bool {
            let ((x, ka), (y, kb)) = (self.offset(a), self.offset(b));
            if self.same(x, y) {
                return ka < kb;
            }
            if self.rank(x) != self.rank(y) {
                return self.rank(x) < self.rank(y);
            }
            match (&self.nodes[x as usize], &self.nodes[y as usize]) {
                (LevelNode::Param { index: i }, LevelNode::Param { index: j }) => i < j,
                (
                    LevelNode::Max { left: p, right: q },
                    LevelNode::Max {
                        left: p2,
                        right: q2,
                    },
                )
                | (
                    LevelNode::Imax { left: p, right: q },
                    LevelNode::Imax {
                        left: p2,
                        right: q2,
                    },
                ) => {
                    if !self.same(*p, *p2) {
                        self.norm_lt(*p, *p2)
                    } else {
                        self.norm_lt(*q, *q2)
                    }
                }
                _ => unreachable!(),
            }
        }

        fn positive(&self, l: Id) -> bool {
            match self.nodes[l as usize] {
                LevelNode::Zero | LevelNode::Param { .. } => false,
                LevelNode::Succ { .. } => true,
                LevelNode::Max { left, right } => self.positive(left) || self.positive(right),
                LevelNode::Imax { right, .. } => self.positive(right),
            }
        }

        fn child(&self, outer: Id, inner: Id) -> bool {
            matches!(self.nodes[outer as usize], LevelNode::Max { left, right }
                if self.same(left, inner) || self.same(right, inner))
        }

        fn mk_max(&self, a: Id, b: Id) -> Built {
            let ((x, ka), (y, kb)) = (self.offset(a), self.offset(b));
            if self.is_zero(x) && self.is_zero(y) {
                if ka >= kb {
                    Built::Left
                } else {
                    Built::Right
                }
            } else if self.same(a, b) {
                Built::Left
            } else if self.is_zero(a) {
                Built::Right
            } else if self.is_zero(b) {
                Built::Left
            } else if self.child(b, a) {
                Built::Right
            } else if self.child(a, b) {
                Built::Left
            } else if self.same(x, y) {
                if ka > kb {
                    Built::Left
                } else {
                    Built::Right
                }
            } else {
                Built::Max
            }
        }

        fn mk_imax(&self, a: Id, b: Id) -> Built {
            let one =
                matches!(self.nodes[a as usize], LevelNode::Succ { level } if self.is_zero(level));
            if self.positive(b) {
                self.mk_max(a, b)
            } else if self.is_zero(b) || self.is_zero(a) || one {
                Built::Right
            } else if self.same(a, b) {
                Built::Left
            } else {
                Built::Imax
            }
        }

        fn built(&self, a: Id, b: Id, out: Id, built: Built) -> bool {
            match (built, &self.nodes[out as usize]) {
                (Built::Left, _) => self.same(out, a),
                (Built::Right, _) => self.same(out, b),
                (Built::Max, LevelNode::Max { left, right })
                | (Built::Imax, LevelNode::Imax { left, right }) => {
                    self.same(*left, a) && self.same(*right, b)
                }
                _ => false,
            }
        }
    }

    /// Exactness of `docs/rules.md` section 3.10: over a small universe of stored levels (with
    /// two identifiers for zero and for one parameter), every row of every combination and
    /// offset rule that the reference checker accepts, given premises that are true, concludes
    /// the level the kernel's `mk_max` or `mk_imax` builds (up to identifiers).
    #[test]
    fn accepted_combination_rows_are_the_kernels_constructors() {
        let (universe, small, all) = universe();
        let cert = universe.certificate();
        let stores = Stores::new(&cert, 1 << 28).unwrap();
        // Premises: every true offset, order and maximum fact.
        let mut structural = Structural::default();
        let mut offsets: FxHashMap<Id, Vec<(Id, u64)>> = FxHashMap::default();
        for &l in &all {
            let (base, k) = universe.offset(l);
            structural.insert(Fact::LOffset(l, base, k));
            offsets.entry(l).or_default().push((base, k));
            for &other in &all {
                if universe.norm_lt(l, other) {
                    structural.insert(Fact::LLt(l, other));
                }
            }
        }
        for &a in &small {
            for &b in &small {
                for &out in &all {
                    if universe.built(a, b, out, universe.mk_max(a, b)) {
                        structural.insert(Fact::LMaxS(a, b, out));
                    }
                }
            }
        }
        let mut accepted: FxHashMap<&str, usize> = FxHashMap::default();
        let mut check = |row: RuleInstance| {
            if structural.validate_simplifying(&row, &stores).is_err() {
                return;
            }
            *accepted
                .entry(Box::leak(row.rule.clone().into_boxed_str()))
                .or_default() += 1;
            let holds = match super::super::conclusion(&row).unwrap() {
                Fact::LMaxS(a, b, out) => universe.built(a, b, out, universe.mk_max(a, b)),
                Fact::LIMaxS(a, b, out) => universe.built(a, b, out, universe.mk_imax(a, b)),
                Fact::LOffset(l, base, k) => universe.offset(l) == (base, k),
                fact => unreachable!("{fact:?}"),
            };
            assert!(
                holds,
                "accepted {} {:?} is not the kernel's result",
                row.rule, row.fields
            );
        };
        for &l in &all {
            check(row("loffset-base", &[("l", l)]));
            for &a in &all {
                for &(base, k) in offsets.get(&a).into_iter().flatten() {
                    check(row(
                        "loffset-succ",
                        &[("l", l), ("a", a), ("base", base), ("k", k)],
                    ));
                }
            }
        }
        for &a in &all {
            check(row("lmax-same", &[("a", a)]));
            check(row("limax-same", &[("a", a)]));
            for &b in &all {
                for rule in ["lmax-zero-l", "lmax-zero-r", "limax-zero-r", "limax-zero-l"] {
                    check(row(rule, &[("a", a), ("b", b)]));
                }
                let children = |id: Id| match universe.nodes[id as usize] {
                    LevelNode::Max { left, right } | LevelNode::Imax { left, right } => {
                        vec![left, right]
                    }
                    LevelNode::Succ { level } => vec![level],
                    _ => vec![],
                };
                for z in children(a).into_iter().chain([0, 1]) {
                    check(row("limax-one-l", &[("a", a), ("b", b), ("z", z)]));
                }
                for (rule, outer, inner) in [("lmax-absorb-r", b, a), ("lmax-absorb-l", a, b)] {
                    let candidates: Vec<Id> = children(outer).into_iter().chain([inner]).collect();
                    for &x in &candidates {
                        for &y in &candidates {
                            check(row(rule, &[("a", a), ("b", b), ("x", x), ("y", y)]));
                        }
                    }
                }
            }
        }
        let bits = |n: usize| (0..1u64 << n).map(move |m| (0..n).map(move |i| (m >> i) & 1));
        for &a in &small {
            for &b in &small {
                for &out in &all {
                    let ab = [("a", a), ("b", b), ("out", out)];
                    check(row("limax-pos", &ab));
                    for d in 0..2 {
                        let mut fields = ab.to_vec();
                        fields.push(("d", d));
                        check(row("limax-plain", &fields));
                    }
                    for &(base_a, ka) in offsets.get(&a).into_iter().flatten() {
                        for &(base_b, kb) in offsets.get(&b).into_iter().flatten() {
                            let mut fields = ab.to_vec();
                            fields.extend([("ka", ka), ("kb", kb)]);
                            if universe.nodes[out as usize]
                                == (LevelNode::Max { left: a, right: b })
                            {
                                for choice in bits(5) {
                                    let mut plain = fields.clone();
                                    plain.extend([("base_a", base_a), ("base_b", base_b)]);
                                    for (name, bit) in ["d_base", "d_al", "d_ar", "d_bl", "d_br"]
                                        .into_iter()
                                        .zip(choice)
                                    {
                                        plain.push((name, bit));
                                    }
                                    check(row("lmax-plain", &plain));
                                }
                            }
                            // The offset rules conclude one of their arguments (or nothing).
                            if ![a, b, 0].contains(&out) {
                                continue;
                            }
                            let mut explicit = fields.clone();
                            explicit.extend([("base_a", base_a), ("base_b", base_b)]);
                            check(row("lmax-explicit", &explicit));
                            if base_a == base_b {
                                fields.push(("base", base_a));
                                check(row("lmax-offset", &fields));
                            }
                        }
                    }
                }
            }
        }
        // Every rule accepts some row, so no check above is vacuous.
        for rule in [
            "loffset-base",
            "loffset-succ",
            "lmax-explicit",
            "lmax-same",
            "lmax-zero-l",
            "lmax-zero-r",
            "lmax-absorb-r",
            "lmax-absorb-l",
            "lmax-offset",
            "lmax-plain",
            "limax-pos",
            "limax-zero-r",
            "limax-zero-l",
            "limax-one-l",
            "limax-same",
            "limax-plain",
        ] {
            assert!(
                accepted.get(rule).copied().unwrap_or(0) > 0,
                "{rule} never accepted"
            );
        }
    }

    /// `max 1 1 = 1`, `imax 1 u = u`, and `max (max u v) u = max u v` are derivable;
    /// `max u v = u` and `succ u = u` are not.
    #[test]
    fn normaliser_cases_as_relation_facts() {
        use LevelNode::*;
        let mut u = Universe { nodes: vec![] };
        let zero = u.add(Zero);
        let one = u.add(Succ { level: zero });
        let p = u.add(Param { index: 0 });
        let q = u.add(Param { index: 1 });
        let max_uv = u.add(Max { left: p, right: q });
        let repeated = u.add(Max {
            left: max_uv,
            right: p,
        });
        let succ_u = u.add(Succ { level: p });
        let cert = u.certificate();
        let stores = Stores::new(&cert, 1 << 28).unwrap();
        let mut structural = Structural::default();
        structural.insert(Fact::LOffset(one, zero, 1));
        let ok = |row: RuleInstance| structural.validate_simplifying(&row, &stores);
        let max_ones = row(
            "lmax-explicit",
            &[
                ("a", one),
                ("b", one),
                ("out", one),
                ("base_a", zero),
                ("base_b", zero),
                ("ka", 1),
                ("kb", 1),
            ],
        );
        ok(max_ones).unwrap();
        ok(row("limax-one-l", &[("a", one), ("b", p), ("z", zero)])).unwrap();
        ok(row(
            "lmax-absorb-l",
            &[("a", max_uv), ("b", p), ("x", p), ("y", q)],
        ))
        .unwrap();
        // `max u v = u`: no case applies to two parameters.
        for rule in ["lmax-zero-r", "lmax-absorb-l"] {
            assert!(ok(row(rule, &[("a", p), ("b", q), ("x", p), ("y", q)])).is_err());
        }
        assert!(ok(row("lmax-plain", &[("a", p), ("b", q), ("out", p)])).is_err());
        // `succ u = u`: instantiation rebuilds the successor.
        let mut instantiation = Structural::default();
        instantiation.insert(Fact::LInstLS(p, 0, p));
        assert!(instantiation
            .validate_simplifying(
                &row(
                    "linstls-succ",
                    &[
                        ("l", succ_u),
                        ("a", p),
                        ("a_prime", p),
                        ("l_prime", p),
                        ("us", 0)
                    ],
                ),
                &stores,
            )
            .is_err());
        let _ = repeated;
    }
}
