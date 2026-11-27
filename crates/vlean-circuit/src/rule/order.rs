//! The kernel's comparison of universe levels (`docs/rules.md` section 5).
//!
//! `LLt` is `is_norm_lt`, `LNorm` is `normalize` and the ranked `LvlLeq(u, 0, v, 0)` is
//! `is_geq(v, u)` of `kernel/level.cpp`, with universe parameters ordered by position. Every
//! sorted order and normal form a prover supplies is checked here: `LLt` facts are the only
//! evidence that two levels differ, identifier equality the only evidence that they agree.
//!
//! The unranked relations are well founded. Order facts by the store identifier of their first
//! argument and then by phase: for a `max` node, `LDom` before `LNList` before `LNorm`; for any
//! other node, `LNorm` before `LDom`. `LNorm(l)` with `l = succ^k r` uses `LNList(r, ...)` and
//! `LDom(r, ...)` with `r <= l` and `r` a `max`, or `LNorm` of the children of an `imax` base.
//! `LNList(r, ...)` recurses on its array prefix and uses `LArg(r, x)`, whose `LNorm(t)` has
//! `t` a leaf strictly below the `max` node `r`. `LDom` recurses on children and normalizes
//! only non-`max` leaves at their own identifier. `LDomN`, `LFlat`, `LLt` and `LOffset` recurse
//! on children and use no normal form.

use super::*;

impl Rule<'_> {
    fn not_kind(&mut self, l: E, kind: u32) {
        let node = level(&mut self.s, &self.g, l);
        let equal = self.s.is_zero(&self.g, node.kind - c(kind));
        self.eq(equal, c(0));
    }

    /// `p` and `q` differ: `LLt(p, q)` if `d` is 0, `LLt(q, p)` if `d` is 1.
    pub(super) fn distinct(&mut self, gate: E, p: E, q: E, d: E) {
        self.s.boolean(self.g.clone(), d.clone());
        let swap = self.s.and(d, q.clone() - p.clone());
        self.s.lookup(Bus::LLt, [p + swap.clone(), q - swap], gate);
    }

    /// `LLt(a, b)`: the kernel's `is_norm_lt(a, b)`. Bases come from `LOffset`.
    pub(super) fn level_order(&mut self, form: &str) {
        let [a, b, ka, kb] = ["a", "b", "ka", "kb"].map(|key| self.n(key));
        let (x, y) = if form == "offset" {
            let base = self.n("base");
            (base.clone(), base)
        } else {
            (self.n("x"), self.n("y"))
        };
        self.need(Bus::LOffset, [a.clone(), x.clone(), ka.clone()]);
        self.need(Bus::LOffset, [b.clone(), y.clone(), kb.clone()]);
        // The kernel's kind order is zero < max < imax < param; a base is never a successor.
        match form {
            // Equal bases: the smaller offset.
            "offset" => self.lt(ka, kb),
            "zero" => {
                self.lev(x, ZERO, &[]);
                self.not_kind(y, ZERO);
            }
            "max" => {
                self.lev(x, MAX, &[]);
                let kind = level(&mut self.s, &self.g, y).kind;
                self.s.polynomial(
                    crate::air::Row::Every,
                    self.g.clone(),
                    kind.clone() - c(IMAX),
                    kind - c(PARAM),
                    c(0),
                );
            }
            "imax" => {
                self.lev(x, IMAX, &[]);
                self.lev(y, PARAM, &[]);
            }
            "param" => {
                let (i, j) = (self.n("i"), self.n("j"));
                self.lev(x, PARAM, std::slice::from_ref(&i));
                self.lev(y, PARAM, std::slice::from_ref(&j));
                self.lt(i, j);
            }
            "lhs" | "rhs" => {
                let (p, q, q_prime) = (self.n("p"), self.n("q"), self.n("q_prime"));
                let p_prime = if form == "lhs" {
                    self.n("p_prime")
                } else {
                    p.clone()
                };
                let left = level(&mut self.s, &self.g, x);
                self.s.polynomial(
                    crate::air::Row::Every,
                    self.g.clone(),
                    left.kind.clone() - c(MAX),
                    left.kind.clone() - c(IMAX),
                    c(0),
                );
                self.eq(left.fields[0].clone(), p.clone());
                self.eq(left.fields[1].clone(), q.clone());
                let right = level(&mut self.s, &self.g, y);
                self.eq(right.kind, left.kind);
                self.eq(right.fields[0].clone(), p_prime.clone());
                self.eq(right.fields[1].clone(), q_prime.clone());
                if form == "lhs" {
                    self.need(Bus::LLt, [p, p_prime]);
                } else {
                    self.need(Bus::LLt, [q, q_prime]);
                }
            }
            _ => unreachable!(),
        }
        self.give(Bus::LLt, [a, b]);
    }

    /// `LFlat(m, t)`: `t` is a leaf of the `max` tree of `m` (`push_max_args`).
    pub(super) fn level_leaf(&mut self, form: &str) {
        let t = self.n("t");
        let m = if form == "leaf" {
            self.not_kind(t.clone(), MAX);
            t.clone()
        } else {
            let (m, a, b) = (self.n("m"), self.n("a"), self.n("b"));
            self.lev(m.clone(), MAX, &[a.clone(), b.clone()]);
            let child = if form == "l" { a } else { b };
            self.need(Bus::LFlat, [child, t.clone()]);
            m
        };
        self.give(Bus::LFlat, [m, t]);
    }

    /// `LNorm(l) = n` (`normalize`) and `LArg(r, x)` (`x` is in the kernel's `args` for `r`).
    pub(super) fn level_normal(&mut self, form: &str) {
        if form == "arg" {
            let [r, t, nt, x] = ["r", "t", "nt", "x"].map(|key| self.n(key));
            self.lev(r.clone(), MAX, &[]);
            self.need(Bus::LFlat, [r.clone(), t.clone()]);
            self.need(Bus::LNorm, [t, nt.clone()]);
            self.need(Bus::LFlat, [nt, x.clone()]);
            self.give(Bus::LArg, [r, x]);
            return;
        }
        let [l, r, k] = ["l", "r", "k"].map(|key| self.n(key));
        self.need(Bus::LOffset, [l.clone(), r.clone(), k.clone()]);
        let n = match form {
            // `zero` and `param` (under successors) are their own normal form.
            "atom" => {
                let kind = level(&mut self.s, &self.g, r).kind;
                self.s.polynomial(
                    crate::air::Row::Every,
                    self.g.clone(),
                    kind.clone() - c(ZERO),
                    kind - c(PARAM),
                    c(0),
                );
                l.clone()
            }
            // `succ^k (mk_imax (normalize a) (normalize b))`.
            "imax" => {
                let [a, b, a_prime, b_prime, m, base, n, km] =
                    ["a", "b", "a_prime", "b_prime", "m", "base", "n", "km"].map(|key| self.n(key));
                self.lev(r, IMAX, &[a.clone(), b.clone()]);
                self.need(Bus::LNorm, [a, a_prime.clone()]);
                self.need(Bus::LNorm, [b, b_prime.clone()]);
                self.need(Bus::LIMaxS, [a_prime, b_prime, m.clone()]);
                self.need(Bus::LOffset, [m, base.clone(), km.clone()]);
                self.need(Bus::LOffset, [n.clone(), base, km + k]);
                n
            }
            // The fold of the sorted, deduplicated arguments, each under `k` successors.
            "max" => {
                let [n, first, args, maxoff] =
                    ["n", "first", "args", "maxoff"].map(|key| self.n(key));
                self.lev(r.clone(), MAX, &[]);
                self.need(
                    Bus::LNList,
                    [r.clone(), k, args.clone(), n.clone(), first, maxoff],
                );
                self.need(Bus::LDom, [r, args]);
                n
            }
            _ => unreachable!(),
        };
        self.give(Bus::LNorm, [l, n]);
    }

    /// `LNList(r, k, args) = (out, first, maxoff)`: `args` is a list of arguments of the `max`
    /// node `r` (`LArg`) in decreasing order (its last cell is the least), their bases strictly
    /// increasing under `is_norm_lt`, with a leading numeral only if every other offset is
    /// smaller; `out` is `mk_max` folded from the right over the entries under `k` successors,
    /// `first` the least entry and `maxoff` the largest entry offset. Only with `LDom(r, args)`,
    /// which `lnorm-max` adds, is the list exactly the kernel's `rargs`.
    pub(super) fn level_list(&mut self, form: &str) {
        let [r, k, args, x, base, out, kx] =
            ["r", "k", "args", "x", "base", "out", "kx"].map(|key| self.n(key));
        self.need(Bus::LArg, [r.clone(), x.clone()]);
        self.need(Bus::LOffset, [x.clone(), base.clone(), kx.clone()]);
        let maxoff = if form == "one" {
            let nil = self.n("nil");
            let [snoc, ..] = self.la(nil.clone());
            self.eq(snoc, c(0));
            self.array(true, args.clone(), nil, x.clone());
            self.need(Bus::LOffset, [out.clone(), base, kx.clone() + k.clone()]);
            kx
        } else {
            let [p, xs, y, base_y, o, ky, m, maxoff] =
                ["p", "xs", "y", "base_y", "o", "ky", "m", "maxoff"].map(|key| self.n(key));
            let [snoc, ..] = self.la(p.clone());
            self.eq(snoc, c(1));
            self.array(true, args.clone(), p.clone(), x.clone());
            self.need(
                Bus::LNList,
                [r.clone(), k.clone(), p, o.clone(), y.clone(), m.clone()],
            );
            self.need(Bus::LOffset, [y, base_y.clone(), ky]);
            self.need(Bus::LLt, [base.clone(), base_y]);
            self.need(
                Bus::LOffset,
                [xs.clone(), base.clone(), kx.clone() + k.clone()],
            );
            self.need(Bus::LMaxS, [xs, o, out.clone()]);
            self.s.max(&self.g, kx.clone(), m.clone(), maxoff.clone());
            let zero = level(&mut self.s, &self.g, base).kind;
            let explicit = self.s.is_zero(&self.g, zero);
            let gate = self.s.and(self.g.clone(), explicit);
            self.s.lt(&gate, m, kx);
            maxoff
        };
        self.give(Bus::LNList, [r, k, args, out, x, maxoff]);
    }

    /// `LDom(m, args)` over the leaves of `m`, normalizing each; `LDomN(m, args)` over the
    /// leaves of a normal form: each is below an entry of `args` with its base, a numeral below
    /// any entry with an offset at least its own.
    pub(super) fn level_domination(&mut self, normalized: bool, form: &str) {
        let bus = if normalized { Bus::LDomN } else { Bus::LDom };
        let args = self.n("args");
        let subject = match (normalized, form) {
            (_, "max") => {
                let (m, a, b) = (self.n("m"), self.n("a"), self.n("b"));
                self.lev(m.clone(), MAX, &[a.clone(), b.clone()]);
                self.need(bus, [a, args.clone()]);
                self.need(bus, [b, args.clone()]);
                m
            }
            (false, "leaf") => {
                let (t, nt) = (self.n("t"), self.n("nt"));
                self.not_kind(t.clone(), MAX);
                self.need(Bus::LNorm, [t.clone(), nt.clone()]);
                self.need(Bus::LDomN, [nt, args.clone()]);
                t
            }
            (true, "leaf") => {
                let [a, x, base_a, base_x, i, ka, kx] =
                    ["a", "x", "base_a", "base_x", "i", "ka", "kx"].map(|key| self.n(key));
                self.not_kind(a.clone(), MAX);
                self.need(Bus::LGet, [args.clone(), i, x.clone()]);
                self.need(Bus::LOffset, [a.clone(), base_a.clone(), ka.clone()]);
                self.need(Bus::LOffset, [x, base_x.clone(), kx.clone()]);
                self.le(ka, kx);
                let kind = level(&mut self.s, &self.g, base_a.clone()).kind;
                let numeral = self.s.is_zero(&self.g, kind);
                self.s.polynomial(
                    crate::air::Row::Every,
                    self.g.clone(),
                    c(1) - numeral,
                    base_x - base_a,
                    c(0),
                );
                a
            }
            _ => unreachable!(),
        };
        self.give(bus, [subject, args]);
    }

    /// `LvlLeq(u, 0, v, 0)`: the kernel's `is_geq(v, u)`, one rule per branch of `is_geq_core`
    /// on `n1 = normalize(v)` and `n2 = normalize(u)`. Premises re-normalize, as `is_geq` does.
    pub(super) fn level_geq(&mut self, form: &str) {
        let (u, v) = (self.n("u"), self.n("v"));
        match form {
            "eq" => {
                let n = self.n("n");
                self.need(Bus::LNorm, [v.clone(), n.clone()]);
                self.need(Bus::LNorm, [u.clone(), n]);
            }
            "zero" => {
                let n2 = self.n("n2");
                self.need(Bus::LNorm, [u.clone(), n2.clone()]);
                self.lev(n2, ZERO, &[]);
            }
            _ => {
                let (n1, n2) = (self.n("n1"), self.n("n2"));
                self.need(Bus::LNorm, [v.clone(), n1.clone()]);
                self.need(Bus::LNorm, [u.clone(), n2.clone()]);
                let premise = |r: &mut Self, index, small: E, big: E| {
                    r.premise(index, Bus::Leq, [small, c(0), big, c(0)]);
                };
                match form {
                    // `is_geq(n1, a) && is_geq(n1, b)`, returned for a `max` or `imax` right side.
                    "max-r" | "imax-r" => {
                        let (a, b) = (self.n("a"), self.n("b"));
                        let kind = if form == "max-r" { MAX } else { IMAX };
                        self.lev(n2, kind, &[a.clone(), b.clone()]);
                        premise(self, 0, a, n1.clone());
                        premise(self, 1, b, n1);
                    }
                    // Reached only if the right side is not a `max`; success returns.
                    "max-l" => {
                        let [a, b, chosen] = ["a", "b", "c"].map(|key| self.n(key));
                        self.not_kind(n2.clone(), MAX);
                        self.lev(n1, MAX, &[a.clone(), b.clone()]);
                        self.s.polynomial(
                            crate::air::Row::Every,
                            self.g.clone(),
                            chosen.clone() - a,
                            chosen.clone() - b,
                            c(0),
                        );
                        premise(self, 0, n2, chosen);
                    }
                    "imax-l" => {
                        let (a, b) = (self.n("a"), self.n("b"));
                        self.not_kind(n2.clone(), MAX);
                        self.not_kind(n2.clone(), IMAX);
                        self.lev(n1, IMAX, &[a, b.clone()]);
                        premise(self, 0, n2, b);
                    }
                    // The offset comparison, reached when neither side is an `imax` and the
                    // right side is not a `max`.
                    "offset" | "succ" => {
                        let (b1, b2) = (self.n("b1"), self.n("b2"));
                        self.not_kind(n2.clone(), MAX);
                        self.not_kind(n2.clone(), IMAX);
                        self.not_kind(n1.clone(), IMAX);
                        let (k1, k2) = if form == "offset" {
                            (self.n("k1"), self.n("k2"))
                        } else {
                            let k = self.n("k");
                            (k.clone(), k)
                        };
                        self.need(Bus::LOffset, [n1, b1.clone(), k1.clone()]);
                        self.need(Bus::LOffset, [n2, b2.clone(), k2.clone()]);
                        if form == "offset" {
                            // Same base, or a numeral right side: compare offsets.
                            let kind = level(&mut self.s, &self.g, b2.clone()).kind;
                            let numeral = self.s.is_zero(&self.g, kind);
                            self.s.polynomial(
                                crate::air::Row::Every,
                                self.g.clone(),
                                c(1) - numeral,
                                b1 - b2,
                                c(0),
                            );
                            self.le(k2, k1);
                        } else {
                            // Equal positive offsets: compare the bases. Where the offset test
                            // applies too it succeeds, so its failure need not be shown.
                            self.lt(c(0), k1);
                            premise(self, 0, b2, b1);
                        }
                    }
                    _ => unreachable!(),
                }
            }
        }
        self.conclusion(Bus::Leq, [u, c(0), v, c(0)]);
    }
}
