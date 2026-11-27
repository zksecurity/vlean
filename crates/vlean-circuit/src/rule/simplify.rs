//! The kernel's universe instantiation and level constructors (`docs/rules.md` section 3.10).
//!
//! `LInstLS` is the kernel's level `instantiate` with freshly allocated arguments: every `max` or
//! `imax` node that mentions a parameter is rebuilt through `LMaxS` or `LIMaxS`, and a node
//! without parameters is kept. `LMaxS(a, b) = out` and `LIMaxS(a, b) = out` are exactly the
//! kernel's `mk_max` and `mk_imax`: each rule is one branch, and a branch whose result could
//! differ from an earlier branch's carries the evidence that the earlier branches do not apply.
//! Sameness is identifier equality; difference is an `LLt` fact (`rule/order.rs`).

use super::*;
use crate::air::Row;

impl Rule<'_> {
    pub(super) fn level_simplification(&mut self, family: &str, form: &str) {
        match family {
            "linstls" => self.simplifying_level_instantiation(form),
            "linstas" => {
                let (src, us, dst) = (self.n("vs"), self.n("us"), self.n("vs_prime"));
                if form == "nil" {
                    let [a, ..] = self.la(src.clone());
                    let [b, ..] = self.la(dst.clone());
                    self.eq(a, c(0));
                    self.eq(b, c(0));
                } else {
                    self.array(true, src.clone(), self.n("p"), self.n("u"));
                    self.array(true, dst.clone(), self.n("p_prime"), self.n("u_prime"));
                    self.need(Bus::LInstAS, [self.n("p"), us.clone(), self.n("p_prime")]);
                    self.need(Bus::LInstLS, [self.n("u"), us.clone(), self.n("u_prime")]);
                }
                self.give(Bus::LInstAS, [src, us, dst]);
            }
            "loffset" => {
                let l = self.n("l");
                if form == "base" {
                    let kind = level(&mut self.s, &self.g, l.clone()).kind;
                    let is_succ = self.s.is_zero(&self.g, kind - c(SUCC));
                    self.eq(is_succ, c(0));
                    self.give(Bus::LOffset, [l.clone(), l, c(0)]);
                } else {
                    let [a, base, k] = ["a", "base", "k"].map(|key| self.n(key));
                    self.lev(l.clone(), SUCC, std::slice::from_ref(&a));
                    self.need(Bus::LOffset, [a, base.clone(), k.clone()]);
                    self.give(Bus::LOffset, [l, base, k + c(1)]);
                }
            }
            "lmax" => self.simplifying_max(form),
            "limax" => self.simplifying_imax(form),
            _ => unreachable!(),
        }
    }

    fn simplifying_level_instantiation(&mut self, form: &str) {
        let (l, us) = (self.n("l"), self.n("us"));
        let out = match form {
            "skip" => {
                let node = level(&mut self.s, &self.g, l.clone());
                self.eq(node.lpb, c(0));
                l.clone()
            }
            "param" => {
                self.lev(l.clone(), PARAM, &[self.n("i")]);
                self.need(Bus::LGet, [us.clone(), self.n("i"), self.n("u")]);
                self.n("u")
            }
            "succ" => {
                let [a, a_prime, out] = ["a", "a_prime", "l_prime"].map(|key| self.n(key));
                self.lev(l.clone(), SUCC, std::slice::from_ref(&a));
                self.lev(out.clone(), SUCC, std::slice::from_ref(&a_prime));
                self.need(Bus::LInstLS, [a, us.clone(), a_prime]);
                out
            }
            "max" | "imax" => {
                let [a, b, a_prime, b_prime, out] =
                    ["a", "b", "a_prime", "b_prime", "l_prime"].map(|key| self.n(key));
                let max = form == "max";
                let node = self.lev(
                    l.clone(),
                    if max { MAX } else { IMAX },
                    &[a.clone(), b.clone()],
                );
                // `instantiate` keeps a node without parameters.
                self.lt(c(0), node.lpb);
                self.need(Bus::LInstLS, [a, us.clone(), a_prime.clone()]);
                self.need(Bus::LInstLS, [b, us.clone(), b_prime.clone()]);
                let combine = if max { Bus::LMaxS } else { Bus::LIMaxS };
                self.need(combine, [a_prime, b_prime, out.clone()]);
                out
            }
            _ => unreachable!(),
        };
        self.give(Bus::LInstLS, [l, us, out]);
    }

    fn one_of(&mut self, left: E, x: E, y: E) {
        self.s
            .polynomial(Row::Every, self.g.clone(), left.clone() - x, left - y, c(0));
    }

    fn simplifying_max(&mut self, form: &str) {
        let a = self.n("a");
        let (b, out) = match form {
            // max a a = a
            "same" => (a.clone(), a.clone()),
            // max 0 b = b
            "zero-l" => {
                self.lev(a.clone(), ZERO, &[]);
                (self.n("b"), self.n("b"))
            }
            // max a 0 = a
            "zero-r" => {
                self.lev(self.n("b"), ZERO, &[]);
                (self.n("b"), a.clone())
            }
            // max a (max x y) = max x y when a is x or y; symmetrically on the left.
            "absorb-r" | "absorb-l" => {
                let (b, x, y) = (self.n("b"), self.n("x"), self.n("y"));
                let right = form == "absorb-r";
                let (outer, inner) = if right {
                    (b.clone(), a.clone())
                } else {
                    (a.clone(), b.clone())
                };
                self.lev(outer.clone(), MAX, &[x.clone(), y.clone()]);
                self.one_of(inner, x, y);
                (b, outer)
            }
            // max (succ^ka base) (succ^kb base) is the one with the larger offset; numerals
            // succ^k 0 compare the same way even with distinct identifiers for zero.
            "explicit" | "offset" => {
                let [b, out, ka, kb] = ["b", "out", "ka", "kb"].map(|key| self.n(key));
                let (base_a, base_b) = if form == "explicit" {
                    let (base_a, base_b) = (self.n("base_a"), self.n("base_b"));
                    self.lev(base_a.clone(), ZERO, &[]);
                    self.lev(base_b.clone(), ZERO, &[]);
                    (base_a, base_b)
                } else {
                    (self.n("base"), self.n("base"))
                };
                self.need(Bus::LOffset, [a.clone(), base_a, ka.clone()]);
                self.need(Bus::LOffset, [b.clone(), base_b, kb.clone()]);
                self.s
                    .max_by(&self.g, ka, kb, a.clone(), b.clone(), out.clone());
                (b, out)
            }
            // No earlier branch applies: neither argument is `zero`, the bases differ (so the
            // arguments are neither equal nor both numerals), and neither argument is a child
            // of the other when that one is a `max`.
            "plain" => {
                let (b, out) = (self.n("b"), self.n("out"));
                self.lev(out.clone(), MAX, &[a.clone(), b.clone()]);
                let left = level(&mut self.s, &self.g, a.clone());
                let right = level(&mut self.s, &self.g, b.clone());
                for kind in [left.kind.clone(), right.kind.clone()] {
                    let zero = self.s.is_zero(&self.g, kind);
                    self.eq(zero, c(0));
                }
                let [base_a, base_b, ka, kb] =
                    ["base_a", "base_b", "ka", "kb"].map(|key| self.n(key));
                self.need(Bus::LOffset, [a.clone(), base_a.clone(), ka]);
                self.need(Bus::LOffset, [b.clone(), base_b.clone(), kb]);
                let d = self.n("d_base");
                self.distinct(self.g.clone(), base_a, base_b, d);
                for (outer, inner, bits) in [
                    (&right, a.clone(), ["d_bl", "d_br"]),
                    (&left, b.clone(), ["d_al", "d_ar"]),
                ] {
                    let is_max = self.s.is_zero(&self.g, outer.kind.clone() - c(MAX));
                    let gate = self.s.and(self.g.clone(), is_max);
                    for (child, bit) in outer.fields.clone().into_iter().zip(bits) {
                        let d = self.n(bit);
                        self.distinct(gate.clone(), inner.clone(), child, d);
                    }
                }
                (b, out)
            }
            _ => unreachable!(),
        };
        self.give(Bus::LMaxS, [a, b, out]);
    }

    fn simplifying_imax(&mut self, form: &str) {
        let a = self.n("a");
        let (b, out) = match form {
            // imax a a = a
            "same" => (a.clone(), a.clone()),
            // imax a b = max a b when b is never zero
            "pos" => {
                let (b, out) = (self.n("b"), self.n("out"));
                let positive = level(&mut self.s, &self.g, b.clone()).positive;
                self.eq(positive, c(1));
                self.need(Bus::LMaxS, [a.clone(), b.clone(), out.clone()]);
                (b, out)
            }
            // imax a 0 = 0
            "zero-r" => {
                let b = self.n("b");
                self.lev(b.clone(), ZERO, &[]);
                (b.clone(), b)
            }
            // imax 0 b = b
            "zero-l" => {
                self.lev(a.clone(), ZERO, &[]);
                (self.n("b"), self.n("b"))
            }
            // imax 1 b = b, after the `pos` branch: for a positive `b` that is `max 1 b`.
            "one-l" => {
                let z = self.n("z");
                self.lev(a.clone(), SUCC, std::slice::from_ref(&z));
                self.lev(z, ZERO, &[]);
                let b = self.n("b");
                let positive = level(&mut self.s, &self.g, b.clone()).positive;
                self.eq(positive, c(0));
                (b.clone(), b)
            }
            // No earlier branch applies: `b` is not positive and not `zero`, `a` is neither
            // `zero` nor `succ zero`, and `a` and `b` differ.
            "plain" => {
                let (b, out) = (self.n("b"), self.n("out"));
                self.lev(out.clone(), IMAX, &[a.clone(), b.clone()]);
                let right = level(&mut self.s, &self.g, b.clone());
                self.eq(right.positive, c(0));
                let zero = self.s.is_zero(&self.g, right.kind);
                self.eq(zero, c(0));
                let left = level(&mut self.s, &self.g, a.clone());
                let zero = self.s.is_zero(&self.g, left.kind.clone());
                self.eq(zero, c(0));
                let is_succ = self.s.is_zero(&self.g, left.kind - c(SUCC));
                let gate = self.s.and(self.g.clone(), is_succ);
                let child = level(&mut self.s, &gate, left.fields[0].clone()).kind;
                let one = self.s.is_zero(&gate, child);
                self.s.eq(gate, one, c(0));
                let d = self.n("d");
                self.distinct(self.g.clone(), a.clone(), b.clone(), d);
                (b, out)
            }
            _ => unreachable!(),
        };
        self.give(Bus::LIMaxS, [a, b, out]);
    }
}
