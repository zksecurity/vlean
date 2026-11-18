//! Simplifying universe instantiation (`docs/rules.md` section 3.10).
//!
//! `LInstLS` instantiates a level and rebuilds a `max` or `imax` node through `LMaxS` or
//! `LIMaxS`. Each `lmax-*` and `limax-*` rule is one branch of the kernel's `mk_max` or `mk_imax`
//! and a semantic identity, so `LInstLS(l, us) = l'` implies that `l'` is equivalent to the pure
//! substitution of `us` into `l` whichever branches a prover picks. Sameness conditions are
//! identifier equalities; no row relies on two identifiers being different.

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
                self.lev(
                    l.clone(),
                    if max { MAX } else { IMAX },
                    &[a.clone(), b.clone()],
                );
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

    /// `left` is the identifier `x` or the identifier `y`: `(left - x) * (left - y) = 0`.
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
            "plain" => {
                let (b, out) = (self.n("b"), self.n("out"));
                self.lev(out.clone(), MAX, &[a.clone(), b.clone()]);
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
            // imax 1 b = b
            "one-l" => {
                let z = self.n("z");
                self.lev(a.clone(), SUCC, std::slice::from_ref(&z));
                self.lev(z, ZERO, &[]);
                (self.n("b"), self.n("b"))
            }
            "plain" => {
                let (b, out) = (self.n("b"), self.n("out"));
                self.lev(out.clone(), IMAX, &[a.clone(), b.clone()]);
                (b, out)
            }
            _ => unreachable!(),
        };
        self.give(Bus::LIMaxS, [a, b, out]);
    }
}
