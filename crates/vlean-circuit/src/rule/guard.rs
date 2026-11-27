//! The kernel's evaluation guards (`docs/rules.md` section 7.4). The pinned kernel's `reduce_nat`
//! evaluates a two-argument application of one of fourteen binary primitives, or `Nat.succ`
//! applied to one argument, and refuses the declaration when a guard fires. These rules let a
//! derivation step past such an application only where `reduce_nat` returns no result or
//! evaluates without refusing.
use super::*;
use vlean_hash::reserved::NAT_SUCC_CLASS;

/// The largest class of a binary primitive.
const BINARY_CLASSES: u32 = 14;

impl Rule<'_> {
    /// `Stuck(w, n)`: the kernel's `whnf(w)` is `w`, which is neither a literal nor `Nat.zero`.
    /// `n = 1` says moreover that `w` is not a constructor application.
    pub(super) fn stuck(&mut self, form: &str) {
        let w = self.n("w");
        let lbr = expression(&mut self.s, &self.g, w.clone()).lbr;
        self.eq(lbr, c(0));
        let neutral = if form == "succ" {
            let [head, v, id, m, inner] = ["head", "v", "c", "m", "m_neutral"].map(|k| self.n(k));
            self.ex(w.clone(), APP, &[head.clone(), v.clone()]);
            let [_, us, _] = self.ex(head, CONST, std::slice::from_ref(&id)).fields;
            let [snoc, ..] = self.la(us);
            self.eq(snoc, c(0));
            self.need(Bus::NatOp, [id, c(NAT_SUCC_CLASS)]);
            self.s.boolean(self.g.clone(), inner.clone());
            self.optional(0, Bus::Red, v, m.clone());
            self.premise(1, Bus::Stuck, [m, inner]);
            c(0)
        } else {
            let [head, args] = ["head", "args"].map(|k| self.n(k));
            self.need(Bus::Spine, [w.clone(), head.clone(), args.clone()]);
            match form {
                "fvar" => {
                    self.ex(head, FVAR, &[]);
                }
                "const" => {
                    self.ex(head, CONST, &[self.n("c"), self.n("us")]);
                    let id = self.n("c");
                    let kind = slot(&mut self.s, &self.g, id).kind;
                    let axiom = self.s.is_zero(&self.g, kind.clone() - c(AXIOM));
                    let opaque = self.s.is_zero(&self.g, kind - c(OPAQUE));
                    self.eq(axiom + opaque, c(1));
                }
                "proj" => {
                    let [x, m] = ["x", "m"].map(|k| self.n(k));
                    self.ex(head, PROJ, &[self.n("c"), self.n("i"), x.clone()]);
                    self.optional(0, Bus::Red, x, m.clone());
                    self.premise(1, Bus::Stuck, [m, c(1)]);
                }
                "rec" => {
                    let rec = self.n("r");
                    self.ex(head, CONST, &[rec.clone(), self.n("us")]);
                    let kind = slot(&mut self.s, &self.g, rec.clone()).kind;
                    self.eq(kind, c(REC));
                    let [prefix, indices, before, through, tail, major, m] = [
                        "prefix",
                        "indices",
                        "before_major",
                        "through_major",
                        "tail",
                        "major",
                        "m",
                    ]
                    .map(|k| self.n(k));
                    let [_, _, _, nprefix, ..] = self.ea(prefix.clone());
                    let [_, _, _, nindices, ..] = self.ea(indices.clone());
                    self.premise(0, Bus::RecData, [rec.clone(), nprefix, nindices]);
                    self.need(Bus::Concat, [prefix, indices, before.clone()]);
                    self.array(false, through.clone(), before, major.clone());
                    self.need(Bus::Concat, [through, tail, args]);
                    self.optional(1, Bus::Red, major.clone(), m.clone());
                    self.premise(2, Bus::Stuck, [m, c(1)]);
                    // The major's inductive has two constructors or more, so neither the
                    // K rule nor structure eta replaces the major premise.
                    let [ty, family, family_head, family_args, ind, levels] = [
                        "major_type",
                        "family",
                        "family_head",
                        "family_args",
                        "I",
                        "ls",
                    ]
                    .map(|k| self.n(k));
                    self.premise(3, Bus::Infer, [major, ty.clone()]);
                    self.optional(4, Bus::Red, ty, family.clone());
                    self.need(Bus::Spine, [family, family_head.clone(), family_args]);
                    self.ex(family_head, CONST, &[ind.clone(), levels]);
                    let kind = slot(&mut self.s, &self.g, ind.clone()).kind;
                    self.eq(kind, c(IND));
                    let [np, ni, nc, recursive] =
                        ["np", "ni", "nc", "recursive"].map(|k| self.n(k));
                    self.le(c(2), nc.clone());
                    self.premise(5, Bus::IndData, [ind, np, ni, nc, recursive]);
                }
                _ => unreachable!("unhandled stuck rule {form}"),
            }
            c(1)
        };
        self.conclusion(Bus::Stuck, [w, neutral]);
    }

    /// Unfold a binary primitive applied to two arguments, where the kernel's `reduce_nat`
    /// returns no result: `whnf` of the first argument is stuck (left), or it is a literal
    /// and `whnf` of the second argument is stuck (right).
    pub(super) fn delta_nat(&mut self, right: bool) -> E {
        let [e, f, op, a, b, id, ty, v, fp, out, w, neutral] = [
            "e", "f", "op", "a", "b", "c", "t", "v", "f_prime", "e_prime", "w", "n",
        ]
        .map(|k| self.n(k));
        self.ex(e, APP, &[f.clone(), b.clone()]);
        self.ex(f, APP, &[op.clone(), a.clone()]);
        let [_, us, _] = self.ex(op, CONST, std::slice::from_ref(&id)).fields;
        let [snoc, ..] = self.la(us);
        self.eq(snoc, c(0));
        let [class] = self.s.record::<1>(Bus::NatOp, id.clone(), &self.g);
        self.lt(c(0), class.clone());
        self.le(class, c(BINARY_CLASSES));
        let value = self.premise(0, Bus::ConstValue, [id.clone(), v.clone()]);
        let ty = self.premise(1, Bus::ConstType, [id, c(0), ty]);
        self.eq(value, ty);
        self.ex(fp.clone(), APP, &[v, a.clone()]);
        self.ex(out.clone(), APP, &[fp, b.clone()]);
        self.s.boolean(self.g.clone(), neutral.clone());
        if right {
            let [literal, reduct] = ["A", "a_whnf"].map(|k| self.n(k));
            self.literal_length(literal.clone());
            self.optional(2, Bus::Red, a, reduct.clone());
            self.optional(3, Bus::Red, literal, reduct);
            self.optional(4, Bus::Red, b, w.clone());
            self.premise(5, Bus::Stuck, [w, neutral]);
        } else {
            self.optional(2, Bus::Red, a, w.clone());
            self.premise(3, Bus::Stuck, [w, neutral]);
        }
        out
    }
}
