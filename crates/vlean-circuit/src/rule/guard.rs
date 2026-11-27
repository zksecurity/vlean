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
                    self.need(Bus::SlotPrivate, [rec.clone(), c(0)]);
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
                    self.need(Bus::SlotPrivate, [ind.clone(), c(0)]);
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

    /// `NatSafe(e, w)`: the kernel's `reduce_nat(e)` returns without refusing. A reduction of a
    /// primitive application starts with an evaluation or with `red-delta-nat-*`, which
    /// certifies that `reduce_nat` returns no result. A stuck `Nat.succ` application is the
    /// other case; its argument is the witness.
    pub(super) fn nat_safe(&mut self, stuck: bool) {
        let [e, w] = ["e", "w"].map(|k| self.n(k));
        if stuck {
            self.ex(e.clone(), APP, &[self.n("head"), w.clone()]);
            self.premise(0, Bus::Stuck, [e.clone(), c(0)]);
        } else {
            self.premise(0, Bus::Red, [e.clone(), w.clone()]);
        }
        for id in [&e, &w] {
            let lbr = expression(&mut self.s, &self.g, id.clone()).lbr;
            self.eq(lbr, c(0));
        }
        self.conclusion(Bus::NatSafe, [e, w]);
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
        let [snoc, ..] = self.la(us.clone());
        self.eq(snoc, c(0));
        let [class] = self.s.record::<1>(Bus::NatOp, id.clone(), &self.g);
        self.lt(c(0), class.clone());
        self.le(class, c(BINARY_CLASSES));
        let value = self.premise(0, Bus::ConstValue, [id.clone(), v.clone()]);
        let ty = self.premise(1, Bus::ConstType, [id, c(0), ty]);
        self.eq(value, ty);
        // Simplifying instantiation is the identity for an arity-zero definition.
        self.need(Bus::LInstS, [v.clone(), us, v.clone()]);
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

    /// Classify `e = app f x` under `gate`: whether it is a binary primitive applied to two
    /// arguments, and whether it is `Nat.succ` applied to one. Deterministic: every field
    /// read is recorded, and the slot's class is the slot store's.
    pub(super) fn primitive(&mut self, gate: &E, f: E) -> (E, E) {
        let function = expression(&mut self.s, gate, f);
        let applied = self.s.is_zero(gate, function.kind.clone() - c(APP));
        let applied = self.s.and(gate.clone(), applied);
        let constant = self.s.is_zero(gate, function.kind.clone() - c(CONST));
        let constant = self.s.and(gate.clone(), constant);
        let op = expression(&mut self.s, &applied, function.fields[0].clone());
        let binary = self.s.is_zero(&applied, op.kind - c(CONST));
        let binary = self.s.and(applied, binary);
        let slot_id = self.s.and(binary.clone(), op.fields[0].clone())
            + self.s.and(constant.clone(), function.fields[0].clone());
        let levels = self.s.and(binary.clone(), op.fields[1].clone())
            + self.s.and(constant.clone(), function.fields[1].clone());
        let candidate = binary.clone() + constant.clone();
        let [snoc, ..] = self.s.record::<5>(Bus::LevelArray, levels, &candidate);
        let nil = self.s.is_zero(&candidate, snoc);
        let [class] = self.s.record::<1>(Bus::NatOp, slot_id, &candidate);
        let none = self.s.is_zero(&candidate, class.clone());
        let succ = self.s.is_zero(&candidate, class - c(NAT_SUCC_CLASS));
        let binary = self.s.and(binary, nil.clone());
        let binary = self.s.and(binary, c(1) - none - succ.clone());
        let unary = self.s.and(constant, nil);
        let unary = self.s.and(unary, succ);
        (binary, unary)
    }

    /// Premise `NatSafe(subject, safe)` at `index`, present exactly when `safe` differs from
    /// `subject`, and required when `need` holds.
    pub(super) fn safe_premise(&mut self, index: usize, subject: E, safe: E, need: E) {
        let same = self.s.is_zero(&self.g, subject.clone() - safe.clone());
        let present = self.s.and(self.g.clone(), c(1) - same);
        self.s.eq(need, present.clone(), c(1));
        self.premise_when(index, Bus::NatSafe, [subject, safe], present);
    }

    /// `defeq-app`: neither subject may be a primitive application, except two `Nat.succ`
    /// applications, which the kernel's `is_def_eq_offset` compares without evaluating.
    /// `defeq-app-nat`: each such subject has `NatSafe` evidence.
    pub(super) fn congruence_sides(&mut self, evidence: bool, a: E, b: E) {
        let g = self.g.clone();
        let (a_binary, a_succ) = self.primitive(&g, self.n("f"));
        let (b_binary, b_succ) = self.primitive(&g, self.n("g"));
        let offset = self.s.and(a_succ.clone(), b_succ.clone());
        let need_a = a_binary + a_succ - offset.clone();
        let need_b = b_binary + b_succ - offset;
        if evidence {
            let [a_safe, b_safe] = ["a_safe", "b_safe"].map(|k| self.n(k));
            self.safe_premise(2, a, a_safe, need_a);
            self.safe_premise(3, b, b_safe, need_b);
        } else {
            self.eq(need_a, c(0));
            self.eq(need_b, c(0));
        }
    }

    /// `defeq-red` reduces `a`. The kernel evaluates the other side `b` before it unfolds `a`
    /// unless `is_def_eq_offset` decides: `a` a positive literal, `b` a `Nat.succ` application.
    /// `defeq-red` excludes a primitive application `b`; `defeq-red-nat` requires one, with
    /// `NatSafe` evidence. A primitive `a` needs none: a reduction of it is an evaluation or
    /// `red-delta-nat-*`.
    pub(super) fn other_side(&mut self, evidence: bool, a: E, b: E) {
        let g = self.g.clone();
        let node = expression(&mut self.s, &g, b.clone());
        let applied = self.s.is_zero(&g, node.kind - c(APP));
        let applied = self.s.and(g.clone(), applied);
        let (binary, succ) = self.primitive(&applied, node.fields[0].clone());
        let left = expression(&mut self.s, &g, a);
        let literal = self.s.is_zero(&g, left.kind - c(NAT));
        let zero = self.s.is_zero(&g, left.fields[0].clone());
        let positive = self.s.and(literal, c(1) - zero);
        let offset = self.s.and(succ.clone(), positive);
        let need = binary + succ - offset;
        if evidence {
            self.eq(need, c(1));
            self.premise(2, Bus::NatSafe, [b, self.n("b_safe")]);
        } else {
            self.eq(need, c(0));
        }
    }

    /// Iota on a `Nat.succ` major: the kernel's `whnf` of the major evaluates that successor
    /// unless the major is a literal, which it expands to a constructor without evaluation.
    /// `red-iota` allows a `Nat.succ` constructor only for a literal major; `red-iota-succ`
    /// requires the constructor and `NatSafe` of the reduced major.
    pub(super) fn successor_major(&mut self, evidence: bool, ctor: E, major: E, reduced: E) {
        let g = self.g.clone();
        let [class] = self.s.record::<1>(Bus::NatOp, ctor, &g);
        if evidence {
            self.eq(class, c(NAT_SUCC_CLASS));
            self.premise(2, Bus::NatSafe, [reduced, self.n("major_safe")]);
        } else {
            let succ = self.s.is_zero(&g, class - c(NAT_SUCC_CLASS));
            let succ = self.s.and(g.clone(), succ);
            let kind = expression(&mut self.s, &g, major).kind;
            self.s.eq(succ, kind, c(NAT));
        }
    }
}
