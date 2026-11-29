//! The kernel's evaluation guards and the order in which it reduces before it compares
//! (`docs/rules.md` section 7.4). The pinned kernel's `reduce_nat` evaluates a two-argument
//! application of one of fourteen binary primitives, or `Nat.succ` applied to one argument, and
//! refuses the declaration when a guard fires. `is_def_eq_core` takes both sides through
//! `whnf_core` before it compares them, and `whnf_core` puts the major premise of a recursor
//! application through `whnf`. These rules let a derivation step past such a term only where the
//! kernel's computation there returns without refusing.
use super::*;
use vlean_hash::reserved::NAT_SUCC_CLASS;

/// The largest class of a binary primitive.
const BINARY_CLASSES: u32 = 14;

impl Rule<'_> {
    /// `Shape(e)`: `e` is a spine whose head leaves it unchanged under `whnf_core` in both of
    /// the kernel's projection modes, and `e` is not a primitive application, so `reduce_nat(e)`
    /// returns no result without looking at an argument. `shape-const` takes a constant head that
    /// is not a recursor or quotient eliminator; `shape-other` a free variable, sort, pi, literal
    /// or string literal head, or a lambda with no arguments.
    pub(super) fn shape(&mut self, form: &str) {
        let [e, head, args] = ["e", "head", "args"].map(|k| self.n(k));
        self.need(Bus::Spine, [e.clone(), head.clone(), args.clone()]);
        let [_, _, _, len, ..] = self.ea(args);
        if form == "const" {
            let id = self.n("c");
            self.ex(head, CONST, &[id.clone(), self.n("us")]);
            let [class, elim] = self.s.record::<2>(Bus::NatOp, id, &self.g);
            self.eq(elim, c(0));
            let none = self.s.is_zero(&self.g, class.clone());
            let succ = self.s.is_zero(&self.g, class - c(NAT_SUCC_CLASS));
            let two = self.s.is_zero(&self.g, len.clone() - c(2));
            let one = self.s.is_zero(&self.g, len - c(1));
            let binary = self.s.and(c(1) - none - succ.clone(), two);
            let unary = self.s.and(succ, one);
            self.eq(binary + unary, c(0));
        } else {
            let kind = expression(&mut self.s, &self.g, head).kind;
            let mut normal = c(0);
            for k in [FVAR, SORT, PI, NAT, STR] {
                normal = normal + self.s.is_zero(&self.g, kind.clone() - c(k));
            }
            let lambda = self.s.is_zero(&self.g, kind - c(LAM));
            let bare = self.s.is_zero(&self.g, len);
            normal = normal + self.s.and(lambda, bare);
            self.eq(normal, c(1));
        }
        self.give(Bus::Shape, [e]);
    }

    /// `Normal(e, l)`: the kernel's `whnf_core(e)` returns `e` without refusing, with
    /// `cheap_proj = true` for `l = 1` and `cheap_proj = false` for `l = 2`. The two differ only
    /// at a projection head.
    pub(super) fn normal(&mut self, form: &str) {
        let [e, l] = ["e", "l"].map(|k| self.n(k));
        let cheap = form == "proj";
        if cheap {
            self.eq(l.clone(), c(1));
        } else {
            self.s.polynomial(
                crate::air::Row::Every,
                self.g.clone(),
                l.clone() - c(1),
                l.clone() - c(2),
                c(0),
            );
        }
        match form {
            "shape" => self.need(Bus::Shape, [e.clone()]),
            "stuck" => {
                // `whnf(e) = e` includes both `whnf_core` modes.
                let n = self.n("n");
                self.s.boolean(self.g.clone(), n.clone());
                self.premise(0, Bus::Stuck, [e.clone(), n]);
            }
            "partial-rec" | "partial-quot" => {
                // `inductive_reduce_rec` and `quot_reduce_rec` return at once without the
                // major premise.
                let [head, args, id] = ["head", "args", "c"].map(|k| self.n(k));
                self.need(Bus::Spine, [e.clone(), head.clone(), args.clone()]);
                self.ex(head, CONST, &[id.clone(), self.n("us")]);
                let [_, _, _, len, ..] = self.ea(args);
                let kind = slot(&mut self.s, &self.g, id.clone()).kind;
                if form == "partial-rec" {
                    self.eq(kind, c(REC));
                    self.need(Bus::SlotPrivate, [id.clone(), c(0)]);
                    let [prefix, indices] = ["np", "ni"].map(|k| self.n(k));
                    self.premise(0, Bus::RecData, [id, prefix.clone(), indices.clone()]);
                    self.le(len, prefix + indices);
                } else {
                    let lift = self.s.is_zero(&self.g, kind.clone() - c(QUOT_LIFT));
                    let ind = self.s.is_zero(&self.g, kind - c(QUOT_IND));
                    self.eq(lift.clone() + ind, c(1));
                    self.le(len, c(4) + lift);
                }
            }
            "proj" => {
                // With `cheap_proj = true`, `reduce_proj` takes the projected term through
                // `whnf_core` and projects only from a constructor application or a string
                // literal.
                let [head, args, x, xh, xargs] =
                    ["head", "args", "x", "x_head", "x_args"].map(|k| self.n(k));
                self.need(Bus::Spine, [e.clone(), head.clone(), args]);
                self.ex(head, PROJ, &[self.n("s"), self.n("i"), x.clone()]);
                self.premise(0, Bus::Normal, [x.clone(), c(1)]);
                self.need(Bus::Spine, [x, xh.clone(), xargs]);
                let node = expression(&mut self.s, &self.g, xh);
                let string = self.s.is_zero(&self.g, node.kind.clone() - c(STR));
                self.eq(string, c(0));
                let constant = self.s.is_zero(&self.g, node.kind - c(CONST));
                let constant = self.s.and(self.g.clone(), constant);
                let kind = slot(&mut self.s, &constant, node.fields[0].clone()).kind;
                let ctor = self.s.is_zero(&constant, kind - c(CTOR));
                let ctor = self.s.and(constant, ctor);
                self.eq(ctor, c(0));
            }
            _ => unreachable!("unhandled normal rule {form}"),
        }
        self.conclusion(Bus::Normal, [e, l]);
    }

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
            self.need(Bus::NatOp, [id, c(NAT_SUCC_CLASS), c(0)]);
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
                "rec" | "rec-one" => self.stuck_recursor(head, args, form == "rec-one"),
                "rec-opaque" => self.stuck_opaque(head, args),
                "quot" => {
                    // `quot_reduce_rec` puts the argument at `mk_pos` (5 for `Quot.lift`, 4 for
                    // `Quot.ind`) in `whnf` and reduces only a `Quot.mk` application, which no
                    // `Stuck` rule has as its head.
                    let [id, prefix, through, tail, major, m, n] =
                        ["c", "prefix", "through_major", "tail", "major", "m", "n"]
                            .map(|k| self.n(k));
                    self.ex(head, CONST, &[id.clone(), self.n("us")]);
                    let kind = slot(&mut self.s, &self.g, id).kind;
                    let lift = self.s.is_zero(&self.g, kind.clone() - c(QUOT_LIFT));
                    let ind = self.s.is_zero(&self.g, kind - c(QUOT_IND));
                    self.eq(lift.clone() + ind, c(1));
                    let [_, _, _, len, ..] = self.ea(prefix.clone());
                    self.eq(len, c(4) + lift);
                    self.array(false, through.clone(), prefix, major.clone());
                    self.need(Bus::Concat, [through, tail, args]);
                    self.s.boolean(self.g.clone(), n.clone());
                    self.optional(0, Bus::Red, major, m.clone());
                    self.premise(1, Bus::Stuck, [m, n]);
                }
                _ => unreachable!("unhandled stuck rule {form}"),
            }
            c(1)
        };
        self.conclusion(Bus::Stuck, [w, neutral]);
    }

    /// `stuck-rec-opaque`: a recursor application whose major premise K reduces to a stuck
    /// term, for a K-like recursor, or to a theorem application, for any recursor. The kernel
    /// decides it with steps K does not take: a failed `is_def_eq` in `to_cnstr_when_K`, and the
    /// unfolding of the theorem in `whnf` (`docs/rules.md` section 7.4).
    fn stuck_opaque(&mut self, head: E, args: E) {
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
        self.optional(1, Bus::Red, major, m.clone());
        let g = self.g.clone();
        let k = self.s.flag(&g, "k");
        let k = self.s.and(g.clone(), k);
        let theorem = self.s.flag(&g, "thm");
        let theorem = self.s.and(g.clone(), theorem);
        self.flagged_premise(
            2,
            Bus::Stuck,
            [m.clone(), c(1)],
            "m_stuck",
            g.clone() - theorem.clone(),
        );
        self.premise_when(3, Bus::RecK, [rec, self.n("np")], k.clone());
        self.s.eq(g.clone() - k, c(1) - theorem.clone(), c(0));
        let [m_head, m_args] = ["m_head", "m_args"].map(|k| self.n(k));
        self.need(Bus::Spine, [m, m_head.clone(), m_args]);
        let node = expression(&mut self.s, &theorem, m_head);
        self.s.eq(theorem.clone(), node.kind, c(CONST));
        let kind = slot(&mut self.s, &theorem, node.fields[0].clone()).kind;
        self.s.eq(theorem, kind, c(THM));
    }

    /// A recursor application whose major premise is in `whnf` and not a constructor
    /// application. `inductive_reduce_rec` then finds no rule, unless the K rule or structure
    /// eta replaces the major premise; both need an inductive with exactly one constructor.
    /// `stuck-rec` excludes one constructor. `stuck-rec-one` allows it when the constructor has
    /// a field (so the recursor is not K-like) and the inductive has indices, is recursive, or
    /// is a proposition (so `to_cnstr_when_structure` does not expand the major).
    fn stuck_recursor(&mut self, head: E, args: E, one: bool) {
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
        self.need(
            Bus::Spine,
            [family.clone(), family_head.clone(), family_args],
        );
        self.ex(family_head, CONST, &[ind.clone(), levels]);
        let kind = slot(&mut self.s, &self.g, ind.clone()).kind;
        self.eq(kind, c(IND));
        self.need(Bus::SlotPrivate, [ind.clone(), c(0)]);
        let [np, ni, nc, recursive] = ["np", "ni", "nc", "recursive"].map(|k| self.n(k));
        self.premise(
            5,
            Bus::IndData,
            [
                ind.clone(),
                np.clone(),
                ni.clone(),
                nc.clone(),
                recursive.clone(),
            ],
        );
        let single = self.s.is_zero(&self.g, nc.clone() - c(1));
        if !one {
            self.eq(single, c(0));
            return;
        }
        self.eq(nc, c(1));
        let [ctor, fields] = ["k", "nf"].map(|k| self.n(k));
        self.need(Bus::CtorOf, [ctor.clone(), ind, c(0)]);
        self.need(Bus::SlotPrivate, [ctor.clone(), c(0)]);
        self.premise(6, Bus::CtorData, [ctor, np, fields.clone()]);
        self.lt(c(0), fields);
        // A structure-like inductive must be a proposition: `is_prop` of the major's type.
        let unindexed = self.s.is_zero(&self.g, ni);
        let structure = self.s.and(unindexed, c(1) - recursive);
        let structure = self.s.and(self.g.clone(), structure);
        let [sort, sort_l, l] = ["S", "sort_l", "l"].map(|k| self.n(k));
        self.flagged_premise(
            7,
            Bus::Infer,
            [family, sort.clone()],
            "structure",
            structure.clone(),
        );
        // Without the structure test the sort fields are unused and equal.
        self.s.eq(
            self.g.clone() - structure.clone(),
            sort.clone(),
            sort_l.clone(),
        );
        self.optional(8, Bus::Red, sort, sort_l.clone());
        let node = expression(&mut self.s, &structure, sort_l);
        self.s.eq(structure.clone(), node.kind, c(SORT));
        self.s
            .eq(structure.clone(), node.fields[0].clone(), l.clone());
        // `to_cnstr_when_structure` compares the sort with `Prop` syntactically.
        let kind = level(&mut self.s, &structure, l).kind;
        self.s.eq(structure, kind, c(ZERO));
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

    /// The pinned binary primitive `op = const(c, lnil)` with `ConstValue(c) = v` and its
    /// unfolding: the definition value needs no universe instantiation.
    fn primitive_value(&mut self, op: E, value_index: usize) -> E {
        let [id, ty, v] = ["c", "t", "v"].map(|k| self.n(k));
        let [_, us, _] = self.ex(op, CONST, std::slice::from_ref(&id)).fields;
        let [snoc, ..] = self.la(us.clone());
        self.eq(snoc, c(0));
        let [class, _] = self.s.record::<2>(Bus::NatOp, id.clone(), &self.g);
        self.lt(c(0), class.clone());
        self.le(class, c(BINARY_CLASSES));
        let value = self.premise(value_index, Bus::ConstValue, [id.clone(), v.clone()]);
        let ty = self.premise(value_index + 1, Bus::ConstType, [id, c(0), ty]);
        self.eq(value, ty);
        // Simplifying instantiation is the identity for an arity-zero definition.
        self.need(Bus::LInstS, [v.clone(), us, v.clone()]);
        v
    }

    /// Unfold a binary primitive applied to two arguments, where the kernel's `reduce_nat`
    /// returns no result: `whnf` of the first argument is stuck (left), or it is a literal
    /// and `whnf` of the second argument is stuck (right).
    pub(super) fn delta_nat(&mut self, right: bool) -> E {
        let [e, f, op, a, b, fp, out, w, neutral] =
            ["e", "f", "op", "a", "b", "f_prime", "e_prime", "w", "n"].map(|k| self.n(k));
        self.ex(e, APP, &[f.clone(), b.clone()]);
        self.ex(f, APP, &[op.clone(), a.clone()]);
        let v = self.primitive_value(op, 0);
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
        let [class, _] = self.s.record::<2>(Bus::NatOp, slot_id, &candidate);
        let none = self.s.is_zero(&candidate, class.clone());
        let succ = self.s.is_zero(&candidate, class - c(NAT_SUCC_CLASS));
        let binary = self.s.and(binary, nil.clone());
        let binary = self.s.and(binary, c(1) - none - succ.clone());
        let unary = self.s.and(constant, nil);
        let unary = self.s.and(unary, succ);
        (binary, unary)
    }

    /// Classify a subject `e` as `primitive` does, for any expression kind.
    fn subject_primitive(&mut self, e: E) -> (E, E) {
        let g = self.g.clone();
        let node = expression(&mut self.s, &g, e);
        let applied = self.s.is_zero(&g, node.kind - c(APP));
        let applied = self.s.and(g, applied);
        self.primitive(&applied, node.fields[0].clone())
    }

    /// Whether the expression has no free variable, from the store's bound.
    fn closed(&mut self, e: E) -> E {
        let fvb = expression(&mut self.s, &self.g, e).fvb;
        self.s.is_zero(&self.g, fvb)
    }

    /// `x ∨ y` for Booleans.
    fn either(&mut self, x: E, y: E) -> E {
        x.clone() + y.clone() - self.s.and(x, y)
    }

    /// A ranked premise present exactly when `gate` holds, which the Boolean field `flag`
    /// records (the schema's `present_if`). `gate` vanishes off valid rows.
    fn flagged_premise(
        &mut self,
        index: usize,
        bus: Bus,
        message: impl IntoIterator<Item = E>,
        flag: &str,
        gate: E,
    ) {
        let field = self.s.input(flag);
        self.eq(field, gate.clone());
        self.premise_when(index, bus, message, gate);
    }

    /// Premise `NatSafe(subject, safe)` at `index`, present exactly when `safe` differs from
    /// `subject`, and required when `need` holds.
    pub(super) fn safe_premise(&mut self, index: usize, subject: E, safe: E, need: E) {
        let same = self.s.is_zero(&self.g, subject.clone() - safe.clone());
        let present = self.s.and(self.g.clone(), c(1) - same);
        self.s.eq(need, present.clone(), c(1));
        self.premise_when(index, Bus::NatSafe, [subject, safe], present);
    }

    /// `defeq-app-ev`: both subjects are what the kernel compares after `whnf_core` with
    /// `cheap_proj = false`. A primitive application is so by its constant head; any other
    /// subject has `Normal(s, 2)`. `lazy_delta_reduction` calls `reduce_nat` on both before it
    /// gets there when neither has a free variable, or in eager mode (`strict`), unless
    /// `is_def_eq_offset` decides two `Nat.succ` applications; each primitive subject then has
    /// `NatSafe` evidence.
    pub(super) fn congruence_sides(&mut self, a: E, b: E, strict: E) {
        let g = self.g.clone();
        let (a_binary, a_succ) = self.primitive(&g, self.n("f"));
        let (b_binary, b_succ) = self.primitive(&g, self.n("g"));
        let offset = self.s.and(a_succ.clone(), b_succ.clone());
        let (ca, cb) = (self.closed(a.clone()), self.closed(b.clone()));
        let closed = self.s.and(ca, cb);
        let evaluates = self.either(closed, strict);
        let primitive_a = a_binary + a_succ;
        let primitive_b = b_binary + b_succ;
        let need_a = self
            .s
            .and(primitive_a.clone() - offset.clone(), evaluates.clone());
        let need_b = self.s.and(primitive_b.clone() - offset, evaluates);
        let [a_safe, b_safe] = ["a_safe", "b_safe"].map(|k| self.n(k));
        self.safe_premise(2, a.clone(), a_safe, need_a);
        self.safe_premise(3, b.clone(), b_safe, need_b);
        self.flagged_premise(
            4,
            Bus::Normal,
            [a, c(2)],
            "a_normal",
            g.clone() - primitive_a,
        );
        self.flagged_premise(5, Bus::Normal, [b, c(2)], "b_normal", g - primitive_b);
    }

    /// The other side `b` of a comparison the kernel reaches by lazy delta. K certifies the
    /// kernel's full `whnf_core(b)`: `Red(b, b_full)` (omitted when equal) to a term `b_full`
    /// that is a primitive application, normal by its head, or has `Normal(b_full, 2)`. A
    /// one-sided delta step first tries `try_unfold_proj_app`, which takes a projection-headed
    /// `b` to `b_full`, so the pair the kernel continues with is `b_full`. Where `b_full` is a
    /// primitive application `lazy_delta_reduction` calls `reduce_nat` on it unless
    /// `is_def_eq_offset` decides or `open` holds outside eager mode; it then has `NatSafe`.
    /// Returns `b_full`, whether it is a primitive application and a `Nat.succ` one, and the
    /// gate of `Normal(b_full, 2)`.
    fn other_side(&mut self, b: E, gate: Option<E>, red: usize) -> (E, E, E, E) {
        let full = self.n("b_full");
        let gate = match gate {
            Some(gate) => {
                self.s
                    .eq(self.g.clone() - gate.clone(), full.clone(), b.clone());
                gate
            }
            None => self.g.clone(),
        };
        self.optional(red, Bus::Red, b, full.clone());
        let (binary, succ) = self.subject_primitive(full.clone());
        let primitive = binary + succ.clone();
        let rest = gate.clone() - self.s.and(gate, primitive.clone());
        (full, primitive, succ, rest)
    }

    /// `defeq-red-ev`: the kernel compares the unreduced side `b` of a `defeq-red` derivation
    /// only where the derivation ends with `a' = b`; before that, the derivation of
    /// `DefEq(a', b)` relates `b` itself. There `other_side` applies, with `open` meaning that
    /// `b_full` has a free variable. A free variable of `a` exempts nothing: lazy delta can
    /// drop it before it reaches `b_full`, and then evaluates `b_full`. A proof is compared by
    /// `is_def_eq_proof_irrel` before lazy delta, so the kernel only needs its first
    /// `whnf_core`: `Normal(b, 1)` and `b` a proof.
    pub(super) fn reduction_sides(&mut self, a: E, b: E, strict: E, present: E) {
        let g = self.g.clone();
        let end = g.clone() - present;
        let proof = self.s.flag(&g, "proof");
        let proof = self.s.and(g.clone(), proof);
        self.s.eq(proof.clone(), end.clone(), c(1));
        let (full, primitive, succ, rest) =
            self.other_side(b.clone(), Some(end.clone() - proof.clone()), 8);
        let left = expression(&mut self.s, &g, a.clone());
        let literal = self.s.is_zero(&g, left.kind - c(NAT));
        let zero = self.s.is_zero(&g, left.fields[0].clone());
        let positive = self.s.and(literal, c(1) - zero);
        let offset = self.s.and(succ, positive);
        let open = c(1) - self.closed(full.clone());
        let exempt = self.s.and(c(1) - strict, open);
        let evaluated = self.s.and(end.clone() - proof.clone(), primitive - offset);
        let need = evaluated.clone() - self.s.and(evaluated, exempt);
        self.safe_premise(2, full.clone(), self.n("b_safe"), need);
        self.flagged_premise(3, Bus::Normal, [full, c(2)], "b_normal", rest);
        let [ty, sort, sort_l, l] = ["P", "S", "sort_l", "l"].map(|k| self.n(k));
        self.premise_when(4, Bus::Normal, [b.clone(), c(1)], proof.clone());
        self.premise_when(5, Bus::Infer, [b, ty.clone()], proof.clone());
        self.premise_when(6, Bus::Infer, [ty, sort.clone()], proof.clone());
        self.s.eq(g - proof.clone(), sort.clone(), sort_l.clone());
        self.optional(7, Bus::Red, sort, sort_l.clone());
        let node = expression(&mut self.s, &proof, sort_l);
        self.s.eq(proof.clone(), node.kind, c(SORT));
        self.s.eq(proof.clone(), node.fields[0].clone(), l.clone());
        // The kernel's `is_prop` compares the sort with `Prop` syntactically.
        let kind = level(&mut self.s, &proof, l).kind;
        self.s.eq(proof, kind, c(ZERO));
    }

    /// `defeq-delta-nat`: unfold a binary primitive at the head of `a`, applied to at most two
    /// arguments, where `lazy_delta_reduction` unfolds it without evaluating: with two arguments
    /// only when the compared pair (`a` and `b_full`) has a free variable outside eager mode,
    /// with fewer always (`reduce_nat(a)` then has nothing to evaluate). `a` is the kernel's
    /// term by its head and `b` is treated by `other_side`.
    pub(super) fn delta_open(&mut self, a: E, b: E, strict: E) -> E {
        let g = self.g.clone();
        let [op, args, ap] = ["op", "args", "a_prime"].map(|k| self.n(k));
        let v = self.primitive_value(op.clone(), 0);
        self.need(Bus::Apps, [op, args.clone(), a.clone()]);
        self.need(Bus::Apps, [v, args.clone(), ap.clone()]);
        let [_, _, _, len, ..] = self.ea(args);
        self.le(len.clone(), c(2));
        let two = self.s.is_zero(&g, len - c(2));
        self.defeq_optional(2, ap, b.clone(), strict.clone());
        let (full, primitive, _, rest) = self.other_side(b, None, 5);
        let (ca, cb) = (self.closed(a.clone()), self.closed(full.clone()));
        let closed = self.s.and(ca, cb);
        self.s.eq(two.clone(), closed.clone(), c(0));
        self.s.eq(two, strict.clone(), c(0));
        let evaluates = self.either(closed, strict);
        let need = self.s.and(primitive, evaluates);
        self.safe_premise(3, full.clone(), self.n("b_safe"), need);
        self.flagged_premise(4, Bus::Normal, [full, c(2)], "b_normal", rest);
        a
    }

    /// `check-app-open`: the argument is not `eagerReduce _ _`, the kernel's test for its
    /// eager-reduction mode (`is_eager_reduce`): it is not an application of an application of
    /// the constant with the pinned `eagerReduce` address.
    pub(super) fn not_eager(&mut self, a: E) {
        let g = self.g.clone();
        let outer = expression(&mut self.s, &g, a);
        let applied = self.s.is_zero(&g, outer.kind - c(APP));
        let applied = self.s.and(g.clone(), applied);
        let inner = expression(&mut self.s, &applied, outer.fields[0].clone());
        let twice = self.s.is_zero(&applied, inner.kind - c(APP));
        let twice = self.s.and(applied, twice);
        let head = expression(&mut self.s, &twice, inner.fields[0].clone());
        let constant = self.s.is_zero(&twice, head.kind - c(CONST));
        let constant = self.s.and(twice, constant);
        let address: D = self
            .s
            .record::<8>(Bus::Address, head.fields[0].clone(), &constant);
        let pin = vlean_hash::to_u32s(
            &vlean_hash::reserved::reserved_address(&eager_reduce_name()).unwrap(),
        )
        .map(c);
        let eager = self.s.digest_equal(&constant, &address, &pin);
        self.eq(eager, c(0));
    }

    /// Iota on a `Nat.succ` major: the kernel's `whnf` of the major evaluates that successor
    /// unless the major is a literal, which it expands to a constructor without evaluation.
    /// `red-iota` allows a `Nat.succ` constructor only for a literal major; `red-iota-succ`
    /// requires the constructor and `NatSafe` of the reduced major.
    pub(super) fn successor_major(&mut self, evidence: bool, ctor: E, major: E, reduced: E) {
        let g = self.g.clone();
        let [class, _] = self.s.record::<2>(Bus::NatOp, ctor, &g);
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

/// The kernel name `eagerReduce`.
fn eager_reduce_name() -> vlean_hash::Digest {
    vlean_hash::name_str(&vlean_hash::name_anon(), "eagerReduce").unwrap()
}
