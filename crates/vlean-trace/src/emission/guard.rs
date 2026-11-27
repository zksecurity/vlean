//! Evidence for the kernel's evaluation guards (`docs/rules.md` section 7.4): where the
//! pinned kernel's `reduce_nat` returns no result (`Stuck`, `red-delta-nat-*`).
use super::*;
use crate::env::ConstKind;

/// An application on which the kernel's `reduce_nat` acts.
pub(super) enum Primitive {
    /// A binary primitive applied to exactly two arguments.
    Binary { f: E, op: E, a: E, b: E, c: N },
    /// `Nat.succ` applied to one argument.
    Succ { head: E, v: E },
}

impl Recording {
    pub(super) fn primitive_application(tc: &TypeChecker<'_>, e: E) -> Option<Primitive> {
        let store = &tc.env.store;
        let ExprNode::App(f, b) = store.node(e) else {
            return None;
        };
        match store.node(f) {
            ExprNode::App(op, a) => {
                let ExprNode::Const(c, us) = store.node(op) else {
                    return None;
                };
                (store.llist(us).is_empty() && tc.env.prims.nat_ops.contains_key(&c))
                    .then_some(Primitive::Binary { f, op, a, b, c })
            }
            ExprNode::Const(c, us) => (store.llist(us).is_empty()
                && Some(c) == tc.env.prims.nat_succ)
                .then_some(Primitive::Succ { head: f, v: b }),
            _ => None,
        }
    }

    /// A literal or `Nat.zero`: the kernel's `is_nat_lit_ext`.
    fn literal_ext(tc: &TypeChecker<'_>, e: E) -> bool {
        match tc.env.store.node(e) {
            ExprNode::NatLit(_) => true,
            ExprNode::Const(c, us) => {
                Some(c) == tc.env.prims.nat_zero && tc.env.store.llist(us).is_empty()
            }
            _ => false,
        }
    }

    /// Unfold a binary primitive applied to two arguments where the kernel's `reduce_nat`
    /// returns no result. Where it would evaluate instead, record the evaluation.
    pub(super) fn delta_nat(&mut self, tc: &mut TypeChecker<'_>, e: E) -> R<(E, u64)> {
        let Some(Primitive::Binary { f, op, a, b, c }) = Self::primitive_application(tc, e) else {
            return Self::unsupported("not a binary primitive application");
        };
        if let Some(result) = self.reduce_nat_value(tc, e)? {
            return Ok(result);
        }
        let info = tc
            .env
            .get(c)
            .cloned()
            .ok_or_else(|| KernelError::operational("unknown constant".into()))?;
        let ConstKind::Def { value, .. } = info.kind else {
            return Self::unsupported("primitive without a definition");
        };
        let q = self.constant_fact_rank(&info)?;
        let instantiated = self.instantiate_lparams_simplifying(tc, value, &info.lparams, &[])?;
        if instantiated != value {
            return Err(KernelError::operational(
                "arity-zero primitive changed during universe instantiation".into(),
            ));
        }
        let fp = tc.env.store.app(value, a);
        let out = tc.env.store.app(fp, b);
        let mut fields: Vec<(&'static str, u64)> = vec![
            ("e", e as u64),
            ("f", f as u64),
            ("op", op as u64),
            ("a", a as u64),
            ("b", b as u64),
            ("c", c as u64),
            ("t", info.ty as u64),
            ("v", value as u64),
            ("f_prime", fp as u64),
            ("e_prime", out as u64),
        ];
        let mut premises = vec![(0, q), (1, q)];
        // `reduce_nat` takes the first argument through `whnf` first.
        let left = tc.whnf(a)?;
        let rule = if !Self::literal_ext(tc, left) {
            let (left, reduction) = self.reduce_operand(tc, a, left)?;
            let (rank, neutral) = self.stuck(tc, left)?;
            self.optional_red(a, left, reduction, 2, &mut premises)?;
            premises.push((3, rank));
            fields.extend([("w", left as u64), ("n", neutral)]);
            "red-delta-nat-left"
        } else {
            let operand = self.literal_operand(tc, a)?;
            fields.push(("A", operand.literal as u64));
            self.operand_premises(&operand, "a_whnf", 2, 3, &mut fields, &mut premises)?;
            let right = tc.whnf(b)?;
            if Self::literal_ext(tc, right) {
                return Self::unsupported("reduce_nat evaluates this primitive application");
            }
            let (right, reduction) = self.reduce_operand(tc, b, right)?;
            let (rank, neutral) = self.stuck(tc, right)?;
            self.optional_red(b, right, reduction, 4, &mut premises)?;
            premises.push((5, rank));
            fields.extend([("w", right as u64), ("n", neutral)]);
            "red-delta-nat-right"
        };
        let rank = self.push_in_scope(
            rule,
            &fields,
            &premises,
            true,
            0,
            (Some(tc), Some(&info.lparams)),
        )?;
        Ok((out, rank))
    }

    /// `Stuck(w, n)`: the kernel's `whnf(w)` is `w`, not a literal or `Nat.zero`. Returns the
    /// rank and `n` (1 when `w` is not a constructor application).
    pub(super) fn stuck(&mut self, tc: &mut TypeChecker<'_>, w: E) -> R<(u64, u64)> {
        let head = tc.env.store.app_fn(w);
        match tc.env.store.node(head) {
            ExprNode::FVar(_) if !tc.is_let_fvar(head) => {
                let (_, args) = self.record_spine(tc, w)?;
                let fields = [("w", w as u64), ("head", head as u64), ("args", args)];
                Ok((self.push(tc, "stuck-fvar", &fields, &[], true)?, 1))
            }
            ExprNode::Proj(c, i, x) => {
                let (m, rank, reduction) = self.neutral_reduct(tc, x)?;
                let (_, args) = self.record_spine(tc, w)?;
                let mut premises = vec![(1, rank)];
                self.optional_red(x, m, reduction, 0, &mut premises)?;
                let fields = [
                    ("w", w as u64),
                    ("head", head as u64),
                    ("args", args),
                    ("x", x as u64),
                    ("m", m as u64),
                    ("c", c as u64),
                    ("i", u64::from(i)),
                ];
                Ok((self.push(tc, "stuck-proj", &fields, &premises, true)?, 1))
            }
            ExprNode::Const(c, us) => {
                let info = tc
                    .env
                    .get(c)
                    .cloned()
                    .ok_or_else(|| KernelError::operational("unknown constant".into()))?;
                match info.kind {
                    ConstKind::Axiom | ConstKind::Opaque { .. } => {
                        let (_, args) = self.record_spine(tc, w)?;
                        let levels = tc.env.store.llist(us).to_vec();
                        let us = self.level_array(&levels);
                        let fields = [
                            ("w", w as u64),
                            ("head", head as u64),
                            ("args", args),
                            ("c", c as u64),
                            ("us", us),
                        ];
                        Ok((self.push(tc, "stuck-const", &fields, &[], true)?, 1))
                    }
                    ConstKind::Rec { .. } => self.stuck_recursor(tc, w, head, &info),
                    _ => match Self::primitive_application(tc, w) {
                        Some(Primitive::Succ { head, v }) => {
                            let m = tc.whnf(v)?;
                            if Self::literal_ext(tc, m) {
                                return Self::unsupported("reduce_nat evaluates this successor");
                            }
                            let (m, reduction) = self.reduce_operand(tc, v, m)?;
                            let (rank, neutral) = self.stuck(tc, m)?;
                            let mut premises = vec![(1, rank)];
                            self.optional_red(v, m, reduction, 0, &mut premises)?;
                            let fields = [
                                ("w", w as u64),
                                ("head", head as u64),
                                ("v", v as u64),
                                ("m", m as u64),
                                ("c", c as u64),
                                ("m_neutral", neutral),
                            ];
                            Ok((self.push(tc, "stuck-succ", &fields, &premises, true)?, 0))
                        }
                        _ => Self::unsupported("no stuck rule for this constant head"),
                    },
                }
            }
            _ => Self::unsupported("no stuck rule for this head"),
        }
    }

    /// The kernel's `whnf` of a major premise or projection subject, certified neutral.
    fn neutral_reduct(&mut self, tc: &mut TypeChecker<'_>, x: E) -> R<(E, u64, Option<u64>)> {
        let m = tc.whnf(x)?;
        let (m, reduction) = self.reduce_operand(tc, x, m)?;
        let (rank, neutral) = self.stuck(tc, m)?;
        if neutral != 1 {
            return Self::unsupported("major premise reduces to a constructor");
        }
        Ok((m, rank, reduction))
    }

    fn stuck_recursor(
        &mut self,
        tc: &mut TypeChecker<'_>,
        w: E,
        head: E,
        info: &crate::env::ConstInfo,
    ) -> R<(u64, u64)> {
        let ConstKind::Rec {
            num_params,
            num_motives,
            num_minors,
            num_indices,
            ..
        } = info.kind
        else {
            unreachable!()
        };
        let ExprNode::Const(rec, us) = tc.env.store.node(head) else {
            unreachable!()
        };
        self.require_public_slot(rec)?;
        let prefix_count = (num_params + num_motives + num_minors) as usize;
        let major_pos = prefix_count + num_indices as usize;
        let args = tc.env.store.app_args(w);
        let Some(&major) = args.get(major_pos) else {
            return Self::unsupported("recursor is missing its major premise");
        };
        let (m, stuck_rank, reduction) = self.neutral_reduct(tc, major)?;
        let (ty, ty_rank) = self.infer(tc, major, true)?;
        let (family, family_reduction) = self.reduce(tc, ty, true)?;
        let family_head = tc.env.store.app_fn(family);
        let ExprNode::Const(ind, ls) = tc.env.store.node(family_head) else {
            return Self::unsupported("major premise type has no inductive head");
        };
        let ind_info = tc
            .env
            .get(ind)
            .cloned()
            .ok_or_else(|| KernelError::operational("unknown inductive".into()))?;
        let ConstKind::Induct {
            num_params: np,
            num_indices: ni,
            ref ctors,
            is_rec,
            ..
        } = ind_info.kind
        else {
            return Self::unsupported("major premise type is not an inductive");
        };
        // Two constructors or more: neither the K rule nor structure eta applies.
        if ctors.len() < 2 {
            return Self::unsupported("major inductive has fewer than two constructors");
        }
        self.require_public_slot(ind)?;
        let ind_rank = self.constant_fact_rank(&ind_info)?;
        let rec_rank = self.constant_fact_rank(info)?;
        let (_, family_args) = self.record_spine(tc, family)?;
        let (_, args_id) = self.record_spine(tc, w)?;
        let before = self.concat_with(
            Some(tc),
            &args[..prefix_count],
            &args[prefix_count..major_pos],
        )?;
        let through = self.expression_snoc(before, major);
        self.concat_with(Some(tc), &args[..=major_pos], &args[major_pos + 1..])?;
        let prefix = self.expression_array(&args[..prefix_count]);
        let indices = self.expression_array(&args[prefix_count..major_pos]);
        let tail = self.expression_array(&args[major_pos + 1..]);
        let rec_levels = tc.env.store.llist(us).to_vec();
        let family_levels = tc.env.store.llist(ls).to_vec();
        let us = self.level_array(&rec_levels);
        let ls = self.level_array(&family_levels);
        let mut premises = vec![(0, rec_rank), (2, stuck_rank), (3, ty_rank), (5, ind_rank)];
        self.optional_red(major, m, reduction, 1, &mut premises)?;
        self.optional_red(ty, family, family_reduction, 4, &mut premises)?;
        let fields = [
            ("w", w as u64),
            ("head", head as u64),
            ("args", args_id),
            ("r", rec as u64),
            ("us", us),
            ("prefix", prefix),
            ("indices", indices),
            ("before_major", before),
            ("through_major", through),
            ("tail", tail),
            ("major", major as u64),
            ("m", m as u64),
            ("major_type", ty as u64),
            ("family", family as u64),
            ("family_head", family_head as u64),
            ("family_args", family_args),
            ("I", ind as u64),
            ("ls", ls),
            ("np", u64::from(np)),
            ("ni", u64::from(ni)),
            ("nc", ctors.len() as u64),
            ("recursive", u64::from(is_rec)),
        ];
        Ok((self.push(tc, "stuck-rec", &fields, &premises, true)?, 1))
    }

    /// `NatSafe(e, w)` for a primitive application `e`: an evaluation or unfolding of it, or a
    /// stuck `Nat.succ` application with its argument as the witness.
    pub(super) fn nat_safe(&mut self, tc: &mut TypeChecker<'_>, e: E) -> R<(E, u64)> {
        let (rule, w, head, premise) = match Self::primitive_application(tc, e) {
            Some(Primitive::Binary { .. }) => {
                let (w, rank) = self.delta_nat(tc, e)?;
                ("nat-safe-red", w, None, rank)
            }
            Some(Primitive::Succ { head, v }) => match self.try_literal_successor(tc, e)? {
                Some((w, rank)) => ("nat-safe-red", w, None, rank),
                None => {
                    let (rank, _) = self.stuck(tc, e)?;
                    ("nat-safe-stuck", v, Some(head), rank)
                }
            },
            None => return Self::unsupported("not a primitive application"),
        };
        let mut fields = vec![("e", e as u64), ("w", w as u64)];
        if let Some(head) = head {
            fields.push(("head", head as u64));
        }
        Ok((w, self.push(tc, rule, &fields, &[(0, premise)], true)?))
    }

    /// `defeq-app`, or `defeq-app-nat` with evaluation evidence for each primitive subject
    /// unless both are `Nat.succ` applications (`is_def_eq_offset`).
    pub(super) fn push_congruence(
        &mut self,
        tc: &mut TypeChecker<'_>,
        [a, b, f, x, g, y]: [E; 6],
        mut premises: Vec<(usize, u64)>,
    ) -> R<u64> {
        let mut fields = vec![
            ("a", a as u64),
            ("b", b as u64),
            ("f", f as u64),
            ("x", x as u64),
            ("g", g as u64),
            ("y", y as u64),
        ];
        let kinds = [a, b].map(|e| Self::primitive_application(tc, e));
        let offset = kinds
            .iter()
            .all(|k| matches!(k, Some(Primitive::Succ { .. })));
        let rule = if offset || kinds.iter().all(Option::is_none) {
            "defeq-app"
        } else {
            for ((subject, kind), (field, index)) in [a, b]
                .into_iter()
                .zip(kinds)
                .zip([("a_safe", 2), ("b_safe", 3)])
            {
                let safe = if kind.is_some() {
                    let (w, rank) = self.nat_safe(tc, subject)?;
                    premises.push((index, rank));
                    w
                } else {
                    subject
                };
                fields.push((field, safe as u64));
            }
            "defeq-app-nat"
        };
        self.push(tc, rule, &fields, &premises, true)
    }

    /// `defeq-red`, or `defeq-red-nat` when the unreduced side `b` is a primitive application
    /// that `is_def_eq_offset` does not compare with a positive literal `a`.
    pub(super) fn reduction_rule(
        &mut self,
        tc: &mut TypeChecker<'_>,
        a: E,
        b: E,
        fields: &mut Vec<(&'static str, u64)>,
        premises: &mut Vec<(usize, u64)>,
    ) -> R<&'static str> {
        let positive = matches!(
            tc.env.store.node(a),
            ExprNode::NatLit(i) if tc.env.store.nats[i as usize].bits() > 0
        );
        match Self::primitive_application(tc, b) {
            None => Ok("defeq-red"),
            Some(Primitive::Succ { .. }) if positive => Ok("defeq-red"),
            Some(_) => {
                let (w, rank) = self.nat_safe(tc, b)?;
                fields.push(("b_safe", w as u64));
                premises.push((2, rank));
                Ok("defeq-red-nat")
            }
        }
    }
}
