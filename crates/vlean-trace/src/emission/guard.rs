//! Evidence for the kernel's evaluation guards and for the order in which it reduces before it
//! compares (`docs/rules.md` section 7.4): where the pinned kernel's `reduce_nat` returns no
//! result (`Stuck`, `red-delta-nat-*`), where `whnf_core` leaves a compared term unchanged
//! (`Shape`, `Normal`), and the strict flag of a `DefEq` row.
use super::*;
use crate::env::{ConstKind, QuotKind};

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
        let (info, value, q) = self.primitive_definition(tc, c)?;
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

    /// The definition of a pinned binary primitive, its value and its constant-fact rank.
    fn primitive_definition(
        &mut self,
        tc: &mut TypeChecker<'_>,
        c: N,
    ) -> R<(crate::env::ConstInfo, E, u64)> {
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
        Ok((info, value, q))
    }

    /// `Stuck(w, n)`: the kernel's `whnf(w)` is `w`, not a literal or `Nat.zero`. Returns the
    /// rank and `n` (1 when `w` is not a constructor application).
    pub(super) fn stuck(&mut self, tc: &mut TypeChecker<'_>, w: E) -> R<(u64, u64)> {
        // Different projections can revisit the same long chain of neutral
        // subjects. Reuse its completed provider in this scope. The operation
        // memo rolls back with the rows of a failed alternative.
        let key = self.key("stuck", &[], [w as u64]);
        if let Some(&packed) = self.memo.get(&key) {
            return Ok((packed >> 1, packed & 1));
        }
        let (rank, neutral) = self.stuck_uncached(tc, w)?;
        debug_assert!(neutral <= 1);
        if let Some(bits) = rank.checked_mul(2) {
            self.memo_insert(key, bits | neutral);
        }
        Ok((rank, neutral))
    }

    fn stuck_uncached(&mut self, tc: &mut TypeChecker<'_>, w: E) -> R<(u64, u64)> {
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
                    ConstKind::Rec { .. } => {
                        match self.alternative(|r| r.stuck_recursor(tc, w, head, &info))? {
                            Some(result) => Ok(result),
                            None => self.stuck_opaque(tc, w, &info),
                        }
                    }
                    ConstKind::Quot(QuotKind::Lift | QuotKind::Ind) => {
                        self.stuck_quotient(tc, w, head, &info)
                    }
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

    /// `Quot.lift` with its sixth argument, or `Quot.ind` with its fifth, whose `whnf` is not a
    /// `Quot.mk` application.
    fn stuck_quotient(
        &mut self,
        tc: &mut TypeChecker<'_>,
        w: E,
        head: E,
        info: &crate::env::ConstInfo,
    ) -> R<(u64, u64)> {
        let ExprNode::Const(c, us) = tc.env.store.node(head) else {
            unreachable!()
        };
        let position = if info.kind == ConstKind::Quot(QuotKind::Lift) {
            5
        } else {
            4
        };
        let args = tc.env.store.app_args(w);
        let Some(&major) = args.get(position) else {
            return Self::unsupported("quotient eliminator is missing its major premise");
        };
        let m = tc.whnf(major)?;
        let (m, reduction) = self.reduce_operand(tc, major, m)?;
        let (rank, neutral) = self.stuck(tc, m)?;
        let (_, args_id) = self.record_spine(tc, w)?;
        let prefix = self.expression_array(&args[..position]);
        let through = self.expression_snoc(prefix, major);
        self.concat_with(Some(tc), &args[..=position], &args[position + 1..])?;
        let tail = self.expression_array(&args[position + 1..]);
        let levels = tc.env.store.llist(us).to_vec();
        let us = self.level_array(&levels);
        let mut premises = vec![(1, rank)];
        self.optional_red(major, m, reduction, 0, &mut premises)?;
        let fields = [
            ("w", w as u64),
            ("head", head as u64),
            ("args", args_id),
            ("c", c as u64),
            ("us", us),
            ("prefix", prefix),
            ("through_major", through),
            ("tail", tail),
            ("major", major as u64),
            ("m", m as u64),
            ("n", neutral),
        ];
        Ok((self.push(tc, "stuck-quot", &fields, &premises, true)?, 1))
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
        self.require_public_slot(ind)?;
        let ind_rank = self.constant_fact_rank(&ind_info)?;
        let rec_rank = self.constant_fact_rank(info)?;
        let mut premises = vec![(0, rec_rank), (2, stuck_rank), (3, ty_rank), (5, ind_rank)];
        let mut extra: Vec<(&'static str, u64)> = Vec::new();
        // Not exactly one constructor: neither the K rule nor structure eta applies. One
        // constructor with a field is not K-like; structure eta then needs an unindexed,
        // nonrecursive inductive outside `Prop`.
        let rule = if ctors.len() == 1 {
            let ctor = ctors[0];
            self.require_public_slot(ctor)?;
            let ctor_info = tc
                .env
                .get(ctor)
                .cloned()
                .ok_or_else(|| KernelError::operational("unknown constructor".into()))?;
            let ConstKind::Ctor { num_fields, .. } = ctor_info.kind else {
                return Self::unsupported("first constructor is not a constructor");
            };
            if num_fields == 0 {
                return Self::unsupported("a recursor of a fieldless constructor can be K-like");
            }
            premises.push((6, self.constant_fact_rank(&ctor_info)?));
            let structure = ni == 0 && !is_rec;
            let (sort, sort_l, l) = if structure {
                let (sort, sort_rank) = self.infer(tc, family, true)?;
                let (sort_l, red) = self.reduce(tc, sort, true)?;
                let ExprNode::Sort(l) = tc.env.store.node(sort_l) else {
                    return Self::unsupported("major type is not a type");
                };
                // Literal zero suffices for the kernel's normalized `is_prop` test.
                if l != crate::level::ZERO {
                    return Self::unsupported("structure eta expands the major premise");
                }
                premises.push((7, sort_rank));
                self.optional_red(sort, sort_l, red, 8, &mut premises)?;
                (sort, sort_l, l)
            } else {
                (family, family, crate::level::ZERO)
            };
            extra.extend([
                ("k", ctor as u64),
                ("nf", u64::from(num_fields)),
                ("structure", u64::from(structure)),
                ("S", sort as u64),
                ("sort_l", sort_l as u64),
                ("l", l as u64),
            ]);
            "stuck-rec-one"
        } else {
            "stuck-rec"
        };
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
        self.optional_red(major, m, reduction, 1, &mut premises)?;
        self.optional_red(ty, family, family_reduction, 4, &mut premises)?;
        let mut fields = vec![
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
        fields.extend(extra);
        Ok((self.push(tc, rule, &fields, &premises, true)?, 1))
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

    /// Emit `Shape(e)` if `e`'s head leaves it unchanged under `whnf_core` and `e` is not a
    /// primitive application. Returns whether it holds.
    pub(super) fn shape(&mut self, tc: &mut TypeChecker<'_>, e: E) -> R<bool> {
        let head = tc.env.store.app_fn(e);
        let nargs = tc.env.store.app_num_args(e);
        let (rule, constant) = match tc.env.store.node(head) {
            ExprNode::Const(c, us) => {
                let normal = match tc.env.get(c).map(|info| &info.kind) {
                    Some(
                        ConstKind::Rec { .. } | ConstKind::Quot(QuotKind::Lift | QuotKind::Ind),
                    ) => false,
                    Some(_) => true,
                    None => return Err(KernelError::operational("unknown constant".into())),
                };
                let primitive = (tc.env.prims.nat_ops.contains_key(&c) && nargs == 2)
                    || (Some(c) == tc.env.prims.nat_succ && nargs == 1);
                if !normal || primitive {
                    return Ok(false);
                }
                let levels = tc.env.store.llist(us).to_vec();
                ("shape-const", Some((c, self.level_array(&levels))))
            }
            ExprNode::FVar(_) if !tc.is_let_fvar(head) => ("shape-other", None),
            ExprNode::Sort(_) | ExprNode::Pi(..) | ExprNode::NatLit(_) | ExprNode::StrLit(_) => {
                ("shape-other", None)
            }
            ExprNode::Lam(..) if nargs == 0 => ("shape-other", None),
            _ => return Ok(false),
        };
        let (_, args) = self.record_spine(tc, e)?;
        let mut fields = vec![("e", e as u64), ("head", head as u64), ("args", args)];
        if let Some((c, us)) = constant {
            fields.extend([("c", c as u64), ("us", us)]);
        }
        self.structural_once(Some(tc), rule, &fields)?;
        Ok(true)
    }

    /// `Normal(e, l)`: the kernel's `whnf_core(e)` with `cheap_proj = (l = 1)` returns `e`.
    pub(super) fn normal(&mut self, tc: &mut TypeChecker<'_>, e: E, l: u64) -> R<u64> {
        let key = self.key("normal", &[], [e as u64, l]);
        if let Some(&rank) = self.memo.get(&key) {
            return Ok(rank);
        }
        let rank = self.atomic(|r| r.normal_uncached(tc, e, l))?;
        self.memo_insert(key, rank);
        Ok(rank)
    }

    fn normal_uncached(&mut self, tc: &mut TypeChecker<'_>, e: E, l: u64) -> R<u64> {
        let base = [("e", e as u64), ("l", l)];
        if self.shape(tc, e)? {
            return self.push(tc, "normal-shape", &base, &[], true);
        }
        let head = tc.env.store.app_fn(e);
        let nargs = tc.env.store.app_num_args(e);
        match tc.env.store.node(head) {
            ExprNode::Const(c, us) => {
                let info = tc
                    .env
                    .get(c)
                    .cloned()
                    .ok_or_else(|| KernelError::operational("unknown constant".into()))?;
                let partial = match info.kind {
                    ConstKind::Rec {
                        num_params,
                        num_motives,
                        num_minors,
                        num_indices,
                        ..
                    } => {
                        let prefix = u64::from(num_params + num_motives + num_minors);
                        let indices = u64::from(num_indices);
                        (nargs as u64 <= prefix + indices).then_some(Some((prefix, indices)))
                    }
                    ConstKind::Quot(QuotKind::Lift) => (nargs <= 5).then_some(None),
                    ConstKind::Quot(QuotKind::Ind) => (nargs <= 4).then_some(None),
                    _ => None,
                };
                if let Some(data) = partial {
                    let (_, args) = self.record_spine(tc, e)?;
                    let levels = tc.env.store.llist(us).to_vec();
                    let us = self.level_array(&levels);
                    let mut fields = base.to_vec();
                    fields.extend([
                        ("head", head as u64),
                        ("args", args),
                        ("c", c as u64),
                        ("us", us),
                    ]);
                    return match data {
                        Some((prefix, indices)) => {
                            self.require_public_slot(c)?;
                            fields.extend([("np", prefix), ("ni", indices)]);
                            let q = self.constant_fact_rank(&info)?;
                            self.push(tc, "normal-partial-rec", &fields, &[(0, q)], true)
                        }
                        None => self.push(tc, "normal-partial-quot", &fields, &[], true),
                    };
                }
            }
            ExprNode::Proj(s, i, x) if l == 1 => {
                if let Some(rank) = self.alternative(|r| r.normal_projection(tc, e, s, i, x))? {
                    return Ok(rank);
                }
            }
            _ => (),
        }
        let (rank, n) = self.stuck(tc, e)?;
        self.push(
            tc,
            "normal-stuck",
            &[("e", e as u64), ("l", l), ("n", n)],
            &[(0, rank)],
            true,
        )
    }

    /// `stuck-rec-opaque`: a recursor application whose major premise K reduces to a stuck
    /// term, for a K-like recursor, or to a theorem application. The kernel's `whnf` leaves it
    /// unchanged when its `to_cnstr_when_K` comparison fails and its `whnf` of the theorem
    /// application is stuck, neither of which K mirrors.
    fn stuck_opaque(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        info: &crate::env::ConstInfo,
    ) -> R<(u64, u64)> {
        let head = tc.env.store.app_fn(e);
        let ExprNode::Const(rec, us) = tc.env.store.node(head) else {
            unreachable!()
        };
        let ConstKind::Rec {
            num_params,
            num_motives,
            num_minors,
            num_indices,
            k,
            ..
        } = info.kind
        else {
            unreachable!()
        };
        self.require_public_slot(rec)?;
        if tc.whnf_core(e, false, true)? != e {
            return Self::unsupported("recursor application reduces");
        }
        let prefix_count = (num_params + num_motives + num_minors) as usize;
        let major_pos = prefix_count + num_indices as usize;
        let args = tc.env.store.app_args(e);
        let Some(&major) = args.get(major_pos) else {
            return Self::unsupported("recursor is missing its major premise");
        };
        let whnf = tc.whnf(major)?;
        let (m, reduction) = self.reduce_operand(tc, major, whnf)?;
        let m_head = tc.env.store.app_fn(m);
        let theorem = matches!(tc.env.store.node(m_head), ExprNode::Const(c, _)
            if matches!(tc.env.get(c).map(|i| &i.kind), Some(ConstKind::Thm { .. })));
        if !k && !theorem {
            return Self::unsupported("recursor major is not stuck");
        }
        let mut premises = vec![(0, self.constant_fact_rank(info)?)];
        self.optional_red(major, m, reduction, 1, &mut premises)?;
        if !theorem {
            let (rank, neutral) = self.stuck(tc, m)?;
            if neutral != 1 {
                return Self::unsupported("major premise reduces to a constructor");
            }
            premises.push((2, rank));
        }
        if k {
            premises.push((3, self.constant_fact_rank(info)?));
        }
        let (_, args_id) = self.record_spine(tc, e)?;
        let (_, m_args) = self.record_spine(tc, m)?;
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
        let levels = tc.env.store.llist(us).to_vec();
        let us = self.level_array(&levels);
        let fields = [
            ("w", e as u64),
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
            ("m_head", m_head as u64),
            ("m_args", m_args),
            ("np", u64::from(num_params)),
            ("k", u64::from(k)),
            ("thm", u64::from(theorem)),
            ("m_stuck", u64::from(!theorem)),
        ];
        Ok((
            self.push(tc, "stuck-rec-opaque", &fields, &premises, true)?,
            1,
        ))
    }

    /// A projection whose projected term is normal and not a constructor application or a
    /// string literal: `reduce_proj` with `cheap_proj = true` finds nothing.
    fn normal_projection(&mut self, tc: &mut TypeChecker<'_>, e: E, s: N, i: u32, x: E) -> R<u64> {
        let x_head = tc.env.store.app_fn(x);
        let constructor = match tc.env.store.node(x_head) {
            ExprNode::StrLit(_) => true,
            ExprNode::Const(c, _) => matches!(
                tc.env.get(c).map(|info| &info.kind),
                Some(ConstKind::Ctor { .. })
            ),
            _ => false,
        };
        if constructor {
            return Self::unsupported("projection of a constructor application reduces");
        }
        let rank = self.normal(tc, x, 1)?;
        let head = tc.env.store.app_fn(e);
        let (_, args) = self.record_spine(tc, e)?;
        let (_, x_args) = self.record_spine(tc, x)?;
        self.push(
            tc,
            "normal-proj",
            &[
                ("e", e as u64),
                ("l", 1),
                ("head", head as u64),
                ("args", args),
                ("s", s as u64),
                ("i", u64::from(i)),
                ("x", x as u64),
                ("x_head", x_head as u64),
                ("x_args", x_args),
            ],
            &[(0, rank)],
            true,
        )
    }

    /// The kernel's full `whnf_core(b)` as K derives it: `b` when it is a primitive
    /// application or has `Normal(b, 2)`, else K's reduction of it, whose result `try_unfold_proj_app`
    /// continues with.
    fn full_side(&mut self, tc: &mut TypeChecker<'_>, b: E) -> R<(E, Option<u64>)> {
        if Self::primitive_application(tc, b).is_some()
            || self.alternative(|r| r.normal(tc, b, 2))?.is_some()
        {
            return Ok((b, None));
        }
        let (full, red) = self.reduce_mode(tc, b, Reduction::FULL_PROJ, &mut Refusal::Other)?;
        if full == b {
            return Self::unsupported("compared term is not normal under whnf_core");
        }
        Ok((full, red))
    }

    /// `defeq-app`, or `defeq-app-ev` with `Normal` evidence for each subject that is not a
    /// primitive application and `NatSafe` for each one that is, where `lazy_delta_reduction`
    /// evaluates it: no free variable in the pair or eager mode, unless both are `Nat.succ`
    /// applications (`is_def_eq_offset`).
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
        let equalities = [(0, f, g), (1, x, y)];
        let kinds = [a, b].map(|e| Self::primitive_application(tc, e));
        if kinds.iter().all(Option::is_none) && self.shape(tc, a)? && self.shape(tc, b)? {
            return self.push_defeq(
                tc,
                "defeq-app",
                (a, b),
                fields,
                &premises,
                &equalities,
                false,
            );
        }
        let offset = kinds
            .iter()
            .all(|k| matches!(k, Some(Primitive::Succ { .. })));
        let evaluates = tc.eager() || !(tc.env.store.has_fvar(a) || tc.env.store.has_fvar(b));
        let mut exempt = false;
        for ((subject, kind), (safe, normal, index)) in [a, b]
            .into_iter()
            .zip(kinds)
            .zip([("a_safe", "a_normal", 2), ("b_safe", "b_normal", 3)])
        {
            let mut witness = subject;
            if kind.is_some() && !offset {
                if evaluates {
                    let (w, rank) = self.nat_safe(tc, subject)?;
                    premises.push((index, rank));
                    witness = w;
                } else {
                    exempt = true;
                }
            }
            if kind.is_none() {
                premises.push((index + 2, self.normal(tc, subject, 2)?));
            }
            fields.extend([(safe, witness as u64), (normal, u64::from(kind.is_none()))]);
        }
        self.push_defeq(
            tc,
            "defeq-app-ev",
            (a, b),
            fields,
            &premises,
            &equalities,
            exempt,
        )
    }

    /// `defeq-red` for `Red(a, a')` and `DefEq(a', b)` (omitted for `a' = b`). Where the
    /// derivation ends, the kernel has `b` after `whnf_core`: `Shape(b)`, or `defeq-red-ev`
    /// with `Normal(b, 2)`, or for a primitive application `b` with `NatSafe(b)` unless the
    /// pair has a free variable outside eager mode (in `b`, or in `a` with `Normal(a, 1)`) or
    /// `is_def_eq_offset` decides.
    pub(super) fn push_reduction(
        &mut self,
        tc: &mut TypeChecker<'_>,
        (a, b, a_prime): (E, E, E),
        reduction: u64,
        inner: Option<u64>,
    ) -> R<u64> {
        let mut premises = vec![(0, reduction)];
        premises.extend(inner.map(|rank| (1, rank)));
        let mut fields = vec![
            ("a", a as u64),
            ("b", b as u64),
            ("a_prime", a_prime as u64),
        ];
        let equalities = [(1, a_prime, b)];
        let end = a_prime == b;
        if !end || self.shape(tc, b)? {
            return self.push_defeq(
                tc,
                "defeq-red",
                (a, b),
                fields,
                &premises,
                &equalities,
                false,
            );
        }
        let positive = matches!(
            tc.env.store.node(a),
            ExprNode::NatLit(i) if tc.env.store.nats[i as usize].bits() > 0
        );
        let (mut safe, mut exempt) = (b, false);
        let mut proof = vec![
            ("proof", 0),
            ("P", b as u64),
            ("S", b as u64),
            ("sort_l", b as u64),
        ];
        let mut level = crate::level::ZERO;
        let mut full = b;
        let mut kind = None;
        match self.alternative(|r| r.full_side(tc, b))? {
            Some((reduct, red)) => {
                self.optional_red(b, reduct, red, 8, &mut premises)?;
                full = reduct;
                kind = Self::primitive_application(tc, full);
                match kind {
                    None => premises.push((3, self.normal(tc, full, 2)?)),
                    Some(Primitive::Succ { .. }) if positive => (),
                    // Outside eager mode lazy delta skips `reduce_nat` while `b_full` has a
                    // free variable. One of `a` exempts nothing: unfolding can drop it.
                    Some(_) if !tc.eager() && tc.env.store.has_fvar(full) => exempt = true,
                    Some(_) => {
                        let (w, rank) = self.nat_safe(tc, full)?;
                        premises.push((2, rank));
                        safe = w;
                    }
                }
            }
            None => {
                // A proof is decided by proof irrelevance before lazy delta.
                let (ty, ty_rank) = self.infer(tc, b, true)?;
                let (sort, sort_rank) = self.infer(tc, ty, true)?;
                let (sort_l, red) = self.reduce(tc, sort, true)?;
                let ExprNode::Sort(l) = tc.env.store.node(sort_l) else {
                    return Self::unsupported("compared term has no type");
                };
                // Literal zero suffices for the kernel's normalized `is_prop` test.
                if l != crate::level::ZERO {
                    return Self::unsupported("compared term is not normal and not a proof");
                }
                premises.extend([(4, self.normal(tc, b, 1)?), (5, ty_rank), (6, sort_rank)]);
                self.optional_red(sort, sort_l, red, 7, &mut premises)?;
                proof = vec![
                    ("proof", 1),
                    ("P", ty as u64),
                    ("S", sort as u64),
                    ("sort_l", sort_l as u64),
                ];
                level = l;
            }
        }
        let b_normal = kind.is_none() && proof[0].1 == 0;
        // `NatSafe(b_full, b_safe)` is omitted exactly when the two are equal.
        let safe = if safe == b { full } else { safe };
        fields.extend([
            ("b_safe", safe as u64),
            ("b_normal", u64::from(b_normal)),
            ("b_full", full as u64),
            ("l", level as u64),
        ]);
        fields.extend(proof);
        self.push_defeq(
            tc,
            "defeq-red-ev",
            (a, b),
            fields,
            &premises,
            &equalities,
            exempt,
        )
    }

    /// `defeq-delta-nat`: unfold the binary primitive at the head of `a` where the kernel's
    /// lazy delta unfolds it without evaluating: applied to two arguments in an open
    /// comparison outside eager mode, or to fewer. Returns `None` where it does not apply.
    pub(super) fn open_unfold(&mut self, tc: &mut TypeChecker<'_>, a: E, b: E) -> R<Option<u64>> {
        let op = tc.env.store.app_fn(a);
        let ExprNode::Const(c, us) = tc.env.store.node(op) else {
            return Ok(None);
        };
        let args = tc.env.store.app_args(a);
        if !tc.env.prims.nat_ops.contains_key(&c)
            || !tc.env.store.llist(us).is_empty()
            || args.len() > 2
        {
            return Ok(None);
        }
        // The kernel's pair is `a` and the full `whnf_core` of `b`.
        let port = tc.whnf_core(b, false, false)?;
        let closed = !(tc.env.store.has_fvar(a) || tc.env.store.has_fvar(port));
        if args.len() == 2 && (closed || tc.eager()) {
            return Ok(None);
        }
        let (info, value, q) = self.primitive_definition(tc, c)?;
        let unfolded = self.apps(tc, value, &args)?;
        if self.apps(tc, op, &args)? != a {
            return Err(KernelError::operational("primitive spine rebuild".into()));
        }
        let args_id = self.expression_array(&args);
        let mut premises = vec![(0, q), (1, q)];
        if unfolded != b {
            premises.push((2, self.defeq(tc, unfolded, b)?));
        }
        let (full, red) = self.full_side(tc, b)?;
        self.optional_red(b, full, red, 5, &mut premises)?;
        let closed = !(tc.env.store.has_fvar(a) || tc.env.store.has_fvar(full));
        if args.len() == 2 && (closed || tc.eager()) {
            return Self::unsupported("lazy delta evaluates this primitive application");
        }
        let kind = Self::primitive_application(tc, full);
        let mut safe = full;
        if kind.is_some() && (closed || tc.eager()) {
            let (w, rank) = self.nat_safe(tc, full)?;
            premises.push((3, rank));
            safe = w;
        }
        if kind.is_none() {
            premises.push((4, self.normal(tc, full, 2)?));
        }
        let fields = vec![
            ("a", a as u64),
            ("b", b as u64),
            ("a_prime", unfolded as u64),
            ("op", op as u64),
            ("c", c as u64),
            ("t", info.ty as u64),
            ("v", value as u64),
            ("args", args_id),
            ("b_safe", safe as u64),
            ("b_normal", u64::from(kind.is_none())),
            ("b_full", full as u64),
        ];
        let lparams = info.lparams.clone();
        self.push_defeq_scoped(
            tc,
            "defeq-delta-nat",
            (a, b),
            fields,
            &premises,
            &[(2, unfolded, b)],
            args.len() == 2,
            Some(&lparams),
        )
        .map(Some)
    }

    /// `check-app-open` takes an argument that is not `eagerReduce _ _`.
    pub(super) fn open_argument(&mut self, tc: &mut TypeChecker<'_>, a: E) -> R<()> {
        if tc.is_eager_reduce(a) {
            return Err(KernelError::operational(
                "an eagerReduce argument needs an eager comparison".into(),
            ));
        }
        Ok(())
    }
}
