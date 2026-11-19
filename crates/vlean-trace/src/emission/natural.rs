use super::*;

impl Recording {
    pub(super) fn expand_nat_literal(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
    ) -> R<(E, Option<u64>)> {
        let out = tc.nat_lit_to_constructor(e)?;
        let head = tc.env.store.app_fn(out);
        let ExprNode::Const(c, _) = tc.env.store.node(head) else {
            unreachable!()
        };
        let info = tc
            .env
            .get(c)
            .ok_or_else(|| KernelError::not_applicable("missing Nat constructor"))?;
        let rank = self.constant_fact_rank(info)?;
        let mut fields = vec![
            ("e", e as u64),
            ("e_prime", out as u64),
            ("t", info.ty as u64),
            ("c", c as u64),
        ];
        let rule = if let ExprNode::App(_, pred) = tc.env.store.node(out) {
            let one = tc.env.store.nat_lit(1u32.into());
            let literals = [pred, one, e].map(|lit| {
                let ExprNode::NatLit(digits) = tc.env.store.node(lit) else {
                    unreachable!()
                };
                (lit, digits)
            });
            self.record_addition_digits(tc, literals)?;
            fields.extend([
                ("head", head as u64),
                ("pred", pred as u64),
                ("one", one as u64),
            ]);
            "red-nat-succ"
        } else {
            "red-nat-zero"
        };
        Ok((out, Some(self.push(rule, &fields, &[(0, rank)], true)?)))
    }

    pub(super) fn try_literal_successor(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
    ) -> R<Option<(E, u64)>> {
        let ExprNode::App(head, a) = tc.env.store.node(e) else {
            return Ok(None);
        };
        let ExprNode::Const(c, us) = tc.env.store.node(head) else {
            return Ok(None);
        };
        if Some(c) != tc.env.prims.nat_succ || !tc.env.store.llist(us).is_empty() {
            return Ok(None);
        }
        self.alternative(|r| {
            let pred = tc.whnf(a)?;
            let pred = match tc.env.store.node(pred) {
                ExprNode::NatLit(_) => pred,
                ExprNode::Const(z, us)
                    if Some(z) == tc.env.prims.nat_zero && tc.env.store.llist(us).is_empty() =>
                {
                    tc.env.store.nat_lit(0u32.into())
                }
                _ => return Self::unsupported("successor needs a literal operand"),
            };
            let out = tc.whnf(e)?;
            let one = tc.env.store.nat_lit(1u32.into());
            let literals = [pred, one, out].map(|lit| match tc.env.store.node(lit) {
                ExprNode::NatLit(i) => Ok((lit, i)),
                _ => Self::unsupported("successor did not normalize to a literal"),
            });
            let [x, y, z] = literals;
            r.record_addition_digits(tc, [x?, y?, z?])?;
            let info = tc
                .env
                .get(c)
                .ok_or_else(|| KernelError::not_applicable("missing Nat.succ"))?;
            let fields = [
                ("e", e as u64),
                ("e_prime", out as u64),
                ("a", a as u64),
                ("head", head as u64),
                ("pred", pred as u64),
                ("one", one as u64),
                ("c", c as u64),
                ("t", info.ty as u64),
            ];
            let mut premises = vec![(0, r.constant_fact_rank(info)?)];
            r.optional_eq(tc, a, pred, 1, &mut premises)?;
            Ok((out, r.push("red-nat-succ-lit", &fields, &premises, true)?))
        })
    }

    pub(super) fn try_nat_operation(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
    ) -> R<Option<(E, u64)>> {
        let ExprNode::App(f, b) = tc.env.store.node(e) else {
            return Ok(None);
        };
        let ExprNode::App(op, a) = tc.env.store.node(f) else {
            return Ok(None);
        };
        let ExprNode::Const(id, levels) = tc.env.store.node(op) else {
            return Ok(None);
        };
        if !tc.env.store.llist(levels).is_empty() {
            return Ok(None);
        }
        if tc.env.prims.nat_ops.get(&id) == Some(&"ble") {
            return self.alternative(|r| {
                let left = tc.whnf(a)?;
                let right = tc.whnf(b)?;
                let (ExprNode::NatLit(m), ExprNode::NatLit(n)) =
                    (tc.env.store.node(left), tc.env.store.node(right))
                else {
                    return Self::unsupported("Nat.ble needs literal operands");
                };
                let (x, y) = (
                    &tc.env.store.nats[m as usize],
                    &tc.env.store.nats[n as usize],
                );
                let value = x <= y;
                let gap = if value { y - x } else { x - y };
                let gap = tc.env.store.nat_lit(gap);
                let ExprNode::NatLit(k) = tc.env.store.node(gap) else {
                    unreachable!()
                };
                let (small, large) = if value {
                    ((left, m), (right, n))
                } else {
                    ((right, n), (left, m))
                };
                r.record_addition_digits(tc, [small, (gap, k), large])?;
                let result_slot = (if value {
                    tc.env.prims.bool_true
                } else {
                    tc.env.prims.bool_false
                })
                .ok_or_else(|| KernelError::not_applicable("missing Bool constructor"))?;
                let out = tc.env.store.cnst(result_slot, &[]);
                let info = tc
                    .env
                    .get(id)
                    .ok_or_else(|| KernelError::not_applicable("missing Nat.ble"))?;
                let result = tc
                    .env
                    .get(result_slot)
                    .ok_or_else(|| KernelError::not_applicable("missing Bool constructor"))?;
                let fields = [
                    ("e", e as u64),
                    ("e_prime", out as u64),
                    ("f", f as u64),
                    ("op", op as u64),
                    ("c", id as u64),
                    ("t", info.ty as u64),
                    ("result_slot", result_slot as u64),
                    ("result_type", result.ty as u64),
                    ("a", a as u64),
                    ("b", b as u64),
                    ("A", left as u64),
                    ("B", right as u64),
                    ("gap", gap as u64),
                ];
                let mut premises = vec![
                    (2, r.constant_fact_rank(info)?),
                    (3, r.constant_fact_rank(result)?),
                ];
                r.optional_eq(tc, a, left, 0, &mut premises)?;
                r.optional_eq(tc, b, right, 1, &mut premises)?;
                let rule = if value {
                    "red-nat-ble-true"
                } else {
                    "red-nat-ble-false"
                };
                Ok((out, r.push(rule, &fields, &premises, true)?))
            });
        }
        if tc.env.prims.nat_ops.get(&id) != Some(&"add") {
            return Ok(None);
        }
        self.alternative(|r| {
            let (left, left_red) = r.reduce_addend(tc, a)?;
            let (right, right_red) = r.reduce_addend(tc, b)?;
            let (ExprNode::NatLit(m), ExprNode::NatLit(n)) =
                (tc.env.store.node(left), tc.env.store.node(right))
            else {
                return Self::unsupported("Nat.add operands are not literals");
            };
            let value = &tc.env.store.nats[m as usize] + &tc.env.store.nats[n as usize];
            let sum = tc.env.store.nat_lit(value);
            let ExprNode::NatLit(k) = tc.env.store.node(sum) else {
                unreachable!()
            };
            r.record_addition_digits(tc, [(left, m), (right, n), (sum, k)])?;
            let info = tc
                .env
                .get(id)
                .ok_or_else(|| KernelError::not_applicable("Nat.add is not available"))?;
            let mut premises = vec![(2, r.constant_fact_rank(info)?)];
            r.optional_red(a, left, left_red, 0, &mut premises)?;
            r.optional_red(b, right, right_red, 1, &mut premises)?;
            let rank = r.push(
                "red-nat-add",
                &[
                    ("e", e as u64),
                    ("e_prime", sum as u64),
                    ("f", f as u64),
                    ("op", op as u64),
                    ("c", id as u64),
                    ("t", info.ty as u64),
                    ("a", a as u64),
                    ("b", b as u64),
                    ("A", left as u64),
                    ("B", right as u64),
                ],
                &premises,
                true,
            )?;
            Ok((sum, rank))
        })
    }

    fn reduce_addend(&mut self, tc: &mut TypeChecker<'_>, e: E) -> R<(E, Option<u64>)> {
        // The oracle supplies a cache key. Only a recorded reduction to that
        // exact literal supplies a rank, including after a speculative rollback.
        let literal = tc.whnf(e)?;
        if !matches!(tc.env.store.node(literal), ExprNode::NatLit(_)) {
            return Self::unsupported("Nat.add operand does not normalize to a literal");
        }
        if literal == e {
            return Ok((literal, None));
        }
        let key = self.key("nat-addend", &[], vec![u64::from(e), u64::from(literal)]);
        if let Some(&rank) = self.memo.get(&key) {
            return Ok((literal, Some(rank)));
        }
        let (out, rank) = self.reduce(tc, e, true)?;
        if out == literal {
            if let Some(rank) = rank {
                self.memo_insert(key, rank);
            }
        }
        Ok((out, rank))
    }

    fn record_addition_digits(&mut self, tc: &TypeChecker<'_>, literals: [(E, u32); 3]) -> R<()> {
        let [[left, right, sum], [a, b, result]] =
            [literals.map(|(e, _)| e), literals.map(|(_, d)| d)];
        let fields = [("a", left as u64), ("b", right as u64), ("sum", sum as u64)];
        self.structural("nat-add-nil", &fields)?;
        let [a, b, result] = [a, b, result].map(|i| tc.env.store.nat_digits(i));
        let mut carry = 0;
        for i in 0..a.len().max(b.len()).max(result.len()) {
            let count = |digits: &[u32]| u64::from(digits.get(i).copied().unwrap_or(0));
            let (a, b, result) = (count(&a), count(&b), count(&result));
            let next = (a + b + carry) >> vlean_hash::NAT_BASE_BITS;
            let mut row = fields.to_vec();
            row.extend([
                ("i", i as u64),
                ("da", a),
                ("db", b),
                ("ds", result),
                ("carry", carry),
                ("next", next),
            ]);
            self.structural("nat-add-snoc", &row)?;
            carry = next;
        }
        Ok(())
    }
}
