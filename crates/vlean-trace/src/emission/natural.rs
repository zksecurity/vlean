use super::*;

/// An operand of a primitive: `argument` reduces to `reduced`, which is `literal` or
/// the `Nat.zero` that `literal` reduces to.
pub(super) struct Operand {
    pub(super) argument: E,
    pub(super) literal: E,
    pub(super) digits: u32,
    pub(super) reduced: E,
    pub(super) argument_rank: Option<u64>,
    pub(super) literal_rank: Option<u64>,
}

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
        Ok((out, Some(self.push(tc, rule, &fields, &[(0, rank)], true)?)))
    }

    /// The kernel's `reduce_nat` operand: `whnf(argument)` is a literal or `Nat.zero`.
    /// The argument reduces to that term, and so does the literal of its value.
    pub(super) fn literal_operand(&mut self, tc: &mut TypeChecker<'_>, argument: E) -> R<Operand> {
        let reduced = tc.whnf(argument)?;
        let literal = match tc.env.store.node(reduced) {
            ExprNode::NatLit(_) => reduced,
            ExprNode::Const(c, us)
                if Some(c) == tc.env.prims.nat_zero && tc.env.store.llist(us).is_empty() =>
            {
                tc.env.store.nat_lit(0u32.into())
            }
            _ => return Self::unsupported("natural operation needs literal operands"),
        };
        let ExprNode::NatLit(digits) = tc.env.store.node(literal) else {
            unreachable!()
        };
        let (out, argument_rank) = self.reduce_operand(tc, argument, reduced)?;
        if out != reduced {
            return Self::unsupported("literal operand reduces to a different term");
        }
        let literal_rank = if literal == reduced {
            None
        } else {
            let (zero, rank) = self.expand_nat_literal(tc, literal)?;
            if zero != reduced {
                return Self::unsupported("zero literal does not expand to the operand");
            }
            rank
        };
        Ok(Operand {
            argument,
            literal,
            digits,
            reduced,
            argument_rank,
            literal_rank,
        })
    }

    /// Premises `Red(argument, reduced)` at `index` and `Red(literal, reduced)` at
    /// `literal_index`, and the operand's reduct field.
    pub(super) fn operand_premises(
        &mut self,
        operand: &Operand,
        field: &'static str,
        index: usize,
        literal_index: usize,
        fields: &mut Vec<(&'static str, u64)>,
        premises: &mut Vec<(usize, u64)>,
    ) -> R<()> {
        fields.push((field, operand.reduced as u64));
        self.optional_red(
            operand.argument,
            operand.reduced,
            operand.argument_rank,
            index,
            premises,
        )?;
        self.optional_red(
            operand.literal,
            operand.reduced,
            operand.literal_rank,
            literal_index,
            premises,
        )
    }

    pub(super) fn reduce_nat_value(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
    ) -> R<Option<(E, u64)>> {
        if let Some(result) = self.try_literal_successor(tc, e)? {
            return Ok(Some(result));
        }
        self.try_nat_operation(tc, e)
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
            let operand = r.literal_operand(tc, a)?;
            let pred = operand.literal;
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
            let mut fields = vec![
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
            r.literal_member(
                tc,
                tc.env.prims.nat_zero,
                "nat_zero",
                3,
                &mut fields,
                &mut premises,
            )?;
            r.operand_premises(&operand, "a_whnf", 1, 2, &mut fields, &mut premises)?;
            Ok((
                out,
                r.push(tc, "red-nat-succ-lit", &fields, &premises, true)?,
            ))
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
        let operation = tc.env.prims.nat_ops.get(&id).copied();
        if let Some(
            name @ ("mul" | "div" | "mod" | "gcd" | "shiftLeft" | "shiftRight" | "pow" | "land"
            | "lor" | "xor"),
        ) = operation
        {
            return self.alternative(|r| {
                let left_operand = r.literal_operand(tc, a)?;
                let right_operand = r.literal_operand(tc, b)?;
                let (left, m) = (left_operand.literal, left_operand.digits);
                let (right, n) = (right_operand.literal, right_operand.digits);
                let out = tc.whnf(e)?;
                if !matches!(tc.env.store.node(out), ExprNode::NatLit(_)) {
                    return Self::unsupported("expected literal result");
                }
                let mut aux = Vec::new();
                let rule =
                    if let Some(kind) = ["land", "lor", "xor"].iter().position(|&op| op == name) {
                        let ExprNode::NatLit(v) = tc.env.store.node(out) else {
                            unreachable!()
                        };
                        let common = [
                            ("a", left as u64),
                            ("b", right as u64),
                            ("v", out as u64),
                            ("kind", kind as u64),
                        ];
                        r.provide_structural(tc, "nat-logic-nil", &common)?;
                        let ds = [m, n, v].map(|id| tc.env.store.nat_digits(id));
                        for i in 0..ds.iter().map(Vec::len).max().unwrap() {
                            let mut row = common.to_vec();
                            row.push(("i", i as u64));
                            row.extend(
                                ["da", "db", "dv"].into_iter().zip(
                                    ds.iter().map(|d| u64::from(d.get(i).copied().unwrap_or(0))),
                                ),
                            );
                            r.provide_structural(tc, "nat-logic-step", &row)?;
                        }
                        ["red-nat-land", "red-nat-lor", "red-nat-xor"][kind]
                    } else if matches!(name, "shiftLeft" | "shiftRight") {
                        let (rule, shift_fields) =
                            r.record_shift(tc, [left, right, out], name == "shiftRight")?;
                        aux.extend(shift_fields);
                        rule
                    } else if name == "pow" {
                        use num_traits::ToPrimitive;
                        let k = tc.env.store.nats[n as usize].to_u32().ok_or_else(|| {
                            KernelError::operational("exponent exceeds u32".into())
                        })?;
                        aux.extend([("lo", u64::from(k & 0xffffff)), ("hi", u64::from(k >> 24))]);
                        if tc.env.store.nats[m as usize].bits() <= 1 {
                            aux.push(("da", tc.env.store.nats[m as usize].to_u64().unwrap()));
                            "red-nat-pow-base"
                        } else {
                            aux.push(("words", tc.env.store.nats[m as usize].bits().div_ceil(64)));
                            r.record_power(tc, left, m, k)?;
                            "red-nat-pow"
                        }
                    } else if name == "mul" {
                        r.record_product(tc, left, right, out)?;
                        "red-nat-mul"
                    } else if name == "gcd" {
                        use num_bigint::{BigInt, BigUint};
                        use num_integer::Integer;
                        let a = &tc.env.store.nats[m as usize];
                        let b = &tc.env.store.nats[n as usize];
                        let bezout = BigInt::from(a.clone()).extended_gcd(&BigInt::from(b.clone()));
                        let g = bezout.gcd.magnitude();
                        let (x, y) = if g.bits() == 0 {
                            (BigUint::default(), BigUint::default())
                        } else {
                            (a / g, b / g)
                        };
                        let (u, v) = (bezout.x.magnitude(), bezout.y.magnitude());
                        let (ua, vb) = (a * u, b * v);
                        let positive = ua >= vb;
                        let [x, y, u, v, ua, vb] =
                            [x, y, u.clone(), v.clone(), ua, vb].map(|n| tc.env.store.nat_lit(n));
                        for (a, b, p) in [
                            (out, x, left),
                            (out, y, right),
                            (u, left, ua),
                            (v, right, vb),
                        ] {
                            r.record_product(tc, a, b, p)?;
                        }
                        r.record_nat_sum(
                            tc,
                            if positive {
                                [vb, out, ua]
                            } else {
                                [ua, out, vb]
                            },
                        )?;
                        aux.extend([
                            ("x", x as u64),
                            ("y", y as u64),
                            ("u", u as u64),
                            ("v", v as u64),
                            ("ua", ua as u64),
                            ("vb", vb as u64),
                        ]);
                        if positive {
                            "red-nat-gcd-left"
                        } else {
                            "red-nat-gcd-right"
                        }
                    } else if tc.env.store.nats[n as usize].bits() == 0 {
                        if name == "div" {
                            "red-nat-div-zero"
                        } else {
                            "red-nat-mod-zero"
                        }
                    } else {
                        let x = &tc.env.store.nats[m as usize];
                        let y = &tc.env.store.nats[n as usize];
                        let q = x / y;
                        let rem = x % y;
                        let p = x - &rem;
                        let gap = y - &rem;
                        let [q, rem, p, gap] = [q, rem, p, gap].map(|v| tc.env.store.nat_lit(v));
                        r.record_product(tc, right, q, p)?;
                        r.record_nat_sum(tc, [p, rem, left])?;
                        r.record_nat_sum(tc, [rem, gap, right])?;
                        aux.extend([
                            ("q", q as u64),
                            ("rem", rem as u64),
                            ("product", p as u64),
                            ("gap", gap as u64),
                        ]);
                        if name == "div" {
                            "red-nat-div"
                        } else {
                            "red-nat-mod"
                        }
                    };
                let info = tc
                    .env
                    .get(id)
                    .ok_or_else(|| KernelError::not_applicable("missing arithmetic constant"))?;
                let mut premises = vec![(2, r.constant_fact_rank(info)?)];
                let mut fields = vec![
                    ("e", e as u64),
                    ("e_prime", out as u64),
                    ("a", a as u64),
                    ("b", b as u64),
                    ("A", left as u64),
                    ("B", right as u64),
                    ("f", f as u64),
                    ("op", op as u64),
                    ("c", id as u64),
                    ("t", info.ty as u64),
                ];
                r.operand_premises(&left_operand, "a_whnf", 0, 3, &mut fields, &mut premises)?;
                r.operand_premises(&right_operand, "b_whnf", 1, 4, &mut fields, &mut premises)?;
                fields.extend(aux);
                Ok((out, r.push(tc, rule, &fields, &premises, true)?))
            });
        }
        if let Some(name @ ("ble" | "beq" | "sub")) = operation {
            return self.alternative(|r| {
                let left_operand = r.literal_operand(tc, a)?;
                let right_operand = r.literal_operand(tc, b)?;
                let (left, m) = (left_operand.literal, left_operand.digits);
                let (right, n) = (right_operand.literal, right_operand.digits);
                let x = &tc.env.store.nats[m as usize];
                let y = &tc.env.store.nats[n as usize];
                let order = x.cmp(y);
                let gap = if x < y { y - x } else { x - y };
                if name == "sub" && !order.is_lt() {
                    tc.check_nat_size(&gap)?;
                }
                let gap = tc.env.store.nat_lit(gap);
                let ExprNode::NatLit(k) = tc.env.store.node(gap) else {
                    unreachable!()
                };
                let info = tc
                    .env
                    .get(id)
                    .ok_or_else(|| KernelError::not_applicable("missing natural operation"))?;
                let mut fields = vec![
                    ("e", e as u64),
                    ("f", f as u64),
                    ("op", op as u64),
                    ("c", id as u64),
                    ("t", info.ty as u64),
                    ("a", a as u64),
                    ("b", b as u64),
                    ("A", left as u64),
                    ("B", right as u64),
                ];
                let mut premises = vec![(2, r.constant_fact_rank(info)?)];
                let (rule, out) = if name == "sub" {
                    if order.is_lt() {
                        ("red-nat-sub-trunc", tc.env.store.nat_lit(0u32.into()))
                    } else {
                        ("red-nat-sub", gap)
                    }
                } else {
                    let (rule, value) = match (name, order) {
                        ("beq", std::cmp::Ordering::Equal) => ("red-nat-beq-true", true),
                        ("beq", std::cmp::Ordering::Less) => ("red-nat-beq-less", false),
                        ("beq", std::cmp::Ordering::Greater) => ("red-nat-beq-greater", false),
                        (_, std::cmp::Ordering::Greater) => ("red-nat-ble-false", false),
                        _ => ("red-nat-ble-true", true),
                    };
                    let slot = (if value {
                        tc.env.prims.bool_true
                    } else {
                        tc.env.prims.bool_false
                    })
                    .ok_or_else(|| KernelError::not_applicable("missing Bool constructor"))?;
                    let result = tc
                        .env
                        .get(slot)
                        .ok_or_else(|| KernelError::not_applicable("missing Bool constructor"))?;
                    premises.push((3, r.constant_fact_rank(result)?));
                    fields.extend([
                        ("result_slot", slot as u64),
                        ("result_type", result.ty as u64),
                    ]);
                    (rule, tc.env.store.cnst(slot, &[]))
                };
                if rule != "red-nat-beq-true" {
                    let forward = order.is_lt() || (order.is_eq() && name == "ble");
                    let (small, large) = if forward {
                        ((left, m), (right, n))
                    } else {
                        ((right, n), (left, m))
                    };
                    r.record_addition_digits(tc, [small, (gap, k), large])?;
                    if rule != "red-nat-sub" {
                        fields.push(("gap", gap as u64));
                    }
                }
                fields.push(("e_prime", out as u64));
                let first = if name == "sub" { 3 } else { 4 };
                r.operand_premises(
                    &left_operand,
                    "a_whnf",
                    0,
                    first,
                    &mut fields,
                    &mut premises,
                )?;
                r.operand_premises(
                    &right_operand,
                    "b_whnf",
                    1,
                    first + 1,
                    &mut fields,
                    &mut premises,
                )?;
                Ok((out, r.push(tc, rule, &fields, &premises, true)?))
            });
        }
        if tc.env.prims.nat_ops.get(&id) != Some(&"add") {
            return Ok(None);
        }
        self.alternative(|r| {
            let left_operand = r.literal_operand(tc, a)?;
            let right_operand = r.literal_operand(tc, b)?;
            let (left, m) = (left_operand.literal, left_operand.digits);
            let (right, n) = (right_operand.literal, right_operand.digits);
            let value = &tc.env.store.nats[m as usize] + &tc.env.store.nats[n as usize];
            tc.check_nat_size(&value)?;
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
            let mut fields = vec![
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
            ];
            r.operand_premises(&left_operand, "a_whnf", 0, 3, &mut fields, &mut premises)?;
            r.operand_premises(&right_operand, "b_whnf", 1, 4, &mut fields, &mut premises)?;
            let rank = r.push(tc, "red-nat-add", &fields, &premises, true)?;
            Ok((sum, rank))
        })
    }

    /// Reduce `e` to the kernel's `whnf`, `reduced`. The recorded reduct can spell universe
    /// levels differently from the kernel port's; it is returned with its derivation.
    pub(super) fn reduce_operand(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        reduced: E,
    ) -> R<(E, Option<u64>)> {
        if reduced == e {
            return Ok((e, None));
        }
        let (out, rank) = self.reduce(tc, e, true)?;
        if out != reduced && !self.result_agrees(tc, reduced, out)? {
            return Self::unsupported("natural operand reduction disagrees with the kernel port");
        }
        Ok((out, rank))
    }

    pub(super) fn record_nat_sum(&mut self, tc: &TypeChecker<'_>, ids: [E; 3]) -> R<()> {
        let literals = ids.map(|e| match tc.env.store.node(e) {
            ExprNode::NatLit(n) => (e, n),
            _ => unreachable!(),
        });
        self.record_addition_digits(tc, literals)
    }

    fn record_addition_digits(&mut self, tc: &TypeChecker<'_>, literals: [(E, u32); 3]) -> R<()> {
        let [[left, right, sum], [a, b, result]] =
            [literals.map(|(e, _)| e), literals.map(|(_, d)| d)];
        let fields = [("a", left as u64), ("b", right as u64), ("sum", sum as u64)];
        self.provide_structural(tc, "nat-add-nil", &fields)?;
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
            self.provide_structural(tc, "nat-add-snoc", &row)?;
            carry = next;
        }
        Ok(())
    }
}
