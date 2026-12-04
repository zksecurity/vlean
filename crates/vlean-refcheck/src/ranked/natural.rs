use super::*;
use crate::structural::nat_digits;

impl Replay<'_, '_> {
    pub(super) fn natural_constructor(&self, hashes: &mut Digests<'_>) -> Result<Id> {
        let [e, out, id, ty] = ["e", "e_prime", "c", "t"].map(|k| self.n(k));
        let forward = self.row.rule == "red-nat-succ-lit";
        let literal = if forward { out } else { e };
        let digits = nat_digits(self.stores, literal)?;
        let successor = self.row.rule == "red-nat-succ";
        if successor || forward {
            require(
                hash::nat_words(digits) <= u64::from(hash::NAT_MAX_WORDS),
                "successor exceeds numeral limit",
            )?;
        }
        let head = if successor || forward {
            let [head, pred, one] = ["head", "pred", "one"].map(|k| self.n(k));
            let argument = if forward {
                let [a, reduct] = ["a", "a_whnf"].map(|k| self.n(k));
                self.optional_red(1, a, reduct)?;
                self.optional_red(2, pred, reduct)?;
                a
            } else {
                pred
            };
            self.expr(
                if forward { "e" } else { "e_prime" },
                ExprNode::App {
                    function: head,
                    argument,
                },
            )?;
            require(
                nat_digits(self.stores, one)? == [1],
                "invalid successor addend",
            )?;
            let len = digits
                .len()
                .max(nat_digits(self.stores, pred)?.len())
                .max(1);
            self.structural
                .premise(StructuralFact::NatAdd(pred, one, literal, len as u64, 0))?;
            head
        } else {
            require(digits.is_empty(), "expected literal zero")?;
            out
        };
        let ExprNode::Const { slot, levels } = self.stores.expressions.get(head)?.node else {
            return Err(Error("expected Nat constructor".into()));
        };
        require(
            slot == id
                && self.stores.level_arrays.get(levels)?.node == ArrayNode::Nil
                && hashes.address(self.stores, id)?
                    == hash::nat_constructor_address(successor || forward),
            "expected pinned Nat constructor",
        )?;
        if !forward {
            self.implicit_pin(id)?;
        }
        self.premise(0, Fact::ConstType(id, 0, ty))?;
        if forward {
            self.literal_member(
                hashes,
                "nat_zero",
                hash::nat_constructor_address(false),
                0,
                3,
            )?;
        }
        Ok(out)
    }

    fn shift_reduction(&self, rule: &str, a: Id, b: Id, v: Id) -> Result<()> {
        const BASE: u64 = 1 << 24;
        let digits = nat_digits(self.stores, a)?;
        let amount = nat_digits(self.stores, b)?;
        let out = nat_digits(self.stores, v)?;
        let na = digits.len() as u64;
        if rule == "red-nat-shift-left-zero" {
            return require(
                digits.is_empty() && out.is_empty(),
                "expected zero left shift",
            );
        }
        let [lo, hi] = ["lo", "hi"].map(|k| self.n(k));
        require(
            lo == u64::from(amount.first().copied().unwrap_or(0))
                && hi == u64::from(amount.get(1).copied().unwrap_or(0)),
            "invalid shift amount digits",
        )?;
        if rule == "red-nat-shift-right-zero" {
            return require(
                out.is_empty()
                    && self.n("carry") == 24 * (na % BASE) / BASE
                    && (amount.len() > 2 || (hi * BASE + lo) >= 24 * na),
                "expected exhausted shift input",
            );
        }
        let q = self.n("q");
        let s = self.n("s");
        require(
            amount.len() <= 2
                && s < 24
                && q * 24 + s == lo + hi * BASE
                && self.n("carry") == (24 * (q % BASE) + s) / BASE,
            "incorrect shift decomposition",
        )?;
        let right = rule == "red-nat-shift-right";
        let end = if right {
            require(q < na, "right shift outside input")?;
            na - q
        } else {
            let words = hash::nat_words(digits);
            require(
                words == self.n("words")
                    && 8 * words + 3 * q + s / 8 < 8 * u64::from(hash::NAT_MAX_WORDS),
                "left shift exceeds numeral budget",
            )?;
            na + q + 1
        };
        require(out.len() as u64 <= end, "shift has extra output digits")?;
        self.structural
            .premise(StructuralFact::NatShift(a, v, q, s, u64::from(right), end))
    }

    pub(super) fn natural_reduction(&self, hashes: &mut Digests<'_>) -> Result<Id> {
        let [f, op, a, b, left, right, out, id, t] =
            ["f", "op", "a", "b", "A", "B", "e_prime", "c", "t"].map(|name| self.n(name));
        self.expr(
            "e",
            ExprNode::App {
                function: f,
                argument: b,
            },
        )?;
        self.expr(
            "f",
            ExprNode::App {
                function: op,
                argument: a,
            },
        )?;
        let ExprNode::Const { slot, levels } = self.stores.expressions.get(op)?.node else {
            return Err(Error("natural operation must have a constant head".into()));
        };
        let add = self.row.rule == "red-nat-add";
        let rule = self.row.rule.as_str();
        if !rule.starts_with("red-nat-beq-") && !rule.starts_with("red-nat-ble-") {
            require(
                hash::nat_words(nat_digits(self.stores, out)?) <= u64::from(hash::NAT_MAX_WORDS),
                "result exceeds numeral limit",
            )?;
        }
        let op_address = match rule {
            "red-nat-div" | "red-nat-div-zero" => hash::nat_div_address(),
            "red-nat-mod" | "red-nat-mod-zero" => hash::nat_mod_address(),
            "red-nat-gcd-left" | "red-nat-gcd-right" => hash::nat_gcd_address(),
            "red-nat-land" => hash::nat_land_address(),
            "red-nat-lor" => hash::nat_lor_address(),
            "red-nat-xor" => hash::nat_xor_address(),
            "red-nat-pow" | "red-nat-pow-base" => hash::nat_pow_address(),
            "red-nat-shift-left" | "red-nat-shift-left-zero" => hash::nat_shift_left_address(),
            "red-nat-shift-right" | "red-nat-shift-right-zero" => hash::nat_shift_right_address(),
            "red-nat-mul" => hash::nat_mul_address(),
            "red-nat-add" => hash::nat_add_address(),
            "red-nat-sub" | "red-nat-sub-trunc" => hash::nat_sub_address(),
            "red-nat-beq-true" | "red-nat-beq-less" | "red-nat-beq-greater" => {
                hash::nat_beq_address()
            }
            _ => hash::nat_ble_address(),
        };
        require(
            slot == id
                && self.stores.level_arrays.get(levels)?.node == ArrayNode::Nil
                && hashes.address(self.stores, id)? == op_address,
            "natural reduction needs the pinned operation",
        )?;
        self.premise(2, Fact::ConstType(id, 0, t))?;
        // `reduce_nat` takes each operand through `whnf` to a literal or `Nat.zero`.
        let boolean = rule.starts_with("red-nat-beq-") || rule.starts_with("red-nat-ble-");
        let first = if boolean { 4 } else { 3 };
        for (i, (arg, lit, reduct)) in [(a, left, "a_whnf"), (b, right, "b_whnf")]
            .into_iter()
            .enumerate()
        {
            nat_digits(self.stores, lit)?;
            self.optional_red(i, arg, self.n(reduct))?;
            self.optional_red(first + i, lit, self.n(reduct))?;
        }
        let (left, right, sum) = if add {
            (left, right, out)
        } else {
            if matches!(rule, "red-nat-div-zero" | "red-nat-mod-zero") {
                nat_digits(self.stores, left)?;
                require(
                    nat_digits(self.stores, right)?.is_empty(),
                    "expected zero divisor",
                )?;
                if rule == "red-nat-div-zero" {
                    require(
                        nat_digits(self.stores, out)?.is_empty(),
                        "division by zero gives zero",
                    )?;
                } else {
                    require(out == left, "modulus by zero gives the dividend")?;
                }
                return Ok(out);
            }
            if matches!(rule, "red-nat-div" | "red-nat-mod") {
                let [q, rem, product, gap] = ["q", "rem", "product", "gap"].map(|s| self.n(s));
                require(
                    !nat_digits(self.stores, gap)?.is_empty(),
                    "strict remainder bound required",
                )?;
                self.structural
                    .premise(StructuralFact::NatProduct(right, q, product))?;
                self.complete_nat_sum(product, rem, left)?;
                self.complete_nat_sum(rem, gap, right)?;
                require(
                    out == if rule == "red-nat-div" { q } else { rem },
                    "incorrect division result",
                )?;
                return Ok(out);
            }
            if matches!(rule, "red-nat-gcd-left" | "red-nat-gcd-right") {
                let [x, y, u, v, ua, vb] = ["x", "y", "u", "v", "ua", "vb"].map(|s| self.n(s));
                for (a, b, r) in [
                    (out, x, left),
                    (out, y, right),
                    (u, left, ua),
                    (v, right, vb),
                ] {
                    self.structural
                        .premise(StructuralFact::NatProduct(a, b, r))?;
                }
                if rule == "red-nat-gcd-left" {
                    self.complete_nat_sum(vb, out, ua)?;
                } else {
                    self.complete_nat_sum(ua, out, vb)?;
                }
                return Ok(out);
            }
            if let Some(kind) = ["red-nat-land", "red-nat-lor", "red-nat-xor"]
                .iter()
                .position(|&op| op == rule)
            {
                let [a, b, v] = [left, right, out].map(|id| nat_digits(self.stores, id));
                let len = a?.len().max(b?.len()).max(v?.len());
                self.structural.premise(StructuralFact::NatLogic(
                    left,
                    right,
                    out,
                    kind as u64,
                    len as u64,
                ))?;
                return Ok(out);
            }
            if matches!(rule, "red-nat-pow" | "red-nat-pow-base") {
                let a = nat_digits(self.stores, left)?;
                let b = nat_digits(self.stores, right)?;
                let [lo, hi] = ["lo", "hi"].map(|s| self.n(s));
                require(
                    b.len() <= 2
                        && lo == u64::from(b.first().copied().unwrap_or(0))
                        && hi == u64::from(b.get(1).copied().unwrap_or(0))
                        && hi < 256,
                    "pow exponent out of range",
                )?;
                if rule == "red-nat-pow-base" {
                    require(
                        a.len() <= 1
                            && self.n("da") == u64::from(a.first().copied().unwrap_or(0))
                            && self.n("da") <= 1,
                        "expected trivial power base",
                    )?;
                    require(
                        if b.is_empty() {
                            nat_digits(self.stores, out)? == [1]
                        } else {
                            out == left
                        },
                        "invalid trivial power result",
                    )?;
                } else {
                    let words = hash::nat_words(a);
                    require(
                        self.n("words") == words
                            && words * (lo + (hi << 24)) <= u64::from(hash::NAT_MAX_WORDS),
                        "power exceeds numeral budget",
                    )?;
                    self.structural
                        .premise(StructuralFact::NatPower(left, lo, hi, out))?;
                }
                return Ok(out);
            }
            if rule.starts_with("red-nat-shift-") {
                self.shift_reduction(rule, left, right, out)?;
                return Ok(out);
            }
            if rule == "red-nat-mul" {
                self.structural
                    .premise(StructuralFact::NatProduct(left, right, out))?;
                return Ok(out);
            }
            if rule == "red-nat-sub" {
                (right, out, left)
            } else if rule == "red-nat-sub-trunc" {
                require(
                    nat_digits(self.stores, out)?.is_empty(),
                    "expected truncated zero",
                )?;
                let gap = self.n("gap");
                require(
                    !nat_digits(self.stores, gap)?.is_empty(),
                    "positive difference required",
                )?;
                (left, gap, right)
            } else {
                let value = matches!(rule, "red-nat-ble-true" | "red-nat-beq-true");
                let result_slot = self.n("result_slot");
                self.expr(
                    "e_prime",
                    ExprNode::Const {
                        slot: result_slot,
                        levels,
                    },
                )?;
                require(
                    hashes.address(self.stores, result_slot)?
                        == hash::bool_constructor_address(value),
                    "expected pinned Bool result",
                )?;
                self.implicit_pin(result_slot)?;
                self.premise(3, Fact::ConstType(result_slot, 0, self.n("result_type")))?;
                if rule == "red-nat-beq-true" {
                    nat_digits(self.stores, left)?;
                    require(left == right, "expected identical equality operands")?;
                    return Ok(out);
                }
                let gap = self.n("gap");
                require(
                    value || !nat_digits(self.stores, gap)?.is_empty(),
                    "false comparison requires a positive difference",
                )?;
                if value || rule == "red-nat-beq-less" {
                    (left, gap, right)
                } else {
                    (right, gap, left)
                }
            }
        };
        self.complete_nat_sum(left, right, sum)?;
        Ok(out)
    }
    pub(super) fn complete_nat_sum(&self, left: Id, right: Id, sum: Id) -> Result<()> {
        let len = nat_digits(self.stores, left)?
            .len()
            .max(nat_digits(self.stores, right)?.len())
            .max(nat_digits(self.stores, sum)?.len());
        self.structural
            .premise(StructuralFact::NatAdd(left, right, sum, len as u64, 0))
    }
}
