use super::*;

impl Rule<'_> {
    pub(super) fn natural_logic(&mut self, nil: bool) {
        let ids = ["a", "b", "v"].map(|s| self.n(s));
        let lens = ids.clone().map(|id| self.literal_length(id));
        let kind = self.n("kind");
        self.lt(kind.clone(), c(3));
        let end = if nil {
            c(0)
        } else {
            let i = self.n("i");
            self.need(
                Bus::NatLogic,
                ids.clone().into_iter().chain([kind.clone(), i.clone()]),
            );
            let digits = ["da", "db", "dv"].map(|s| self.n(s));
            for ((id, len), d) in ids.clone().into_iter().zip(lens).zip(digits.clone()) {
                self.product_digit(self.g.clone(), id, len, i.clone(), d);
            }
            let [a, b, v] = digits;
            let xs = self.s.bits::<24>(&self.g, a.clone());
            let ys = self.s.bits::<24>(&self.g, b.clone());
            let both = xs
                .into_iter()
                .zip(ys)
                .enumerate()
                .fold(c(0), |z, (i, (x, y))| z + self.s.and(x, y).scale(1 << i));
            for (op, expected) in [
                both.clone(),
                a.clone() + b.clone() - both.clone(),
                a + b - both.scale(2),
            ]
            .into_iter()
            .enumerate()
            {
                let active = self.s.is_zero(&self.g, kind.clone() - c(op as u32));
                let gate = self.s.and(self.g.clone(), active);
                self.s.eq(gate, v.clone(), expected);
            }
            i + c(1)
        };
        self.give(Bus::NatLogic, ids.into_iter().chain([kind, end]));
    }

    pub(super) fn natural_addition(&mut self, nil: bool) {
        let ids = ["a", "b", "sum"].map(|name| self.n(name));
        let counts = ids
            .clone()
            .map(|id| self.ex(id, NAT, &[]).fields[0].clone());
        let (end, next) = if nil {
            (c(0), c(0))
        } else {
            let index = self.n("i");
            let carry = self.s.flag(&self.g, "carry");
            let next = self.s.flag(&self.g, "next");
            self.need(
                Bus::NatAdd,
                ids.clone()
                    .into_iter()
                    .chain([index.clone(), carry.clone()]),
            );
            let [da, db, ds] = ["da", "db", "ds"].map(|name| self.n(name));
            for ((id, count), digit) in
                ids.clone()
                    .into_iter()
                    .zip(counts)
                    .zip([da.clone(), db.clone(), ds.clone()])
            {
                let present = self.s.less_than(&self.g, index.clone(), count);
                let active = self.s.and(self.g.clone(), present);
                self.s.lookup(
                    Bus::NatDigit,
                    [id, index.clone(), digit.clone()],
                    active.clone(),
                );
                self.s.eq(self.g.clone() - active, digit, c(0));
            }
            self.eq(
                da + db + carry,
                ds + next.clone().scale(1 << vlean_hash::NAT_BASE_BITS),
            );
            (index + c(1), next)
        };
        self.give(Bus::NatAdd, ids.into_iter().chain([end, next]));
    }

    pub(super) fn natural_constructor(&mut self, form: &str) -> E {
        let [e, out, id, ty] = ["e", "e_prime", "c", "t"].map(|name| self.n(name));
        let forward = form == "nat-succ-lit";
        let successor = form != "nat-zero";
        let literal = if forward { out.clone() } else { e.clone() };
        if successor {
            self.need(Bus::NatBounded, [literal.clone()]);
        }
        let count = self.ex(literal.clone(), NAT, &[]).fields[0].clone();
        self.need(Bus::LiteralValid, [literal.clone()]);
        let head = if successor {
            let [head, pred, one] = ["head", "pred", "one"].map(|name| self.n(name));
            let (app, argument) = if forward {
                let [a, reduct] = ["a", "a_whnf"].map(|name| self.n(name));
                self.optional(1, Bus::Red, a.clone(), reduct.clone());
                self.optional(2, Bus::Red, pred.clone(), reduct);
                (e, a)
            } else {
                (out.clone(), pred.clone())
            };
            self.ex(app, APP, &[head.clone(), argument]);
            for literal in [pred.clone(), one.clone()] {
                self.need(Bus::LiteralValid, [literal]);
            }
            let pred_count = self.ex(pred.clone(), NAT, &[]).fields[0].clone();
            self.ex(one.clone(), NAT, &[c(1)]);
            self.need(Bus::NatDigit, [one.clone(), c(0), c(1)]);
            let length = self.s.maximum(&self.g, pred_count, count);
            // A nonempty result covers the unit addend, even when pred is zero.
            let nonzero = self.s.less_than(&self.g, c(0), length.clone());
            self.eq(nonzero, c(1));
            self.need(Bus::NatAdd, [pred, one, literal, length, c(0)]);
            head
        } else {
            self.eq(count, c(0));
            out.clone()
        };
        let [_, us, _] = self.ex(head, CONST, std::slice::from_ref(&id)).fields;
        let [seq, ..] = self.la(us);
        self.eq(seq, c(0));
        self.need(
            Bus::Address,
            std::iter::once(id.clone())
                .chain(vlean_hash::nat_constructor_address(successor).map(E::constant)),
        );
        if !forward {
            self.implicit_pin(id.clone());
        }
        self.premise(0, Bus::ConstType, [id, c(0), ty]);
        if forward {
            self.literal_member("nat_zero", vlean_hash::nat_constructor_address(false), 0, 3);
        }
        out
    }

    pub(super) fn natural_reduction(&mut self, form: &str) -> E {
        let [e, out, app, op, a, b, left, right, id, ty] =
            ["e", "e_prime", "f", "op", "a", "b", "A", "B", "c", "t"].map(|name| self.n(name));
        self.ex(e, APP, &[app.clone(), b.clone()]);
        self.ex(app, APP, &[op.clone(), a.clone()]);
        let [_, us, _] = self.ex(op, CONST, std::slice::from_ref(&id)).fields;
        let [seq, ..] = self.la(us);
        self.eq(seq, c(0));
        if !form.starts_with("nat-beq-") && !form.starts_with("nat-ble-") {
            self.need(Bus::NatBounded, [out.clone()]);
        }
        let add = form == "nat-add";
        let address = match form {
            "nat-div" | "nat-div-zero" => vlean_hash::nat_div_address(),
            "nat-mod" | "nat-mod-zero" => vlean_hash::nat_mod_address(),
            "nat-gcd-left" | "nat-gcd-right" => vlean_hash::nat_gcd_address(),
            "nat-land" => vlean_hash::nat_land_address(),
            "nat-lor" => vlean_hash::nat_lor_address(),
            "nat-xor" => vlean_hash::nat_xor_address(),
            "nat-pow" | "nat-pow-base" => vlean_hash::nat_pow_address(),
            "nat-shift-left" | "nat-shift-left-zero" => vlean_hash::nat_shift_left_address(),
            "nat-shift-right" | "nat-shift-right-zero" => vlean_hash::nat_shift_right_address(),
            "nat-mul" => vlean_hash::nat_mul_address(),
            "nat-add" => vlean_hash::nat_add_address(),
            "nat-sub" | "nat-sub-trunc" => vlean_hash::nat_sub_address(),
            "nat-beq-true" | "nat-beq-less" | "nat-beq-greater" => vlean_hash::nat_beq_address(),
            _ => vlean_hash::nat_ble_address(),
        };
        self.need(
            Bus::Address,
            std::iter::once(id.clone()).chain(address.map(E::constant)),
        );
        self.premise(2, Bus::ConstType, [id, c(0), ty]);
        // The kernel's `reduce_nat` takes each operand through `whnf` and requires a literal
        // or `Nat.zero`. Each operand reduces to a term that its literal also reduces to.
        let boolean = form.starts_with("nat-beq-") || form.starts_with("nat-ble-");
        let first = if boolean { 4 } else { 3 };
        for (i, (arg, lit, reduct)) in [(a, &left, "a_whnf"), (b, &right, "b_whnf")]
            .into_iter()
            .enumerate()
        {
            let reduct = self.n(reduct);
            self.literal_length(lit.clone());
            self.optional(i, Bus::Red, arg, reduct.clone());
            self.optional(first + i, Bus::Red, lit.clone(), reduct);
        }
        if matches!(form, "nat-div-zero" | "nat-mod-zero") {
            self.literal_length(left.clone());
            let len = self.literal_length(right);
            self.eq(len, c(0));
            if form == "nat-div-zero" {
                let len = self.literal_length(out.clone());
                self.eq(len, c(0));
            } else {
                self.eq(out.clone(), left);
            }
            return out;
        }
        if matches!(form, "nat-div" | "nat-mod") {
            let [q, rem, product, gap] = ["q", "rem", "product", "gap"].map(|s| self.n(s));
            let gap_len = self.literal_length(gap.clone());
            self.lt(c(0), gap_len);
            self.need(Bus::NatProduct, [right.clone(), q.clone(), product.clone()]);
            self.complete_nat_sum([product, rem.clone(), left]);
            self.complete_nat_sum([rem.clone(), gap, right]);
            self.eq(out.clone(), if form == "nat-div" { q } else { rem });
            return out;
        }
        if matches!(form, "nat-gcd-left" | "nat-gcd-right") {
            let [x, y, u, v, ua, vb] = ["x", "y", "u", "v", "ua", "vb"].map(|s| self.n(s));
            for ids in [
                [out.clone(), x, left.clone()],
                [out.clone(), y, right.clone()],
                [u, left, ua.clone()],
                [v, right, vb.clone()],
            ] {
                self.need(Bus::NatProduct, ids);
            }
            self.complete_nat_sum(if form == "nat-gcd-left" {
                [vb, out.clone(), ua]
            } else {
                [ua, out.clone(), vb]
            });
            return out;
        }
        if let Some(kind) = ["nat-land", "nat-lor", "nat-xor"]
            .iter()
            .position(|&op| op == form)
        {
            let ids = [left, right, out.clone()];
            let [a, b, v] = ids.clone().map(|id| self.literal_length(id));
            let len = self.s.maximum(&self.g, a, b);
            let len = self.s.maximum(&self.g, len, v);
            self.need(Bus::NatLogic, ids.into_iter().chain([c(kind as u32), len]));
            return out;
        }
        if matches!(form, "nat-pow" | "nat-pow-base") {
            self.power_reduction(form, left, right, out.clone());
            return out;
        }
        if form.starts_with("nat-shift-") {
            self.shift_reduction(form, left, right, out.clone());
            return out;
        }
        if form == "nat-mul" {
            self.need(Bus::NatProduct, [left, right, out.clone()]);
            return out;
        }
        let ids = if add {
            [left, right, out.clone()]
        } else if form == "nat-sub" {
            [right, out.clone(), left]
        } else if form == "nat-sub-trunc" {
            self.ex(out.clone(), NAT, &[c(0)]);
            self.need(Bus::LiteralValid, [out.clone()]);
            let gap = self.n("gap");
            let len = self.ex(gap.clone(), NAT, &[]).fields[0].clone();
            self.lt(c(0), len);
            [left, gap, right]
        } else {
            let value = matches!(form, "nat-ble-true" | "nat-beq-true");
            let slot = self.n("result_slot");
            let [_, us, _] = self
                .ex(out.clone(), CONST, std::slice::from_ref(&slot))
                .fields;
            let [seq, ..] = self.la(us);
            self.eq(seq, c(0));
            self.need(
                Bus::Address,
                std::iter::once(slot.clone())
                    .chain(vlean_hash::bool_constructor_address(value).map(E::constant)),
            );
            self.implicit_pin(slot.clone());
            self.premise(3, Bus::ConstType, [slot, c(0), self.n("result_type")]);
            if form == "nat-beq-true" {
                self.eq(left.clone(), right);
                self.ex(left.clone(), NAT, &[]);
                self.need(Bus::LiteralValid, [left]);
                return out;
            }
            let gap = self.n("gap");
            if form == "nat-beq-less" {
                let len = self.ex(gap.clone(), NAT, &[]).fields[0].clone();
                self.lt(c(0), len);
                [left, gap, right]
            } else if value {
                [left, gap, right]
            } else {
                let len = self.ex(gap.clone(), NAT, &[]).fields[0].clone();
                self.lt(c(0), len);
                [right, gap, left]
            }
        };
        self.complete_nat_sum(ids);
        out
    }

    pub(super) fn complete_nat_sum(&mut self, ids: [E; 3]) {
        let counts = ids.clone().map(|id| {
            self.need(Bus::LiteralValid, [id.clone()]);
            self.ex(id, NAT, &[]).fields[0].clone()
        });
        let input = self
            .s
            .maximum(&self.g, counts[0].clone(), counts[1].clone());
        let length = self.s.maximum(&self.g, input, counts[2].clone());
        self.need(Bus::NatAdd, ids.into_iter().chain([length, c(0)]));
    }
}
