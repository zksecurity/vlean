use super::*;

impl Rule<'_> {
    fn string_app(&mut self, id: E) -> (E, E) {
        let [f, x, _] = self.ex(id, APP, &[]).fields;
        (f, x)
    }

    fn string_constant<const IMPLICIT: bool>(
        &mut self,
        head: E,
        address: vlean_hash::Digest,
        list: bool,
        premise: usize,
    ) {
        let [id, us, _] = self.ex(head, CONST, &[]).fields;
        let [snoc, _, level, len, _] = self.la(us);
        if list {
            self.eq(len, c(1));
            self.lev(level, ZERO, &[]);
        } else {
            self.eq(snoc, c(0));
        }
        self.need(
            Bus::Address,
            std::iter::once(id.clone()).chain(address.map(E::constant)),
        );
        let pinned = slot(&mut self.s, &self.g, id.clone());
        if IMPLICIT {
            self.empty_pin_axioms(pinned.ax);
        }
        let ty = pinned.ty;
        self.premise(premise, Bus::ConstType, [id, c(u32::from(list)), ty]);
    }

    pub(super) fn string_rule(&mut self, form: &str) {
        let literal = self.n("s");
        if form == "expand" {
            let expanded = self.n("expanded");
            let (head, list) = self.string_app(expanded.clone());
            self.eq(list.clone(), self.n("list"));
            self.premise(0, Bus::StringList, [literal.clone(), c(0), list]);
            self.string_constant::<true>(head, vlean_hash::string_of_list_address(), false, 1);
            self.premise(2, Bus::Check, [literal.clone(), self.n("T")]);
            self.conclusion(Bus::StringExpansion, [literal, expanded]);
            return;
        }
        let xs = self.n("xs");
        let i = self.n("i");
        let count = self.ex(literal.clone(), STR, &[]).fields[0].clone();
        let (f, arg) = self.string_app(xs.clone());
        if form == "list-nil" {
            self.eq(i.clone(), count);
            self.string_constant::<true>(f, vlean_hash::list_nil_address(), true, 0);
            self.string_constant::<true>(arg, vlean_hash::char_address(), false, 1);
        } else {
            self.eq(arg.clone(), self.n("tail"));
            self.premise(0, Bus::StringList, [literal.clone(), i.clone() + c(1), arg]);
            let (cons_char, ch) = self.string_app(f);
            let (cons, char_ty) = self.string_app(cons_char);
            self.string_constant::<true>(cons, vlean_hash::list_cons_address(), true, 1);
            self.string_constant::<true>(char_ty, vlean_hash::char_address(), false, 2);
            let (of_nat, nat) = self.string_app(ch);
            self.string_constant::<true>(of_nat, vlean_hash::char_of_nat_address(), false, 3);
            let digit = self.n("scalar");
            self.need(
                Bus::StringScalar,
                [literal.clone(), i.clone(), digit.clone()],
            );
            let zero = self.s.is_zero(&self.g, digit.clone());
            let count = c(1) - zero;
            self.ex(nat.clone(), NAT, std::slice::from_ref(&count));
            let nonzero = self.s.and(self.g.clone(), count);
            self.s.lookup(Bus::NatDigit, [nat, c(0), digit], nonzero);
        }
        self.conclusion(Bus::StringList, [literal, i, xs]);
    }

    pub(super) fn string_defeq(&mut self, a: E, b: E, strict: E) {
        let expanded = self.n("expanded");
        let normalized = self.n("normalized");
        self.premise(0, Bus::StringExpansion, [a, expanded.clone()]);
        let (head, _) = self.string_app(b.clone());
        self.string_constant::<false>(head, vlean_hash::string_of_list_address(), false, 3);
        self.optional(1, Bus::Red, expanded, normalized.clone());
        self.defeq_optional(2, normalized, b, strict);
    }

    pub(super) fn string_major(&mut self, target: E, major: E, before: usize, start: usize) {
        let s = self.n("s");
        let expanded = self.n("expanded");
        self.optional(before, Bus::Red, target, s.clone());
        self.premise(start, Bus::StringExpansion, [s, expanded.clone()]);
        self.optional(start + 1, Bus::Red, expanded, major);
    }
}
