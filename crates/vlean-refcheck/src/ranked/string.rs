use super::*;

impl Replay<'_, '_> {
    fn string_app(&self, id: Id) -> Result<(Id, Id)> {
        match self.stores.expressions.get(id)?.node {
            ExprNode::App { function, argument } => Ok((function, argument)),
            _ => Err(Error("string expansion requires an application".into())),
        }
    }
    fn string_constant<const IMPLICIT: bool>(
        &self,
        hashes: &mut Digests<'_>,
        head: Id,
        address: hash::Digest,
        list: bool,
        premise: usize,
    ) -> Result<()> {
        let ExprNode::Const { slot, levels } = self.stores.expressions.get(head)?.node else {
            return Err(Error("string expansion requires a constant".into()));
        };
        let us = self.stores.level_arrays.get(levels)?;
        let valid = match us.node {
            ArrayNode::Nil => !list,
            ArrayNode::Snoc { entry, .. } => {
                list && us.len == 1 && self.stores.levels.get(entry)?.node == LevelNode::Zero
            }
        };
        require(
            valid && hashes.address(self.stores, slot)? == address,
            "string primitive address or universes differ",
        )?;
        if IMPLICIT {
            self.implicit_pin(slot)?;
        }
        self.premise(
            premise,
            Fact::ConstType(slot, u64::from(list), self.stores.slots.get(slot)?.ty),
        )
    }

    pub(super) fn string_rule(&self, hashes: &mut Digests<'_>) -> Result<Fact> {
        let s = self.n("s");
        if self.row.rule == "string-expand" {
            let expanded = self.n("expanded");
            let (head, list) = self.string_app(expanded)?;
            require(list == self.n("list"), "string expansion list differs")?;
            self.premise(0, Fact::StringList(s, 0, list))?;
            self.string_constant::<true>(hashes, head, hash::string_of_list_address(), false, 1)?;
            self.premise(2, Fact::Check(s, self.n("T")))?;
            return Ok(Fact::StringExpansion(s, expanded));
        }
        let xs = self.n("xs");
        let i = self.n("i");
        let ExprNode::Str { ref value } = self.stores.expressions.get(s)?.node else {
            return Err(Error("string expansion needs a string literal".into()));
        };
        let (f, arg) = self.string_app(xs)?;
        if self.row.rule == "string-list-nil" {
            require(
                i == value.chars().count() as u64,
                "string suffix ends at wrong length",
            )?;
            self.string_constant::<true>(hashes, f, hash::list_nil_address(), true, 0)?;
            self.string_constant::<true>(hashes, arg, hash::char_address(), false, 1)?;
        } else {
            require(arg == self.n("tail"), "string suffix tail differs")?;
            self.premise(0, Fact::StringList(s, i + 1, arg))?;
            let (cons_char, ch) = self.string_app(f)?;
            let (cons, char_ty) = self.string_app(cons_char)?;
            self.string_constant::<true>(hashes, cons, hash::list_cons_address(), true, 1)?;
            self.string_constant::<true>(hashes, char_ty, hash::char_address(), false, 2)?;
            let (of_nat, nat) = self.string_app(ch)?;
            self.string_constant::<true>(hashes, of_nat, hash::char_of_nat_address(), false, 3)?;
            let scalar = self.n("scalar");
            require(
                value.chars().nth(i as usize).map(|c| u64::from(c as u32)) == Some(scalar),
                "string scalar differs at position",
            )?;
            let ds = [scalar as u32];
            let expected = if scalar == 0 { &ds[..0] } else { &ds[..] };
            require(
                matches!(&self.stores.expressions.get(nat)?.node,ExprNode::Nat {digits} if digits==expected),
                "character Nat literal differs from scalar",
            )?;
        }
        Ok(Fact::StringList(s, i, xs))
    }
    pub(super) fn string_defeq(
        &self,
        a: Id,
        b: Id,
        strict: u64,
        hashes: &mut Digests<'_>,
    ) -> Result<()> {
        let expanded = self.n("expanded");
        let normalized = self.n("normalized");
        self.premise(0, Fact::StringExpansion(a, expanded))?;
        let (head, _) = self.string_app(b)?;
        self.string_constant::<false>(hashes, head, hash::string_of_list_address(), false, 3)?;
        self.optional_red(1, expanded, normalized)?;
        self.optional_eq(2, normalized, b, strict)
    }
    pub(super) fn string_major(
        &self,
        target: Id,
        major: Id,
        before: usize,
        start: usize,
    ) -> Result<()> {
        let s = self.n("s");
        let expanded = self.n("expanded");
        self.optional_red(before, target, s)?;
        self.premise(start, Fact::StringExpansion(s, expanded))?;
        self.optional_red(start + 1, expanded, major)
    }
}
