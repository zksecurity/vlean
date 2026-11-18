use super::*;
use crate::structural::nat_digits;

impl Replay<'_, '_> {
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
        require(
            slot == id
                && self.stores.level_arrays.get(levels)?.node == ArrayNode::Nil
                && hashes.address(self.stores, id)? == hash::nat_add_address(),
            "natural reduction needs the pinned Nat.add",
        )?;
        self.premise(2, Fact::ConstType(id, 0, t))?;
        self.optional_red(0, a, left)?;
        self.optional_red(1, b, right)?;
        let len = nat_digits(self.stores, left)?
            .len()
            .max(nat_digits(self.stores, right)?.len())
            .max(nat_digits(self.stores, out)?.len());
        self.structural
            .premise(StructuralFact::NatAdd(left, right, out, len as u64, 0))?;
        Ok(out)
    }
}
