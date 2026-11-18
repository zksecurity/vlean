use super::*;
use crate::structural::nat_digits;

impl Replay<'_, '_> {
    pub(super) fn natural_constructor(&self, hashes: &mut Digests<'_>) -> Result<Id> {
        let [e, out, id, ty] = ["e", "e_prime", "c", "t"].map(|k| self.n(k));
        let digits = nat_digits(self.stores, e)?;
        let successor = self.row.rule == "red-nat-succ";
        let head = if successor {
            let [head, pred, one] = ["head", "pred", "one"].map(|k| self.n(k));
            self.expr(
                "e_prime",
                ExprNode::App {
                    function: head,
                    argument: pred,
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
                .premise(StructuralFact::NatAdd(pred, one, e, len as u64, 0))?;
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
                && hashes.address(self.stores, id)? == hash::nat_constructor_address(successor),
            "expected pinned Nat constructor",
        )?;
        self.premise(0, Fact::ConstType(id, 0, ty))?;
        Ok(out)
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
