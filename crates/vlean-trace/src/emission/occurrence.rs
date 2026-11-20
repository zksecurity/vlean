use super::*;

impl Recording {
    /// Record whether a constant in the supplied block occurs syntactically.
    /// Block entries carry universe arguments, but membership compares names.
    pub fn occurs(&mut self, tc: &TypeChecker<'_>, e: E, members: &[E]) -> R<bool> {
        self.atomic(|r| {
            for &entry in members {
                if !matches!(tc.env.store.node(entry), ExprNode::Const(..)) {
                    return Err(KernelError::operational("nonconstant block entry".into()));
                }
            }
            Self::operation_scope(tc, &[e], &[], Some(&r.scope))?;
            Self::operation_scope(tc, members, &[], Some(&r.scope))?;
            let block = r.expression_array(members);
            r.record_occurs(tc, e, block).map(|bit| bit == 1)
        })
    }

    fn record_occurs(&mut self, tc: &TypeChecker<'_>, e: E, block: u64) -> R<u64> {
        let key = self.key("occurs", &[], vec![e as u64, block]);
        if let Some(&bit) = self.memo.get(&key) {
            return Ok(bit);
        }
        let mut fields = vec![("e", e as u64), ("block", block)];
        let node = tc.env.store.node(e);
        let (rule, bit) = match node {
            ExprNode::BVar(_)
            | ExprNode::FVar(_)
            | ExprNode::Sort(_)
            | ExprNode::NatLit(_)
            | ExprNode::StrLit(_) => ("occurs-leaf", 0),
            ExprNode::Const(name, _) => {
                let bit = self.record_member(tc, name, block)?;
                fields.extend([("c", name as u64), ("bit", bit)]);
                ("occurs-const", bit)
            }
            ExprNode::Proj(_, _, target) => {
                let bit = self.record_occurs(tc, target, block)?;
                fields.extend([("x", target as u64), ("bit", bit)]);
                ("occurs-proj", bit)
            }
            ExprNode::App(a, b)
            | ExprNode::Lam(a, b)
            | ExprNode::Pi(a, b)
            | ExprNode::Let(a, _, b) => {
                let left = self.record_occurs(tc, a, block)?;
                let right = self.record_occurs(tc, b, block)?;
                let mut bit = left | right;
                fields.extend([
                    ("a", a as u64),
                    ("b", b as u64),
                    ("left", left),
                    ("right", right),
                ]);
                let rule = match node {
                    ExprNode::App(..) => "occurs-app",
                    ExprNode::Lam(..) => "occurs-lam",
                    ExprNode::Pi(..) => "occurs-pi",
                    ExprNode::Let(_, v, _) => {
                        let value = self.record_occurs(tc, v, block)?;
                        fields.extend([("v", v as u64), ("value", value)]);
                        bit |= value;
                        "occurs-let"
                    }
                    _ => unreachable!(),
                };
                fields.push(("bit", bit));
                (rule, bit)
            }
        };
        self.provide_structural(tc, rule, &fields)?;
        self.memo_insert(key, bit);
        Ok(bit)
    }

    pub(super) fn record_member(&mut self, tc: &TypeChecker<'_>, name: N, block: u64) -> R<u64> {
        let key = self.key("ind-member", &[], vec![name as u64, block]);
        if let Some(&bit) = self.memo.get(&key) {
            return Ok(bit);
        }
        let mut fields = vec![("c", name as u64), ("block", block)];
        let (rule, bit) = if let Some((p, entry)) = self.expression_arrays[block as usize] {
            let ExprNode::Const(slot, _) = tc.env.store.node(entry) else {
                unreachable!("validated block members");
            };
            let inner = self.record_member(tc, name, p)?;
            let bit = inner | u64::from(name == slot);
            fields.extend([
                ("p", p),
                ("entry", entry as u64),
                ("t", slot as u64),
                ("inner", inner),
                ("bit", bit),
            ]);
            ("ind-member-snoc", bit)
        } else {
            ("ind-member-nil", 0)
        };
        self.provide_structural(tc, rule, &fields)?;
        self.memo_insert(key, bit);
        Ok(bit)
    }
}
