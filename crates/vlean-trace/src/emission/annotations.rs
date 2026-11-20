use super::*;

impl Recording {
    pub(super) fn strip_annotations(&mut self, tc: &TypeChecker<'_>, e: E) -> R<E> {
        let key = self.key("annotation", &[], vec![e as u64]);
        if let Some(&out) = self.memo.get(&key) {
            return Ok(out as E);
        }
        let (head, args) = self.record_spine(tc, e)?;
        let mut fields = vec![("e", e as u64), ("h", head as u64), ("args", args)];
        let (form, out) = if let ExprNode::Const(name, _) = tc.env.store.node(head) {
            fields.push(("c", name as u64));
            if let Some(inner) = tc.env.type_annotation(e) {
                self.get_expr(tc, args, 0, inner)?;
                let out = self.strip_annotations(tc, inner)?;
                fields.extend([("inner", inner as u64), ("out", out as u64)]);
                ("annotation-step", out)
            } else {
                ("annotation-const", e)
            }
        } else {
            ("annotation-leaf", e)
        };
        self.provide_structural(tc, form, &fields)?;
        self.memo_insert(key, out as u64);
        Ok(out)
    }

    pub(super) fn array_occurs(
        &mut self,
        tc: &TypeChecker<'_>,
        entries: &[E],
        members: &[E],
    ) -> R<bool> {
        let block = self.expression_array(members);
        let mut prefix = 0;
        let mut found = false;
        self.provide_structural(tc, "array-occurs-nil", &[("xs", prefix), ("block", block)])?;
        for &e in entries {
            let head = self.occurs(tc, e, members)?;
            let next = found || head;
            let xs = self.expression_snoc(prefix, e);
            self.provide_structural(
                tc,
                "array-occurs-snoc",
                &[
                    ("xs", xs),
                    ("block", block),
                    ("p", prefix),
                    ("e", e as u64),
                    ("head", u64::from(head)),
                    ("inner", u64::from(found)),
                    ("bit", u64::from(next)),
                ],
            )?;
            prefix = xs;
            found = next;
        }
        Ok(found)
    }
}
