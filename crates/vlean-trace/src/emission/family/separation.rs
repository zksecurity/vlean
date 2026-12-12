use super::*;

impl Recording {
    pub(super) fn record_locals_absent(
        &mut self,
        tc: &TypeChecker<'_>,
        locals: u64,
        xs: u64,
    ) -> R<()> {
        if locals != 0 && xs != 0 {
            self.locals_absent(tc, locals, xs)?;
        }
        Ok(())
    }

    fn locals_absent(&mut self, tc: &TypeChecker<'_>, locals: u64, xs: u64) -> R<()> {
        let key = self.key("locals-array-absent", &[], vec![locals, xs]);
        if !self.memo.contains_key(&key) {
            if let Some((prefix, entry)) = self.expression_arrays[locals as usize] {
                let d = self.free_variables[&entry].level;
                self.locals_absent(tc, prefix, xs)?;
                self.local_array_absent(tc, d, xs)?;
            }
            self.provide_structural(tc, "locals-array-absent", &[("locals", locals), ("xs", xs)])?;
            self.memo_insert(key, 0);
        }
        Ok(())
    }

    fn local_array_absent(&mut self, tc: &TypeChecker<'_>, d: u64, xs: u64) -> R<()> {
        let key = self.key("local-array-absent", &[], vec![d, xs]);
        if !self.memo.contains_key(&key) {
            if let Some((prefix, entry)) = self.expression_arrays[xs as usize] {
                self.local_array_absent(tc, d, prefix)?;
                self.local_absent(tc, d, entry)?;
            }
            self.provide_structural(tc, "local-array-absent", &[("d", d), ("xs", xs)])?;
            self.memo_insert(key, 0);
        }
        Ok(())
    }

    fn local_absent(&mut self, tc: &TypeChecker<'_>, d: u64, e: E) -> R<()> {
        let key = self.key("local-absent", &[], vec![d, e as u64]);
        if !self.memo.contains_key(&key) {
            if self.fvb(tc, e)? > d {
                let children: &[E] = match tc.env.store.node(e) {
                    ExprNode::FVar(_) => {
                        if self.free_variables[&e].level == d {
                            #[cfg(feature = "certificate-test-support")]
                            if crate::certificate::test_support_forge_separation() {
                                self.provide_structural(
                                    tc,
                                    "local-absent",
                                    &[("d", d), ("e", e as u64)],
                                )?;
                                self.memo_insert(key, 0);
                                return Ok(());
                            }
                            return Self::unsupported("recursive field occurs in walked telescope");
                        }
                        &[]
                    }
                    ExprNode::App(a, b) | ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => &[a, b],
                    ExprNode::Let(a, b, z) => &[a, b, z],
                    ExprNode::Proj(_, _, target) => &[target],
                    _ => &[],
                };
                for &child in children {
                    self.local_absent(tc, d, child)?;
                }
            }
            self.provide_structural(tc, "local-absent", &[("d", d), ("e", e as u64)])?;
            self.memo_insert(key, 0);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_local_annotation_is_not_a_use_of_an_earlier_field() {
        let mut env = Env::default();
        let prop = env.store.sort(ZERO);
        let mut tc = TypeChecker::new(&mut env, Options::default());
        let mut r = Recording::new();
        let earlier = r.fresh(&mut tc, prop, 0).unwrap();
        let later = r.fresh(&mut tc, earlier, 1).unwrap();
        let fields = r.expression_array(&[earlier]);
        let annotations_only = r.expression_array(&[later]);
        r.record_locals_absent(&tc, fields, annotations_only)
            .unwrap();
        let occurrence = tc.env.store.pi(prop, earlier);
        let subjects = r.expression_array(&[occurrence]);
        assert!(r
            .record_locals_absent(&tc, fields, subjects)
            .unwrap_err()
            .to_string()
            .contains("recursive field occurs in walked telescope"));
    }
}
