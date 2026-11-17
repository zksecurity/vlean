use super::*;
use std::collections::{BTreeSet, HashSet};
use vlean_cert::schema::FieldType;

impl Recording {
    /// Resolve each operation's parameter order from its explicit declaration
    /// context, or from its reachable parameters when the kernel has no context.
    pub(crate) fn operation_scope(
        tc: &TypeChecker<'_>,
        exprs: &[E],
        levels: &[L],
        declared: Option<&[N]>,
    ) -> R<Vec<N>> {
        #[cfg(feature = "recorder-metrics")]
        super::metrics::update(|m| m.scope_calls += 1);
        let mut params = BTreeSet::new();
        let mut seen_e = HashSet::new();
        let mut seen_l = HashSet::new();
        fn level(tc: &TypeChecker<'_>, l: L, seen: &mut HashSet<L>, ps: &mut BTreeSet<N>) {
            if !seen.insert(l) {
                return;
            }
            match tc.env.store.levels.node(l) {
                LevelNode::Param(n) => {
                    ps.insert(n);
                }
                LevelNode::Succ(a) => level(tc, a, seen, ps),
                LevelNode::Max(a, b) | LevelNode::IMax(a, b) => {
                    level(tc, a, seen, ps);
                    level(tc, b, seen, ps);
                }
                LevelNode::Zero => (),
            }
        }
        fn expr(
            tc: &TypeChecker<'_>,
            e: E,
            seen: &mut HashSet<E>,
            seen_l: &mut HashSet<L>,
            ps: &mut BTreeSet<N>,
        ) {
            if !seen.insert(e) {
                return;
            }
            #[cfg(feature = "recorder-metrics")]
            super::metrics::update(|m| m.scope_expression_nodes += 1);
            match tc.env.store.node(e) {
                ExprNode::Sort(l) => level(tc, l, seen_l, ps),
                ExprNode::Const(_, ls) => {
                    for &l in tc.env.store.llist(ls) {
                        level(tc, l, seen_l, ps);
                    }
                }
                ExprNode::FVar(_) => {
                    if let Some(d) = tc.env.store.local_decl(e) {
                        expr(tc, d.ty, seen, seen_l, ps);
                        if let Some(v) = d.value {
                            expr(tc, v, seen, seen_l, ps);
                        }
                    }
                }
                ExprNode::App(a, b) | ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => {
                    expr(tc, a, seen, seen_l, ps);
                    expr(tc, b, seen, seen_l, ps);
                }
                ExprNode::Let(a, b, c) => {
                    expr(tc, a, seen, seen_l, ps);
                    expr(tc, b, seen, seen_l, ps);
                    expr(tc, c, seen, seen_l, ps);
                }
                ExprNode::Proj(_, _, e) => expr(tc, e, seen, seen_l, ps),
                _ => (),
            }
        }
        for &e in exprs {
            expr(tc, e, &mut seen_e, &mut seen_l, &mut params);
        }
        for &l in levels {
            level(tc, l, &mut seen_l, &mut params);
        }
        if let Some(declared) = declared {
            if declared.iter().copied().collect::<HashSet<_>>().len() != declared.len() {
                return Err(KernelError("duplicate universe level parameter".into()));
            }
            if !params.iter().all(|p| declared.contains(p)) {
                return Err(KernelError(
                    "undeclared universe parameter in recorded operation".into(),
                ));
            }
            Ok(declared.to_vec())
        } else {
            Ok(params.into_iter().collect())
        }
    }

    pub(crate) fn validate_scopes(&self, tc: &TypeChecker<'_>, start: usize) -> R<()> {
        for event in &self.rules[start..] {
            let schema = vlean_cert::schema::catalog()
                .rule(&event.instance.rule)
                .unwrap();
            for (name, ty) in &schema.fields {
                let source = match event.instance.rule.as_str() {
                    "check-const" | "infer-const" => name == "t",
                    "red-delta" => matches!(name.as_str(), "t" | "v"),
                    r if r.starts_with("linsta-") => matches!(name.as_str(), "vs" | "p" | "u"),
                    r if r.starts_with("linstl-") => matches!(name.as_str(), "l" | "a" | "b"),
                    r if r.starts_with("linst-") => matches!(
                        name.as_str(),
                        "e" | "f" | "a" | "A" | "b" | "v" | "l" | "vs"
                    ),
                    _ => false,
                };
                let scope = if source {
                    event
                        .source_scope
                        .as_deref()
                        .ok_or_else(|| KernelError("missing source parameter scope".into()))?
                } else {
                    &event.scope
                };
                let Field::Integer(id) = event.instance.fields[name] else {
                    continue;
                };
                let (mut es, mut ls) = (vec![], vec![]);
                match ty {
                    FieldType::Expression => es.push(id as E),
                    FieldType::Level => ls.push(id as L),
                    FieldType::ExpressionArray => {
                        let mut p = id;
                        while let Some((prev, e)) = self.expression_arrays[p as usize] {
                            es.push(e);
                            p = prev;
                        }
                    }
                    FieldType::LevelArray => {
                        let mut p = id;
                        while let Some((prev, l)) = self.level_arrays[p as usize] {
                            ls.push(l);
                            p = prev;
                        }
                    }
                    _ => continue,
                }
                #[cfg(feature = "recorder-metrics")]
                super::metrics::update(|m| m.row_scope_fields += 1);
                for &e in &es {
                    self.fvb(tc, e)?;
                }
                Self::operation_scope(tc, &es, &ls, Some(scope))?;
            }
        }
        Ok(())
    }
}
