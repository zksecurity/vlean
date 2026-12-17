use super::*;
use std::collections::{BTreeSet, HashSet};
use vlean_cert::schema::FieldType;

#[cfg(test)]
mod tests;

#[derive(Default)]
struct ScopeVisits {
    expressions: HashSet<E>,
    levels: HashSet<L>,
}

#[derive(Default)]
struct ValidationCache<'a> {
    bounds: HashMap<E, u64>,
    scopes: HashMap<&'a [N], ScopeVisits>,
}

/// One pass borrows the arena, locals, mappings and arrays for every lookup.
/// Both callers drop the pass on the first failure, including any visits made
/// before a field's scope was rejected.
struct FieldValidation<'a, 'env> {
    recording: &'a Recording,
    tc: &'a TypeChecker<'env>,
    cache: Option<ValidationCache<'a>>,
}

impl Recording {
    /// Resolve each operation's parameter order from its explicit declaration
    /// context, or from its reachable parameters when the kernel has no context.
    pub(crate) fn operation_scope(
        tc: &TypeChecker<'_>,
        exprs: &[E],
        levels: &[L],
        declared: Option<&[N]>,
    ) -> R<Vec<N>> {
        let mut visits = ScopeVisits::default();
        if let Some(declared) = declared {
            Self::check_declared_scope(tc, exprs, levels, declared, &mut visits)?;
            Ok(declared.to_vec())
        } else {
            Ok(Self::visit_params(tc, exprs, levels, &mut visits)
                .into_iter()
                .collect())
        }
    }

    fn check_declared_scope(
        tc: &TypeChecker<'_>,
        exprs: &[E],
        levels: &[L],
        declared: &[N],
        visits: &mut ScopeVisits,
    ) -> R<()> {
        let params = Self::visit_params(tc, exprs, levels, visits);
        if declared.iter().copied().collect::<HashSet<_>>().len() != declared.len() {
            return Err(KernelError::operational(
                "duplicate universe level parameter".into(),
            ));
        }
        if !params.iter().all(|p| declared.contains(p)) {
            return Err(KernelError::operational(
                "undeclared universe parameter in recorded operation".into(),
            ));
        }
        Ok(())
    }

    fn visit_params(
        tc: &TypeChecker<'_>,
        exprs: &[E],
        levels: &[L],
        visits: &mut ScopeVisits,
    ) -> BTreeSet<N> {
        #[cfg(feature = "recorder-metrics")]
        super::metrics::update(|m| m.scope_calls += 1);
        let mut params = BTreeSet::new();
        fn level(tc: &TypeChecker<'_>, l: L, seen: &mut HashSet<L>, ps: &mut BTreeSet<N>) {
            if !tc.env.store.levels.has_param(l) || !seen.insert(l) {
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
            // A local can carry parameters in its type even when the expression has none.
            if !tc.env.store.has_lparam(e) && !tc.env.store.has_fvar(e) {
                return;
            }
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
        #[cfg(feature = "recorder-metrics")]
        let start = std::time::Instant::now();
        for &e in exprs {
            expr(
                tc,
                e,
                &mut visits.expressions,
                &mut visits.levels,
                &mut params,
            );
        }
        for &l in levels {
            level(tc, l, &mut visits.levels, &mut params);
        }
        #[cfg(feature = "recorder-metrics")]
        super::metrics::update(|m| m.scope_ns += start.elapsed().as_nanos() as u64);
        params
    }

    pub(crate) fn scope_mark(&mut self) -> usize {
        if let Some(c) = &mut self.counts {
            // The checker takes the recording out while a hook executes.
            // Nested search transactions may still undo part of this set.
            debug_assert!(c.checking.is_none());
            c.checking = Some(Default::default());
        }
        self.rules.len()
    }

    pub(crate) fn validate_scopes(&mut self, tc: &TypeChecker<'_>, start: usize) -> R<()> {
        if let Some(checking) = self.counts.as_mut().and_then(|c| c.checking.take()) {
            use identity::Sort;
            let c = self.counts.as_ref().unwrap();
            let mut validation = FieldValidation::new(self, tc);
            for field in checking {
                let (sort, id, scope) = c.fields[field];
                let ty = match sort {
                    Sort::Expr => FieldType::Expression,
                    Sort::Level => FieldType::Level,
                    Sort::ExprArray => FieldType::ExpressionArray,
                    Sort::LevelArray => FieldType::LevelArray,
                };
                validation.field(&ty, id, &c.scopes[scope])?;
            }
            return Ok(());
        }
        self.validate_events(tc, &self.rules[start..])
    }

    pub(super) fn validate_events(&self, tc: &TypeChecker<'_>, events: &[RecordedRule]) -> R<()> {
        let mut validation = FieldValidation::new(self, tc);
        let mut checked = HashSet::new();
        for event in events {
            let schema = vlean_cert::schema::catalog()
                .rule(&event.instance.rule)
                .unwrap();
            for (name, ty) in &schema.fields {
                let scope = event.field_scope(name)?;
                let Field::Integer(id) = event.instance.fields[name] else {
                    continue;
                };
                if !matches!(
                    ty,
                    FieldType::Expression
                        | FieldType::Level
                        | FieldType::ExpressionArray
                        | FieldType::LevelArray
                ) {
                    continue;
                }
                if !checked.insert((std::mem::discriminant(ty), id, scope)) {
                    continue;
                }
                validation.field(ty, id, scope)?;
            }
        }
        Ok(())
    }
}

impl<'a, 'env> FieldValidation<'a, 'env> {
    fn new(recording: &'a Recording, tc: &'a TypeChecker<'env>) -> Self {
        Self {
            recording,
            tc,
            cache: recording.cache_validation.then(ValidationCache::default),
        }
    }

    fn field(&mut self, ty: &FieldType, id: u64, scope: &'a [N]) -> R<()> {
        let (mut es, mut ls) = (vec![], vec![]);
        match ty {
            FieldType::Expression => es.push(id as E),
            FieldType::Level => ls.push(id as L),
            FieldType::ExpressionArray => {
                let mut p = id;
                while let Some((prev, e)) = self.recording.expression_arrays[p as usize] {
                    es.push(e);
                    p = prev;
                }
            }
            FieldType::LevelArray => {
                let mut p = id;
                while let Some((prev, l)) = self.recording.level_arrays[p as usize] {
                    ls.push(l);
                    p = prev;
                }
            }
            _ => unreachable!("scope-bearing field"),
        }
        #[cfg(feature = "recorder-metrics")]
        super::metrics::update(|m| m.row_scope_fields += 1);
        if let Some(cache) = &mut self.cache {
            for &e in &es {
                self.recording
                    .fvb_with_memo(self.tc, e, &mut cache.bounds)?;
            }
            // A visit only transfers to fields with the same declared parameter order.
            Recording::check_declared_scope(
                self.tc,
                &es,
                &ls,
                scope,
                cache.scopes.entry(scope).or_default(),
            )
        } else {
            for &e in &es {
                self.recording.fvb(self.tc, e)?;
            }
            Recording::check_declared_scope(self.tc, &es, &ls, scope, &mut ScopeVisits::default())
        }
    }
}
