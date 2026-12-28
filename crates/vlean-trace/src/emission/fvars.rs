//! Typed free-variable mappings. Arena identity is preserved independently of
//! fv-level: two variables may have the same descriptor and still be distinct.
use super::*;
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FreeVariable {
    pub level: u64,
    /// Kernel expression handle, interpreted in the referring event's scope.
    pub ty: E,
}

/// Free-variable bounds established during one pass over immutable mappings.
#[derive(Default)]
pub(super) struct Bounds {
    /// `None` marks a variable whose carried type is still being checked.
    vars: FxHashMap<E, Option<u64>>,
    sets: FxHashMap<u32, u64>,
}

impl Recording {
    /// Resolve free-variable bounds through explicit mappings and carried types.
    /// Unknown variables are errors, never interpreted as local-context indices.
    pub fn fvb(&self, tc: &TypeChecker<'_>, e: E) -> R<u64> {
        self.fvb_shared(tc, e, &mut Bounds::default())
    }

    /// `fvb` for a caller that asks repeatedly while the mappings stay the same.
    pub(super) fn fvb_shared(&self, tc: &TypeChecker<'_>, e: E, bounds: &mut Bounds) -> R<u64> {
        let store = &tc.env.store;
        if !store.has_fvar(e) {
            return Ok(0);
        }
        scopes::with_supports(store, |supports| self.fvb_in(tc, e, supports, bounds))
    }

    /// `fvb` sharing the bounds of one pass. Supports only accept: any failed
    /// check is diagnosed again by the full traversal.
    pub(super) fn fvb_in(
        &self,
        tc: &TypeChecker<'_>,
        e: E,
        supports: &mut scopes::Supports,
        bounds: &mut Bounds,
    ) -> R<u64> {
        #[cfg(feature = "recorder-metrics")]
        super::metrics::update(|m| m.fvb_calls += 1);
        if !tc.env.store.has_fvar(e) {
            return Ok(0);
        }
        #[cfg(feature = "recorder-metrics")]
        let start = std::time::Instant::now();
        let set = supports.expr(&tc.env.store, e).fvars;
        let result = match self.set_bound(tc, set, supports, bounds) {
            Some(bound) => Ok(bound),
            None => self.fvb_traversal(tc, e),
        };
        #[cfg(feature = "recorder-metrics")]
        super::metrics::update(|m| m.fvb_ns += start.elapsed().as_nanos() as u64);
        result
    }

    fn set_bound(
        &self,
        tc: &TypeChecker<'_>,
        set: u32,
        supports: &mut scopes::Supports,
        bounds: &mut Bounds,
    ) -> Option<u64> {
        if let Some(&bound) = bounds.sets.get(&set) {
            return Some(bound);
        }
        let mut bound = 0;
        for i in 0..supports.set(set).len() {
            let x = supports.set(set)[i];
            bound = bound.max(self.variable_bound(tc, x, supports, bounds)?);
        }
        bounds.sets.insert(set, bound);
        Some(bound)
    }

    fn variable_bound(
        &self,
        tc: &TypeChecker<'_>,
        x: E,
        supports: &mut scopes::Supports,
        bounds: &mut Bounds,
    ) -> Option<u64> {
        if let Some(&bound) = bounds.vars.get(&x) {
            return bound;
        }
        #[cfg(feature = "recorder-metrics")]
        super::metrics::update(|m| m.fvb_nodes += 1);
        let store = &tc.env.store;
        let info = self.free_variables.get(&x)?;
        let local = store.local_decl(x)?;
        if local.value.is_some() || local.ty != info.ty || store.lbr(info.ty) != 0 {
            return None;
        }
        bounds.vars.insert(x, None);
        let ty = supports.expr(store, info.ty).fvars;
        if self.set_bound(tc, ty, supports, bounds)? > info.level {
            return None;
        }
        let bound = info.level.checked_add(1)?;
        bounds.vars.insert(x, Some(bound));
        Some(bound)
    }

    /// The unshared traversal behind `fvb`, which names the check that failed.
    pub(super) fn fvb_traversal(&self, tc: &TypeChecker<'_>, e: E) -> R<u64> {
        fn visit(
            r: &Recording,
            tc: &TypeChecker<'_>,
            e: E,
            memo: &mut FxHashMap<E, u64>,
            active: &mut FxHashSet<E>,
        ) -> R<u64> {
            if !tc.env.store.has_fvar(e) {
                return Ok(0);
            }
            if let Some(&d) = memo.get(&e) {
                return Ok(d);
            }
            #[cfg(feature = "recorder-metrics")]
            super::metrics::update(|m| m.fvb_nodes += 1);
            if !active.insert(e) {
                return Err(KernelError::operational("cyclic free-variable type".into()));
            }
            let d = match tc.env.store.node(e) {
                ExprNode::FVar(_) => {
                    let info = r.free_variables.get(&e).ok_or_else(|| {
                        KernelError::operational(format!("unmapped kernel free variable {e}"))
                    })?;
                    let local = tc.env.store.local_decl(e).ok_or_else(|| {
                        KernelError::operational("missing free-variable declaration".into())
                    })?;
                    if local.value.is_some()
                        || local.ty != info.ty
                        || tc.env.store.lbr(info.ty) != 0
                    {
                        return Err(KernelError::operational(
                            "invalid carried free-variable type".into(),
                        ));
                    }
                    if visit(r, tc, info.ty, memo, active)? > info.level {
                        return Err(KernelError::operational(
                            "free-variable type exceeds its level".into(),
                        ));
                    }
                    info.level.checked_add(1).ok_or_else(|| {
                        KernelError::operational("free-variable bound overflow".into())
                    })?
                }
                ExprNode::App(a, b) | ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => {
                    visit(r, tc, a, memo, active)?.max(visit(r, tc, b, memo, active)?)
                }
                ExprNode::Let(a, b, c) => visit(r, tc, a, memo, active)?
                    .max(visit(r, tc, b, memo, active)?)
                    .max(visit(r, tc, c, memo, active)?),
                ExprNode::Proj(_, _, e) => visit(r, tc, e, memo, active)?,
                _ => 0,
            };
            active.remove(&e);
            memo.insert(e, d);
            Ok(d)
        }
        visit(
            self,
            tc,
            e,
            &mut FxHashMap::default(),
            &mut FxHashSet::default(),
        )
    }

    /// Explicitly register an ambient kernel variable, after registering any
    /// variables in its type. Live mappings cannot be reassigned.
    pub fn register_fvar(&mut self, tc: &TypeChecker<'_>, e: E, level: u64) -> R<()> {
        let local =
            tc.env.store.local_decl(e).ok_or_else(|| {
                KernelError::operational("expected a kernel free variable".into())
            })?;
        if local.value.is_some() {
            return Self::unsupported("let-bound free-variable registration");
        }
        if tc.env.store.lbr(local.ty) != 0 {
            return Err(KernelError::operational(
                "free-variable type has loose bound variables".into(),
            ));
        }
        level
            .checked_add(1)
            .ok_or_else(|| KernelError::operational("free-variable bound overflow".into()))?;
        if self.fvb(tc, local.ty)? > level {
            return Err(KernelError::operational(
                "free-variable type exceeds its level".into(),
            ));
        }
        Self::operation_scope(tc, &[local.ty], &[], Some(&self.scope))?;
        let info = FreeVariable {
            level,
            ty: local.ty,
        };
        match self.free_variables.get(&e) {
            Some(old) if *old == info => Ok(()),
            Some(_) => Err(KernelError::operational(
                "free-variable mapping is immutable".into(),
            )),
            None => {
                self.fvar_insert(e, info);
                Ok(())
            }
        }
    }

    /// Open the supplied term(s) with one new typed variable at their exact
    /// maximum fv-bound. The carried type must already fit below that bound.
    pub fn open_binder(&mut self, tc: &mut TypeChecker<'_>, ty: E, subjects: &[E]) -> R<(E, u64)> {
        self.open_subjects(tc, ty, subjects, false)
    }

    /// Each subject, including the carried types of its locals, lies below d.
    /// Thus a previously allocated witness at d is fresh for this opening.
    /// Explicit ambient variables and independently allocated family locals
    /// keep their kernel identities.
    pub(super) fn proof_binder(
        &mut self,
        tc: &mut TypeChecker<'_>,
        ty: E,
        subjects: &[E],
    ) -> R<(E, u64)> {
        self.open_subjects(tc, ty, subjects, self.certificate)
    }

    fn open_subjects(
        &mut self,
        tc: &mut TypeChecker<'_>,
        ty: E,
        subjects: &[E],
        share: bool,
    ) -> R<(E, u64)> {
        self.atomic(|r| {
            if subjects.is_empty() {
                return Err(KernelError::operational(
                    "binder opening needs a subject".into(),
                ));
            }
            let mut d = 0;
            for &e in subjects {
                d = d.max(r.fvb(tc, e)?);
            }
            if !share {
                return Ok((r.fresh(tc, ty, d)?, d));
            }
            r.validate_local_type(tc, ty, d)?;
            // The kernel local carries this exact raw type, interpreted in the
            // referring row's scope. Reuse the handle as well as the wire identity
            // so optional premises comparing expressions in one scope agree.
            let key = MemoKey {
                relation: "binder witness",
                scope: u32::MAX,
                source_scope: u32::MAX,
                args: [u64::from(ty), d].into_iter().collect(),
            };
            if let Some(&e) = r.memo.get(&key) {
                return Ok((e as E, d));
            }
            let e = r.allocate_local(tc, ty, d);
            r.opening_witnesses.insert(e);
            r.memo_insert(key, u64::from(e));
            Ok((e, d))
        })
    }

    pub(super) fn fresh(&mut self, tc: &mut TypeChecker<'_>, ty: E, d: u64) -> R<E> {
        self.validate_local_type(tc, ty, d)?;
        Ok(self.allocate_local(tc, ty, d))
    }

    fn validate_local_type(&self, tc: &TypeChecker<'_>, ty: E, d: u64) -> R<()> {
        // Validate before allocating a kernel local, and register before any
        // substitution or recursive inference can observe the new variable.
        if tc.env.store.lbr(ty) != 0 {
            return Err(KernelError::operational(
                "free-variable type has loose bound variables".into(),
            ));
        }
        d.checked_add(1)
            .ok_or_else(|| KernelError::operational("free-variable bound overflow".into()))?;
        if self.fvb(tc, ty)? > d {
            return Err(KernelError::operational(
                "free-variable type exceeds its level".into(),
            ));
        }
        Self::operation_scope(tc, &[ty], &[], Some(&self.scope))?;
        Ok(())
    }

    fn allocate_local(&mut self, tc: &mut TypeChecker<'_>, ty: E, d: u64) -> E {
        let e = tc.env.store.mk_fvar(ty, None);
        self.fvar_insert(e, FreeVariable { level: d, ty });
        e
    }
}
