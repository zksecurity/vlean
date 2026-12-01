use super::*;
use std::collections::HashSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FreeVariable {
    pub level: u64,
    pub ty: E,
}

impl Recording {
    pub fn fvb(&self, tc: &TypeChecker<'_>, e: E) -> R<u64> {
        #[cfg(feature = "recorder-metrics")]
        super::metrics::update(|m| m.fvb_calls += 1);
        fn visit(
            r: &Recording,
            tc: &TypeChecker<'_>,
            e: E,
            memo: &mut HashMap<E, u64>,
            active: &mut HashSet<E>,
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
        #[cfg(feature = "recorder-metrics")]
        let start = std::time::Instant::now();
        let result = visit(self, tc, e, &mut HashMap::new(), &mut HashSet::new());
        #[cfg(feature = "recorder-metrics")]
        crate::emission::metrics::update(|m| m.fvb_ns += start.elapsed().as_nanos() as u64);
        result
    }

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

    pub fn open_binder(&mut self, tc: &mut TypeChecker<'_>, ty: E, subjects: &[E]) -> R<(E, u64)> {
        self.open_subjects(tc, ty, subjects, false)
    }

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
            let key = MemoKey {
                relation: "binder witness",
                scope: Vec::new(),
                source_scope: Vec::new(),
                args: vec![u64::from(ty), d],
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
