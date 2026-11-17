//! Sequential admission ranks for a recording batch. This still produces scoped
//! arena-handle events; boundary hashes and axiom-set validity belong to later work.
use super::*;
use crate::env::{ConstInfo, ConstKind, Env};
use crate::tc::Options;
use vlean_cert::SlotKind;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedDeclaration {
    pub rank: u64,
    pub kind: SlotKind,
    pub lparams: Vec<N>,
    pub ty: E,
    pub value: Option<E>,
    /// Caller-owned axiom-set handle; materialization/checking must bind its contents.
    pub axioms: u64,
}

impl Recording {
    pub fn admissions(&self) -> &HashMap<N, AdmittedDeclaration> {
        &self.admissions
    }
    pub fn last_admission_rank(&self) -> u64 {
        self.last_admission_rank
    }

    /// Check and admit one declaration, then add it to the environment on success.
    /// A fresh checker resets search caches for each declaration while recording
    /// ranks/memos persist. Keep the kernel arena alive until materialization.
    pub fn admit_declaration(
        &mut self,
        env: &mut Env,
        c: ConstInfo,
        axioms: u64,
        opts: Options,
    ) -> R<u64> {
        if self.transaction_depth != 0 {
            return Err(KernelError(
                "admission publishing requires an outermost transaction".into(),
            ));
        }
        if self.admissions.contains_key(&c.name) || env.get(c.name).is_some() {
            return Err(KernelError(
                "constant already present in admission environment".into(),
            ));
        }
        if !matches!(
            c.kind,
            ConstKind::Axiom
                | ConstKind::Def { .. }
                | ConstKind::Thm { .. }
                | ConstKind::Opaque { .. }
        ) {
            return Self::unsupported("admission outside the base calculus");
        }
        let result = {
            let recording = std::mem::take(self);
            let mut tc = TypeChecker::with_recording(env, opts, recording);
            let result = tc.admit_recorded(&c, axioms);
            *self = tc.take_recording().expect("admission retains recording");
            result
        };
        if result.is_ok() {
            env.add(c);
        }
        result
    }

    pub(crate) fn emit_admission(
        &mut self,
        tc: &mut TypeChecker<'_>,
        c: &ConstInfo,
        axioms: u64,
    ) -> R<u64> {
        if self.admissions.contains_key(&c.name) {
            return Err(KernelError("duplicate recorded admission".into()));
        }
        let (name, kind, value) = match c.kind {
            ConstKind::Axiom => ("adm-axiom", SlotKind::Axiom, None),
            ConstKind::Def { value, .. } => ("adm-def", SlotKind::Definition, Some(value)),
            ConstKind::Thm { value } => ("adm-thm", SlotKind::Theorem, Some(value)),
            ConstKind::Opaque { value } => ("adm-opaque", SlotKind::Opaque, Some(value)),
            _ => return Self::unsupported("admission outside the base calculus"),
        };
        if tc.env.store.lbr(c.ty) != 0 || self.fvb(tc, c.ty)? != 0 {
            return Err(KernelError("open declaration type".into()));
        }
        let (s, sr) = self.infer(tc, c.ty, false)?;
        let (sort_l, red) = self.reduce(tc, s, true)?;
        let ExprNode::Sort(l) = tc.env.store.node(sort_l) else {
            return Err(KernelError("declaration type is not a type".into()));
        };
        let mut ps = vec![(0, sr)];
        self.optional_red(s, sort_l, red, 1, &mut ps)?;
        let mut fields = vec![
            ("c", c.name as u64),
            ("u", c.lparams.len() as u64),
            ("t", c.ty as u64),
            ("S", s as u64),
            ("sort_l", sort_l as u64),
            ("l", l as u64),
            ("ax", axioms),
        ];
        if let Some(v) = value {
            if tc.env.store.lbr(v) != 0 || self.fvb(tc, v)? != 0 {
                return Err(KernelError("open declaration value".into()));
            }
            let (vt, vr) = self.infer(tc, v, false)?;
            ps.push((2, vr));
            self.optional_eq(tc, vt, c.ty, 3, &mut ps)?;
            fields.extend([("v", v as u64), ("V", vt as u64)]);
        }
        if kind == SlotKind::Theorem {
            ps.push((4, self.level_leq(tc, l, 0, 0, 0)?));
            fields.push(("zero", 0));
        }
        // Previous admission is an ordering bound, not a fabricated rule premise.
        let rank = self.push_with_floor(name, &fields, &ps, true, self.last_admission_rank)?;
        self.admission_insert(
            c.name,
            AdmittedDeclaration {
                rank,
                kind,
                lparams: c.lparams.clone(),
                ty: c.ty,
                value,
                axioms,
            },
        );
        self.set_constant_rank(c.name, rank);
        self.last_admission_rank = rank;
        Ok(rank)
    }
}
