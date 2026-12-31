//! Sequential admission ranks for a recording batch. Events stay scoped arena handles; boundary
//! hashes and axiom sets are bound by the materializer (`crate::certificate`).
use super::*;
use crate::env::{ConstInfo, ConstKind, Env};
use crate::tc::Options;
use vlean_cert::SlotKind;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedDeclaration {
    pub rank: u64,
    pub private: bool,
    pub kind: SlotKind,
    pub lparams: Vec<N>,
    pub ty: E,
    /// Original export value, also used to detect changes between admissions.
    pub value: Option<E>,
    /// Proof checked by the certificate when its universe spelling differs.
    pub proof_override: Option<E>,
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

    pub(crate) fn validate_retained_arena(&self, env: &Env) -> R<()> {
        if self
            .arena_retention
            .as_ref()
            .is_some_and(|stamp| !env.store.retains(stamp))
        {
            return Err(KernelError::operational(
                "recording arena was rolled back, shrunk, or replaced before materialization"
                    .into(),
            ));
        }
        Ok(())
    }

    /// Check and admit one declaration, then add it to the environment on success.
    /// A fresh checker resets search caches for each declaration while recording
    /// ranks/memos persist. Keep the kernel arena alive until materialization;
    /// later admissions reject arena rollback, shrinkage, or replacement.
    pub fn admit_declaration(
        &mut self,
        env: &mut Env,
        c: ConstInfo,
        axioms: u64,
        opts: Options,
    ) -> R<u64> {
        if self.transaction_depth != 0 {
            return Err(KernelError::operational(
                "admission publishing requires an outermost transaction".into(),
            ));
        }
        if self
            .arena_retention
            .as_ref()
            .is_some_and(|stamp| !env.store.retains(stamp))
        {
            return Err(KernelError::operational(
                "recording arena was rolled back, shrunk, or replaced between admissions".into(),
            ));
        }
        if self.admissions.contains_key(&c.name) || env.get(c.name).is_some() {
            return Err(KernelError::operational(
                "constant already present in admission environment".into(),
            ));
        }
        if !matches!(
            c.kind,
            ConstKind::Axiom
                | ConstKind::Def { .. }
                | ConstKind::Thm { .. }
                | ConstKind::Opaque { .. }
                | ConstKind::Quot(_)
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
            self.arena_retention = Some(env.store.retention_stamp());
        }
        result
    }

    pub(super) fn require_public_slot(&self, name: N) -> R<()> {
        if self.admissions.get(&name).is_some_and(|slot| slot.private) {
            return Self::unsupported("rule needs a public declaration slot");
        }
        Ok(())
    }

    /// Refuse a closed term that names a private slot, as a constant or a projection owner.
    pub(super) fn require_private_free(&self, tc: &TypeChecker<'_>, e: E) -> R<()> {
        let mut pending = vec![e];
        let mut seen = std::collections::HashSet::new();
        while let Some(e) = pending.pop() {
            if !seen.insert(e) {
                continue;
            }
            match tc.env.store.node(e) {
                ExprNode::Const(name, _) => self.require_public_slot(name)?,
                ExprNode::Proj(name, _, x) => {
                    self.require_public_slot(name)?;
                    pending.push(x);
                }
                ExprNode::App(a, b) | ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => {
                    pending.extend([a, b]);
                }
                ExprNode::Let(a, b, c) => pending.extend([a, b, c]),
                _ => {}
            }
        }
        Ok(())
    }

    pub(super) fn constant_fact_rank(&self, c: &ConstInfo) -> R<u64> {
        let Some(admitted) = self.admissions.get(&c.name) else {
            if self.constant_ranks.contains_key(&c.name) {
                return Err(KernelError::operational(
                    "constant rank has no admission provider".into(),
                ));
            }
            return Ok(0);
        };
        let (kind, value) = match c.kind {
            ConstKind::Axiom => (SlotKind::Axiom, None),
            ConstKind::Def { value, .. } => (SlotKind::Definition, Some(value)),
            ConstKind::Thm { value } => (SlotKind::Theorem, Some(value)),
            ConstKind::ReplacedThm => {
                return Err(KernelError::operational(
                    "a theorem without a proof was admitted".into(),
                ))
            }
            ConstKind::Opaque { value } => (SlotKind::Opaque, Some(value)),
            ConstKind::Induct { .. } => (SlotKind::Inductive, None),
            ConstKind::Ctor { .. } => (SlotKind::Constructor, None),
            ConstKind::Rec { .. } => (SlotKind::Recursor, None),
            ConstKind::Quot(k) => (k.slot_kind(), None),
        };
        if admitted.ty != c.ty
            || admitted.lparams != c.lparams
            || admitted.kind != kind
            || admitted.value != value
            || self.constant_ranks.get(&c.name) != Some(&admitted.rank)
        {
            return Err(KernelError::operational(
                "admitted constant interface changed".into(),
            ));
        }
        Ok(admitted.rank)
    }

    pub(crate) fn admit_empty_inductive(
        &mut self,
        env: &mut Env,
        ind: ConstInfo,
        rec: ConstInfo,
        opts: Options,
    ) -> R<()> {
        self.validate_retained_arena(env)?;
        if !matches!(
            ind.kind,
            ConstKind::Induct {
                num_params: 0,
                num_indices: 0,
                num_nested: 0,
                ..
            }
        ) || !matches!(env.store.node(ind.ty), ExprNode::Sort(_))
        {
            return Self::unsupported("inductive admission requires a constructor-free sort");
        }
        if env.get(ind.name).is_some() || env.get(rec.name).is_some() {
            return Self::unsupported("constructor-free inductive member name already present");
        }
        let result = self.atomic(|r| {
            r.set_scope(rec.lparams.clone());
            let levels: Vec<_> = rec
                .lparams
                .iter()
                .skip(1)
                .map(|&p| env.store.levels.param(p))
                .collect();
            let mut tc = TypeChecker::new(env, opts);
            r.record_level_params(&tc, &levels, 1)?;
            let first = r
                .last_admission_rank
                .checked_add(1)
                .ok_or_else(|| KernelError::operational("emission rank overflow".into()))?;
            let stages = r.stage_members(
                &mut tc,
                0,
                first,
                &[
                    (std::slice::from_ref(&ind), SlotKind::Inductive),
                    (std::slice::from_ref(&rec), SlotKind::Recursor),
                ],
                false,
            )?;
            let (sort, proof) = r.check_recursor_type(&mut tc, rec.ty)?;
            let rank = r.push_with_floor(
                "adm-empty",
                &[
                    ("c", ind.name as u64),
                    ("r", rec.name as u64),
                    ("first", first),
                    ("rec_S", sort as u64),
                ],
                &[(0, proof)],
                true,
                r.last_admission_rank,
            )?;
            r.seal_stages(&tc, 0, first, rank, stages)?;
            env.consts.remove(&ind.name);
            env.consts.remove(&rec.name);
            crate::inductive::add_inductive(
                env,
                opts,
                vec![ind.clone()],
                vec![],
                vec![rec.clone()],
            )?;
            r.publish_admission(
                &ind,
                SlotKind::Inductive,
                None,
                ind.name as u64,
                rank,
                false,
            );
            r.publish_admission(&rec, SlotKind::Recursor, None, rec.name as u64, rank, false);
            Ok(())
        });
        if result.is_err() {
            env.consts.remove(&ind.name);
            env.consts.remove(&rec.name);
        }
        // Only our own block check could have rolled back after validation.
        self.arena_retention = Some(env.store.retention_stamp());
        result
    }

    pub(crate) fn emit_admission(
        &mut self,
        tc: &mut TypeChecker<'_>,
        c: &ConstInfo,
        axioms: u64,
    ) -> R<u64> {
        // The original declaration has already passed check_simple_core. A theorem
        // commits to its statement, so a separately checked proof can avoid an
        // expensive conversion at the end of admission (DESIGN.md sections 5–6).
        if self.certificate && !tc.opts.unfold_theorems {
            if let Some(proof) = aligned_proof(tc, c)? {
                let candidate = ConstInfo {
                    kind: ConstKind::Thm { value: proof },
                    ..c.clone()
                };
                if tc.oracle(|other| other.check_simple(&candidate)).is_ok() {
                    if let Some(rank) =
                        self.alternative(|r| r.emit_with_proof(tc, c, axioms, Some(proof)))?
                    {
                        return Ok(rank);
                    }
                }
            }
        }
        self.emit_with_proof(tc, c, axioms, None)
    }

    fn emit_with_proof(
        &mut self,
        tc: &mut TypeChecker<'_>,
        c: &ConstInfo,
        axioms: u64,
        proof: Option<E>,
    ) -> R<u64> {
        if self.admissions.contains_key(&c.name) {
            return Err(KernelError::operational(
                "duplicate recorded admission".into(),
            ));
        }
        if let ConstKind::Quot(k) = c.kind {
            let name = match k {
                crate::env::QuotKind::Type => "adm-quot-type",
                crate::env::QuotKind::Ctor => "adm-quot-mk",
                crate::env::QuotKind::Lift => "adm-quot-lift",
                crate::env::QuotKind::Ind => "adm-quot-ind",
            };
            let eq = tc
                .env
                .prims
                .eq
                .and_then(|n| tc.env.get(n))
                .ok_or_else(|| KernelError::operational("Eq missing".into()))?;
            let eq_rank = self.constant_fact_rank(eq)?;
            let eq_name = eq.name;
            let (sort, check) = self.infer(tc, c.ty, false)?;
            let mut fields = vec![
                ("c", c.name as u64),
                ("eq", eq_name as u64),
                ("S", sort as u64),
            ];
            let mut premises = vec![(0, eq_rank), (1, check)];
            if k == crate::env::QuotKind::Lift {
                let mk = tc
                    .env
                    .prims
                    .quot_mk
                    .and_then(|n| tc.env.get(n))
                    .filter(|c| matches!(c.kind, ConstKind::Quot(crate::env::QuotKind::Ctor)))
                    .ok_or_else(|| KernelError::operational("Quot.lift requires Quot.mk".into()))?;
                fields.push(("k", mk.name as u64));
                premises.push((2, self.constant_fact_rank(mk)?));
            }
            let rank =
                self.push_with_floor(name, &fields, &premises, true, self.last_admission_rank)?;
            self.publish_admission(c, k.slot_kind(), None, axioms, rank, false);
            return Ok(rank);
        }
        let (name, kind, value) = match c.kind {
            ConstKind::Axiom => ("adm-axiom", SlotKind::Axiom, None),
            ConstKind::Def { value, .. } => ("adm-def", SlotKind::Definition, Some(value)),
            ConstKind::Thm { value } => ("adm-thm", SlotKind::Theorem, Some(value)),
            ConstKind::Opaque { value } => ("adm-opaque", SlotKind::Opaque, Some(value)),
            _ => return Self::unsupported("admission outside the base calculus"),
        };
        if tc.env.store.lbr(c.ty) != 0 || self.fvb(tc, c.ty)? != 0 {
            return Err(KernelError::operational("open declaration type".into()));
        }
        let (s, sr) = self.infer(tc, c.ty, false)?;
        let (sort_l, red) = self.reduce(tc, s, true)?;
        let ExprNode::Sort(l) = tc.env.store.node(sort_l) else {
            return Err(KernelError::operational(
                "declaration type is not a type".into(),
            ));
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
        if let Some(v) = proof.or(value) {
            if tc.env.store.lbr(v) != 0 || self.fvb(tc, v)? != 0 {
                return Err(KernelError::operational("open declaration value".into()));
            }
            let (vt, vr) = self.infer(tc, v, false)?;
            ps.push((2, vr));
            self.optional_eq(tc, vt, c.ty, 3, &mut ps)?;
            fields.extend([("v", v as u64), ("V", vt as u64)]);
        }
        // `add_theorem` requires `is_prop(type)`: the level `normalizes_to_zero`.
        if kind == SlotKind::Theorem && !tc.normalizes_to_zero(l) {
            return Err(KernelError::operational(
                "theorem type is not a proposition".into(),
            ));
        }
        // Previous admission is an ordering bound, not a fabricated rule premise.
        let rank = self.push_with_floor(name, &fields, &ps, true, self.last_admission_rank)?;
        self.publish_admission(c, kind, proof.or(value), axioms, rank, false);
        Ok(rank)
    }

    /// Admit a nested block that the Lean nested rule certifies (`crate::nested_public`): its
    /// admission span opens at the next free rank `first`, and each member is admitted at
    /// `q = first + 1`, where the seal's publication rows install it. The block's rows are
    /// emitted from its certificate when the batch is materialized. Returns `(first, q)`.
    pub(crate) fn admit_nested_members(
        &mut self,
        env: &Env,
        members: &[(&ConstInfo, SlotKind)],
    ) -> R<(u64, u64)> {
        // The kernel's native nested check discards only its own scratch suffix of the arena;
        // its rollback advances the arena generation while every earlier recorder handle
        // survives.
        if self.arena_retention.is_some() {
            self.arena_retention = Some(env.store.retention_stamp());
        }
        let used = self
            .rules
            .iter()
            .filter_map(|r| r.instance.rank)
            .max()
            .unwrap_or(0)
            .max(self.last_admission_rank);
        let overflow = || KernelError::operational("emission rank overflow".into());
        let first = used.checked_add(1).ok_or_else(overflow)?;
        let q = first.checked_add(1).ok_or_else(overflow)?;
        for (member, kind) in members {
            self.publish_admission(member, kind.clone(), None, member.name as u64, q, false);
        }
        Ok((first, q))
    }

    pub(super) fn publish_admission(
        &mut self,
        c: &ConstInfo,
        kind: SlotKind,
        value: Option<E>,
        axioms: u64,
        rank: u64,
        private: bool,
    ) {
        let (value, proof_override) = match c.kind {
            ConstKind::Thm { value: original } => {
                (Some(original), value.filter(|&v| v != original))
            }
            _ => (value, None),
        };
        self.admission_insert(
            c.name,
            AdmittedDeclaration {
                rank,
                private,
                kind,
                lparams: c.lparams.clone(),
                ty: c.ty,
                value,
                proof_override,
                axioms,
            },
        );
        self.set_constant_rank(c.name, rank);
        self.last_admission_rank = rank;
    }
}

/// A proof concluding in F.{max v u} can force the recorder to unfold F and
/// its entire implementation when the statement says F.{max u v}. Try using
/// the statement's spelling throughout the proof. Only direct universe arguments
/// change. The declaration, its statement and all constant references stay put.
fn aligned_proof(tc: &mut TypeChecker<'_>, c: &ConstInfo) -> R<Option<E>> {
    let ConstKind::Thm { value } = c.kind else {
        return Ok(None);
    };
    if c.lparams.len() < 2 {
        return Ok(None);
    }
    let store = &mut tc.env.store;
    let mut ty = c.ty;
    while let ExprNode::Pi(_, body) = store.node(ty) {
        ty = body;
    }
    let ExprNode::Const(head, us) = store.node(store.app_fn(ty)) else {
        return Ok(None);
    };
    // Other heads already have a cheap universe-congruence witness.
    if !matches!(
        tc.env.consts.get(&head).map(|h| &h.kind),
        Some(ConstKind::Def { .. })
    ) {
        return Ok(None);
    }
    let &[target] = store.llist(us) else {
        return Ok(None);
    };
    let LevelNode::Max(u, v) = store.levels.node(target) else {
        return Ok(None);
    };
    if u == v
        || !matches!(
            (store.levels.node(u), store.levels.node(v)),
            (LevelNode::Param(_), LevelNode::Param(_))
        )
    {
        return Ok(None);
    }
    let mut tail = value;
    while let ExprNode::Lam(_, body) | ExprNode::Let(_, _, body) = store.node(tail) {
        tail = body;
    }
    let ExprNode::Const(_, levels) = store.node(store.app_fn(tail)) else {
        return Ok(None);
    };
    let &[source] = store.llist(levels) else {
        return Ok(None);
    };
    if store.levels.node(source) != LevelNode::Max(v, u) {
        return Ok(None);
    }
    let proof = store.replace_subterms(value, |st, e| {
        if !st.has_lparam(e) {
            return Ok(Some(e));
        }
        Ok(match st.node(e) {
            ExprNode::Sort(l) if l == source => Some(st.sort(target)),
            ExprNode::Const(n, ls) if st.llist(ls).contains(&source) => {
                let mut ls = st.llist(ls).to_vec();
                for l in &mut ls {
                    if *l == source {
                        *l = target;
                    }
                }
                Some(st.cnst(n, &ls))
            }
            _ => None,
        })
    })?;
    Ok(Some(proof))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn environment() -> Env {
        crate::env::Env::default()
    }
    fn opts() -> Options {
        Options {
            unfold_theorems: false,
        }
    }
    #[test]
    fn rank_overflow_is_rejected_without_publishing_or_consuming_a_rank() {
        let mut env = environment();
        let prop = env.store.sort(0);
        let mut r = Recording::new();
        let before = r.clone();
        assert!(r
            .push_with_floor(
                "infer-check",
                &[("e", 0), ("T", 0)],
                &[(0, u64::MAX)],
                true,
                0
            )
            .unwrap_err()
            .0
            .contains("overflow"));
        assert_eq!(r, before);
        r.last_admission_rank = u64::MAX;
        let before = r.clone();
        let c = ConstInfo {
            name: 1,
            lparams: vec![],
            ty: prop,
            kind: ConstKind::Axiom,
        };
        assert!(r
            .admit_declaration(&mut env, c.clone(), 1, opts())
            .unwrap_err()
            .0
            .contains("overflow"));
        assert_eq!(r, before);
        assert!(env.get(1).is_none());
        r.last_admission_rank = 0;
        assert_eq!(r.admit_declaration(&mut env, c, 1, opts()).unwrap(), 2);
    }
    #[test]
    fn nested_rollback_restores_admission_metadata_and_ordering_bound() {
        let mut env = environment();
        let prop = env.store.sort(0);
        let mut tc = TypeChecker::new(&mut env, opts());
        let mut r = Recording::new();
        let before = r.clone();
        let result: R<()> = r.attempt(|r| {
            let c = ConstInfo {
                name: 1,
                lparams: vec![],
                ty: prop,
                kind: ConstKind::Axiom,
            };
            assert_eq!(r.emit_admission(&mut tc, &c, 1)?, 2);
            r.attempt(|r| {
                let c = ConstInfo {
                    name: 2,
                    lparams: vec![],
                    ty: prop,
                    kind: ConstKind::Axiom,
                };
                assert_eq!(r.emit_admission(&mut tc, &c, 2)?, 3);
                Ok(())
            })?;
            Err(KernelError::operational("discard both admissions".into()))
        });
        assert!(result.is_err());
        assert_eq!(r, before);
        let result: R<()> = r.attempt(|r| {
            let c = ConstInfo {
                name: 1,
                lparams: vec![],
                ty: prop,
                kind: ConstKind::Axiom,
            };
            assert!(r
                .admit_declaration(tc.env, c, 1, opts())
                .unwrap_err()
                .0
                .contains("outermost"));
            Ok(())
        });
        result.unwrap();
        assert_eq!(r, before);
        assert!(tc.env.get(1).is_none());
    }
}
