use super::*;
use crate::{
    env::{ConstInfo, ConstKind, Env},
    tc::Options,
};
use vlean_cert::SlotKind;

impl Recording {
    pub(super) fn record_level_params(&mut self, levels: &[L], start: u64) -> R<u64> {
        let array = self.level_array(levels);
        let mut us = array;
        while let Some((p, u)) = self.level_arrays[us as usize] {
            self.structural(
                "lparams-snoc",
                &[("us", us), ("start", start), ("p", p), ("u", u as u64)],
            )?;
            us = p;
        }
        self.structural("lparams-nil", &[("us", us), ("start", start)])?;
        Ok(array)
    }

    pub(crate) fn admit_direct_inductive(
        &mut self,
        env: &mut Env,
        ind: &ConstInfo,
        ctors: Vec<ConstInfo>,
        rec: &ConstInfo,
        opts: Options,
    ) -> R<()> {
        self.validate_retained_arena(env)?;
        let ConstKind::Induct {
            num_params: 0,
            num_indices: 0,
            num_nested: 0,
            ctors: names,
            ..
        } = &ind.kind
        else {
            return Self::unsupported(
                "direct inductive admission requires zero parameters and indices",
            );
        };
        let ExprNode::Sort(sort) = env.store.node(ind.ty) else {
            return Self::unsupported("direct inductive type must be a sort");
        };
        let ConstKind::Rec { rules, .. } = &rec.kind else {
            return Self::unsupported("missing direct inductive recursor");
        };
        if ctors.len() != names.len() || rules.len() != ctors.len() || ctors.is_empty() {
            return Self::unsupported("direct inductive member counts or universe scopes");
        }
        let result = self.atomic(|r| {
            r.set_scope(ind.lparams.clone());
            let original: Vec<_> = ind
                .lparams
                .iter()
                .map(|&p| env.store.levels.param(p))
                .collect();
            let levels = r.record_level_params(&original, 0)?;
            let self_ty = env.store.cnst(ind.name, &original);
            let unary_ty = env.store.pi(self_ty, self_ty);
            if ctors.iter().any(|c| c.ty != self_ty && c.ty != unary_ty) {
                return Self::unsupported(
                    "expected a nullary or unary direct-recursive constructor",
                );
            }
            let tc = TypeChecker::new(env, opts);
            let prop = if r.sign(&tc, sort, true)? {
                false
            } else if r.sign(&tc, sort, false)? {
                true
            } else {
                return Self::unsupported(
                    "direct inductive requires a positive or zero result universe",
                );
            };
            let shift = usize::from(!prop || ctors.len() == 1);
            if rec.lparams.len() != ind.lparams.len() + shift {
                return Self::unsupported("direct recursor elimination universe");
            }
            r.set_scope(rec.lparams.clone());
            let rec_levels: Vec<_> = rec
                .lparams
                .iter()
                .map(|&p| env.store.levels.param(p))
                .collect();
            let rec_const = env.store.cnst(rec.name, &rec_levels);
            r.record_level_params(&rec_levels, 0)?;
            r.record_level_params(&rec_levels[shift..], shift as u64)?;
            let constants: Vec<_> = names
                .iter()
                .map(|&n| env.store.cnst(n, &rec_levels[shift..]))
                .collect();
            let bodies: Vec<_> = rules.iter().map(|rule| rule.rhs).collect();
            let ctors_id = r.expression_array(&constants);
            let rules_id = r.expression_array(&bodies);
            let tc = TypeChecker::new(env, opts);
            for (j, (&entry, rule)) in constants.iter().zip(rules).enumerate() {
                r.get_expr(ctors_id, j, entry)?;
                let tail = r.record_lam_prefix(&tc, rec.ty, rule.rhs, ctors.len() as u64 + 1)?;
                if rule.nfields == 1 {
                    let ExprNode::Lam(_, body) = tc.env.store.node(tail) else {
                        return Self::unsupported("recursive constructor rule field binder");
                    };
                    let ExprNode::App(_, call) = tc.env.store.node(body) else {
                        return Self::unsupported("recursive constructor rule application");
                    };
                    r.record_bvar_app(&tc, call, rec_const, ctors.len() as u64 + 2)?;
                }
            }
            let rank = r.push_with_floor(
                if prop {
                    "adm-direct-prop"
                } else {
                    "adm-direct"
                },
                &[
                    ("c", ind.name as u64),
                    ("r", rec.name as u64),
                    ("ctors", ctors_id),
                    ("rules", rules_id),
                    ("levels", levels),
                    ("rec", rec_const as u64),
                ],
                &[],
                true,
                r.last_admission_rank,
            )?;
            r.rules
                .last_mut()
                .expect("just emitted admission")
                .source_scope = Some(ind.lparams.clone());
            // Native admission is last so a witness failure never leaves members installed.
            crate::inductive::add_inductive(
                env,
                opts,
                vec![ind.clone()],
                ctors.clone(),
                vec![rec.clone()],
            )?;
            r.publish_admission(ind, SlotKind::Inductive, None, ind.name as u64, rank);
            for ctor in &ctors {
                r.publish_admission(ctor, SlotKind::Constructor, None, ctor.name as u64, rank);
            }
            r.publish_admission(rec, SlotKind::Recursor, None, rec.name as u64, rank);
            Ok(())
        });
        self.arena_retention = Some(env.store.retention_stamp());
        result
    }

    fn record_lam_prefix(&mut self, tc: &TypeChecker<'_>, mut t: E, mut e: E, n: u64) -> R<E> {
        let mut frames = Vec::new();
        for n in (1..=n).rev() {
            let (ExprNode::Pi(td, tb), ExprNode::Lam(ed, eb)) =
                (tc.env.store.node(t), tc.env.store.node(e))
            else {
                return Self::unsupported("recursor rule lambda prefix");
            };
            if td != ed {
                return Self::unsupported("recursor rule binder domain");
            }
            frames.push((t, e, tb, eb, n));
            t = tb;
            e = eb;
        }
        self.structural("lam-prefix-nil", &[("t", t as u64), ("e", e as u64)])?;
        for (t, lam, tb, eb, n) in frames.into_iter().rev() {
            self.structural(
                "lam-prefix-step",
                &[
                    ("t", t as u64),
                    ("e", lam as u64),
                    ("t_body", tb as u64),
                    ("e_body", eb as u64),
                    ("n", n),
                    ("tail", e as u64),
                ],
            )?;
        }
        Ok(e)
    }

    fn record_bvar_app(&mut self, tc: &TypeChecker<'_>, mut e: E, head: E, n: u64) -> R<()> {
        for i in 0..n {
            let ExprNode::App(f, a) = tc.env.store.node(e) else {
                return Self::unsupported("recursor recursive call spine");
            };
            if !matches!(tc.env.store.node(a), ExprNode::BVar(j) if u64::from(j) == i) {
                return Self::unsupported("recursor recursive call argument");
            }
            self.structural(
                "bvar-app-snoc",
                &[
                    ("e", e as u64),
                    ("f", f as u64),
                    ("head", head as u64),
                    ("index", i),
                    ("n", n - i),
                ],
            )?;
            e = f;
        }
        if e != head {
            return Self::unsupported("recursor recursive call head");
        }
        self.structural("bvar-app-nil", &[("head", head as u64), ("index", n)])
    }
}
