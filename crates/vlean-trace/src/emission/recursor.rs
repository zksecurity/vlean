use super::*;
use crate::env::ConstInfo;
use vlean_cert::SlotKind;

pub(super) type Row = Vec<(&'static str, u64)>;

pub(super) struct ComputationProof {
    pub row: Row,
    pub premises: Vec<(usize, u64)>,
}

pub(super) struct Computation<'a> {
    pub head: E,
    pub prefix: &'a [E],
    pub indices: &'a [E],
    pub major: E,
    pub binders: &'a [E],
    pub rhs: E,
}

impl Recording {
    /// Expose the exact member interfaces for typing below the seal. Publication must discharge
    /// each staged slot. The rows have no constant values or recursor reduction metadata.
    pub(super) fn stage_members(
        &mut self,
        tc: &mut TypeChecker<'_>,
        owner: u64,
        first: u64,
        groups: &[(&[ConstInfo], SlotKind)],
        private: bool,
    ) -> R<Vec<usize>> {
        let mut stages = Vec::new();
        for (group, kind) in groups {
            for member in *group {
                stages.push(self.rules.len());
                let rank = self.push_with_floor(
                    "nested-stage",
                    &[
                        ("block", owner),
                        ("c", member.name as u64),
                        ("first", first),
                        ("last", 0),
                    ],
                    &[],
                    true,
                    first,
                )?;
                self.publish_admission(
                    member,
                    kind.clone(),
                    None,
                    member.name as u64,
                    rank,
                    private,
                );
                tc.env.add(member.clone());
            }
        }
        Ok(stages)
    }

    pub(super) fn seal_stages(
        &mut self,
        tc: &TypeChecker<'_>,
        owner: u64,
        first: u64,
        last: u64,
        stages: impl IntoIterator<Item = usize>,
    ) -> R<()> {
        for stage in stages {
            self.rules[stage]
                .instance
                .fields
                .insert("last".into(), Field::Integer(last));
        }
        self.provide_structural(
            tc,
            "admission-span",
            &[("owner", owner), ("first", first), ("last", last)],
        )
    }

    /// `check_recursors` (1): the generated recursor type checks against the staged members.
    /// Under the lenient `ForgeRecursorChecks` switch, a type that does not check cites rank 1
    /// at `Sort 0`, as a prover that cannot derive the premise would write it.
    pub(super) fn check_recursor_type(&mut self, tc: &mut TypeChecker<'_>, ty: E) -> R<(E, u64)> {
        match self.forgeable(|r| r.infer(tc, ty, false))? {
            Some(checked) => Ok(checked),
            None => Ok((tc.env.store.sort(crate::level::ZERO), 1)),
        }
    }

    /// Run a generated recursor check. Under the lenient `ForgeRecursorChecks` switch a check
    /// that cannot be derived is rolled back and reported as `None`.
    pub(super) fn forgeable<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<Option<T>> {
        if crate::lenient::skip(crate::lenient::Check::ForgeRecursorChecks) {
            Ok(self.attempt(f).ok())
        } else {
            f(self).map(Some)
        }
    }

    /// Bind the kernel's two infer calls to the generated constructor application and to its
    /// iota reduct. The instantiated RHS beta-reduces to an application headed by a minor local.
    pub(super) fn recursor_computation(
        &mut self,
        tc: &mut TypeChecker<'_>,
        comp: Computation<'_>,
    ) -> R<ComputationProof> {
        let Computation {
            head,
            prefix,
            indices,
            major,
            binders,
            rhs,
        } = comp;
        let ExprNode::Const(_, us) = tc.env.store.node(head) else {
            unreachable!("generated recursor constant");
        };
        let levels = tc.env.store.llist(us).to_vec();
        let scope = self.scope.clone();
        let applied = self.apps(tc, head, prefix)?;
        let at_indices = self.apps(tc, applied, indices)?;
        let lhs = tc.env.store.app(at_indices, major);
        let shifted = self.instantiate_lparams_simplifying(tc, rhs, &scope, &levels)?;
        let tail = self.binder_tail(tc, shifted, binders.len(), false)?;
        let reversed = self.reverse(tc, binders)?;
        let reduct = self.instantiate(tc, tail, &reversed, 0)?;
        let (expected, expected_rank) = self.infer(tc, lhs, true)?;
        let (actual, actual_rank) = self.infer(tc, reduct, true)?;
        let mut premises = vec![(0, expected_rank), (1, actual_rank)];
        self.optional_eq(tc, actual, expected, 2, &mut premises)?;
        let row = vec![
            ("rec", head as u64),
            ("prefix", self.expression_array(prefix)),
            ("rec_applied", applied as u64),
            ("indices", self.expression_array(indices)),
            ("major", major as u64),
            ("at_indices", at_indices as u64),
            ("lhs", lhs as u64),
            ("rhs", rhs as u64),
            ("rhs_shifted", shifted as u64),
            ("rhs_tail", tail as u64),
            ("binders", self.expression_array(binders)),
            ("reversed", self.expression_array(&reversed)),
            ("reduct", reduct as u64),
            ("actual", actual as u64),
            ("expected", expected as u64),
        ];
        Ok(ComputationProof { row, premises })
    }
}
