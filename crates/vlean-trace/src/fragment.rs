use crate::{
    env::ConstKind,
    tc::{KernelError, Stats},
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UnsupportedStep {
    Iota,
    Projection,
    NatLiteral,
    StringLiteral,
    NatOperation,
    Quotient,
    TheoremUnfolding,
    StructureEta,
    UnitLike,
    InductiveAdmission,
    NestedInductiveAdmission,
}
pub type UnsupportedCounts = BTreeMap<UnsupportedStep, u64>;

impl Stats {
    pub fn unsupported_steps(&self) -> UnsupportedCounts {
        use UnsupportedStep::*;
        let mut out = BTreeMap::new();
        for (kind, keys) in [
            (Iota, &["iota"][..]),
            (Projection, &["infer_projection", "proj"]),
            (
                NatLiteral,
                &[
                    "infer_nat_literal",
                    "expand_nat_literal",
                    "compare_nat_literal",
                ],
            ),
            (
                StringLiteral,
                &["infer_string_literal", "expand_string_literal"],
            ),
            (NatOperation, &["nat_op"]),
            (Quotient, &["quot"]),
            (StructureEta, &["eta_struct"]),
            (UnitLike, &["unit_like"]),
        ] {
            let count = keys
                .iter()
                .map(|key| self.counts.get(key).copied().unwrap_or(0))
                .sum();
            if count != 0 {
                out.insert(kind, count);
            }
        }
        if self.theorem_unfolds != 0 {
            out.insert(TheoremUnfolding, self.theorem_unfolds);
        }
        out
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FragmentStatus {
    Candidate,
    Unsupported,
    Rejected,
    Unchecked,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeclarationFragment {
    pub name: String,
    pub status: FragmentStatus,
    pub steps: UnsupportedCounts,
    pub error: Option<String>,
}
impl DeclarationFragment {
    pub(crate) fn simple(
        name: String,
        kind: &ConstKind,
        mut steps: UnsupportedCounts,
        result: &Result<(), KernelError>,
    ) -> Self {
        if matches!(kind, ConstKind::Quot(_)) {
            *steps.entry(UnsupportedStep::Quotient).or_default() += 1;
        }
        let status = if result.is_err() {
            FragmentStatus::Rejected
        } else if steps.is_empty() {
            FragmentStatus::Candidate
        } else {
            FragmentStatus::Unsupported
        };
        Self {
            name,
            status,
            steps,
            error: result.as_ref().err().map(|e| e.0.clone()),
        }
    }
}
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FragmentReport {
    pub version: u32,
    pub declarations: Vec<DeclarationFragment>,
}
impl FragmentReport {
    pub fn count(&self, status: FragmentStatus) -> usize {
        self.declarations
            .iter()
            .filter(|d| d.status == status)
            .count()
    }
}

thread_local! {
    static GAPS: std::cell::RefCell<Option<std::collections::BTreeSet<&'static str>>> = const { std::cell::RefCell::new(None) };
}

pub(crate) fn observe_gap(step: &'static str) {
    GAPS.with_borrow_mut(|gaps| {
        if let Some(gaps) = gaps {
            gaps.insert(step);
        }
    });
}

pub fn observed_gaps<T>(f: impl FnOnce() -> T) -> (T, std::collections::BTreeSet<&'static str>) {
    GAPS.set(Some(Default::default()));
    let result = f();
    (result, GAPS.take().unwrap())
}

thread_local! {
    static ALL_STEPS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}
pub(crate) fn observe_kernel_step(step: &'static str) {
    if ALL_STEPS.get() {
        observe_gap(step);
    }
}
pub fn observed_kernel_steps<T>(
    f: impl FnOnce() -> T,
) -> (T, std::collections::BTreeSet<&'static str>) {
    ALL_STEPS.set(true);
    let result = observed_gaps(f);
    ALL_STEPS.set(false);
    result
}
