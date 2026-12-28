//! Optional observation of replay for the derivation registry and the untrusted cutter.
//! Observations never participate in a premise check.
use crate::{ranked, Certificate, Error, Result};
use std::cell::RefCell;
use vlean_cert::{Judgment, JudgmentKind};

#[derive(Clone, Copy, Debug)]
pub struct Edge {
    pub provider: usize,
    /// Ranked premise field to redirect when importing its provider.
    pub premise: Option<usize>,
}

#[derive(Default, Debug)]
pub struct RowDependencies {
    pub premises: Vec<Edge>,
    /// Ranked premises discharged by declaration imports, as (premise index, slot).
    /// A planner placing the provider in this proof must rebind the premise.
    pub imports: Vec<(usize, vlean_cert::Id)>,
    pub assumptions: Vec<(usize, Judgment)>,
    pub judgment: Option<Judgment>,
}

struct Observer {
    row: usize,
    rows: Vec<RowDependencies>,
}

thread_local! {
    static ACTIVE: RefCell<Option<Observer>> = const { RefCell::new(None) };
}

fn observe(f: impl FnOnce(&mut Observer)) {
    ACTIVE.with_borrow_mut(|state| {
        if let Some(s) = state {
            f(s)
        }
    });
}

pub(crate) fn row(i: usize) {
    observe(|s| s.row = i);
}

/// The current row read a fact that `row` provides, at a ranked premise field or without one.
pub(crate) fn provider(row: usize, premise: Option<usize>) {
    observe(|s| {
        s.rows[s.row].premises.push(Edge {
            provider: row,
            premise,
        });
    });
}

/// A ranked premise of the current row read an imported fact.
pub(crate) fn import(f: ranked::Fact, premise: usize) {
    observe(|s| {
        use ranked::Fact::*;
        let row = &mut s.rows[s.row];
        match f {
            ConstType(slot, ..)
            | ConstValue(slot, ..)
            | RecData(slot, ..)
            | RecK(slot, ..)
            | IndData(slot, ..)
            | CtorData(slot, ..) => row.imports.push((premise, slot)),
            _ => {
                if let Some(j) = opening(f) {
                    row.assumptions.push((premise, j));
                }
            }
        }
    });
}

pub(crate) fn conclusion(f: ranked::Fact) {
    // A boundary export requires eager-safe equality. Both modes may consume an
    // imported equality, so rank-zero uses still record their opening.
    if matches!(f, ranked::Fact::DefEq(_, _, 0)) {
        return;
    }
    observe(|s| s.rows[s.row].judgment = opening(f));
}

fn opening(f: ranked::Fact) -> Option<Judgment> {
    use ranked::Fact::*;
    let (kind, left, kl, right, kr) = match f {
        Check(a, b) => (JudgmentKind::Check, a, 0, b, 0),
        Infer(a, b) => (JudgmentKind::Infer, a, 0, b, 0),
        Red(a, b) => (JudgmentKind::Red, a, 0, b, 0),
        DefEq(a, b, _) => (JudgmentKind::DefEq, a, 0, b, 0),
        Leq(a, k, b, l) => (JudgmentKind::LvlLeq, a, k, b, l),
        _ => return None,
    };
    Some(Judgment {
        kind,
        left,
        right,
        kl,
        kr,
    })
}

/// Read the exact successful premise lookups, including conditional shortcuts.
/// Family seals and local declaration interfaces are outside the cut domain.
pub fn replay(c: &Certificate) -> Result<Vec<RowDependencies>> {
    crate::require(
        c.boundary.is_none() && c.exports.len() == 1,
        "expected ordinary single admission",
    )?;
    let admissions = c
        .rules
        .iter()
        .filter(|r| r.rule.starts_with("adm-"))
        .collect::<Vec<_>>();
    crate::require(
        admissions.len() == 1
            && matches!(
                admissions[0].rule.as_str(),
                "adm-axiom"
                    | "adm-thm"
                    | "adm-def"
                    | "adm-opaque"
                    | "adm-quot-type"
                    | "adm-quot-mk"
                    | "adm-quot-lift"
                    | "adm-quot-ind"
            ),
        "expected one plain admission",
    )?;
    observe_piece(c)
}

/// Observe the premise positions that actually consume rank-zero judgments during piece replay.
pub fn observe_piece(c: &Certificate) -> Result<Vec<RowDependencies>> {
    // Restore thread-local state even if a caller catches an unwinding replay.
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            ACTIVE.take();
        }
    }
    let _reset = Reset;
    ACTIVE.with_borrow_mut(|o| {
        *o = Some(Observer {
            rows: (0..c.rules.len())
                .map(|_| RowDependencies::default())
                .collect(),
            row: 0,
        });
    });
    let result = crate::check(c);
    let observations = ACTIVE
        .take()
        .ok_or_else(|| Error("missing replay observations".into()))?;
    result?;
    Ok(observations.rows)
}
