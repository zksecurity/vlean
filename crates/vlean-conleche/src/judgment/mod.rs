//! Derivation trees and checkers of the auxiliary judgments of the nested rule
//! (`fv/Spec/Rules/Families/NestedPublic*.lean`, `NestedLiteral.lean`).
//!
//! One enum variant per Lean constructor, carrying the constructor's arguments that the judged
//! values do not determine, in the Lean order. A checker receives the judged values (the
//! judgment's indices) and a tree, and checks exactly that constructor's premises; it never
//! searches. A failing premise is reported as `PremiseId::J(judgment, constructor, premise)` with
//! the Lean names (`conclusion` when the judged values do not have the constructor's form).

// The trees keep each Lean constructor's arguments inline, in the Lean order.
#![allow(clippy::large_enum_variant)]

pub mod apart;
pub mod compare;
pub mod infer;
pub mod norm;
pub mod observe;
pub mod readings;
pub mod select;
pub mod stream;
pub mod walk;

use crate::context::{Context, Environment};
use crate::env::Env;
use crate::premise::PremiseId;
use crate::Name;

/// The fixed parameters of a stage judgment: the source environment (`before.1`), the stage, the
/// universe names of its encoded terms and the view its lookups read.
#[derive(Clone, Copy)]
pub struct At<'a> {
    pub source: &'a Environment,
    pub stage: &'a Context,
    pub ps: &'a [Name],
    pub view: &'a Env,
}

pub type Check = Result<(), PremiseId>;

/// `Ok` when `ok`, otherwise the premise `(judgment, rule, premise)`.
pub fn need(ok: bool, j: &'static str, r: &'static str, p: &'static str) -> Check {
    if ok {
        Ok(())
    } else {
        Err(PremiseId::J(j, r, p))
    }
}
