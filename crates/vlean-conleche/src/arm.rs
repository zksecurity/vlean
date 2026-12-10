//! The premises of the nested admission arm (`fv/Spec/TermAdmission/Admitted.lean`
//! `Admits.nested`) other than the certificate, and what the arm reads of the preceding history.
//!
//! `previous : Admits prior before` (P1) is the history's own admission and is not checked here:
//! the caller supplies `before` and the values below as the history computes them (in the circuit,
//! the rank order of earlier admissions).

use std::collections::BTreeMap;

use crate::block::{PublicBlock, SourceGroup};
use crate::premise::PremiseId;
use crate::vlean::DeclName;
use crate::Nat;

/// What the arm reads of the preceding history `prior`.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct History {
    /// `prior.flatMap Declaration.constants`: every earlier declaration's slots and names.
    pub constants: Vec<(Nat, DeclName)>,
    /// `sourceGroups prior`.
    pub groups: Vec<SourceGroup>,
    /// `Reserved.annotations (canonical prior)` at the listed slots; `none` elsewhere.
    pub annotations: BTreeMap<Nat, Nat>,
}

// fv/Spec/Rules/ReservedNames.lean primitiveName (1 … 14)
fn primitive_names() -> Vec<DeclName> {
    [
        "add",
        "sub",
        "mul",
        "div",
        "mod",
        "gcd",
        "pow",
        "beq",
        "ble",
        "land",
        "lor",
        "xor",
        "shiftLeft",
        "shiftRight",
    ]
    .iter()
    .map(|s| DeclName::of(&["Nat", s]))
    .collect()
}

// fv/Spec/TermAdmission/Reserved.lean protectedNames
pub fn protected_names() -> Vec<DeclName> {
    let mut out = primitive_names();
    for parts in [
        &["Nat"][..],
        &["Nat", "zero"],
        &["Nat", "succ"],
        &["Bool", "true"],
        &["Bool", "false"],
        &["String"],
        &["String", "ofList"],
        &["Char"],
        &["Char", "ofNat"],
        &["List", "nil"],
        &["List", "cons"],
        &["Eq"],
        &["eagerReduce"],
        &["optParam"],
        &["autoParam"],
        &["outParam"],
        &["semiOutParam"],
        &["Quot"],
        &["Quot", "mk"],
        &["Quot", "lift"],
        &["Quot", "ind"],
        &["Quot", "sound"],
    ] {
        out.push(DeclName::of(parts));
    }
    out
}

// fv/Spec/TermAdmission/Admitted.lean NewNames (Admits.nested names)
pub fn new_names(h: &History, p: &PublicBlock) -> Result<(), PremiseId> {
    for (i, c) in p.constants().iter().enumerate() {
        if h.constants.iter().any(|(_, old)| *old == c.name) {
            return Err(PremiseId::P2Names(i));
        }
    }
    Ok(())
}

// fv/Spec/TermAdmission/Admitted.lean Admits.nested unprotected
pub fn unprotected(p: &PublicBlock) -> Result<(), PremiseId> {
    let protected = protected_names();
    for (i, c) in p.constants().iter().enumerate() {
        if protected.contains(&c.name) {
            return Err(PremiseId::P3Unprotected(i));
        }
    }
    Ok(())
}
