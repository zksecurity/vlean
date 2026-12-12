//! Declarations and the environment (`Kernel/Env.lean`, `Kernel/FEnv.lean`).

use crate::expr::Expr;
use crate::level::Level;
use crate::{Name, Nat, ANONYMOUS};

/// `Kernel/Env.lean` `ConstantVal`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct ConstantVal {
    pub name: Name,
    pub level_params: Vec<Name>,
    pub ty: Expr,
}

/// `Inhabited ConstantVal`: the anonymous name, no level parameter, `bvar 0`.
impl Default for ConstantVal {
    fn default() -> ConstantVal {
        ConstantVal {
            name: ANONYMOUS,
            level_params: vec![],
            ty: Expr::default(),
        }
    }
}

/// `Kernel/Env.lean` `RecRuleFire`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum RecRuleFire {
    Plain,
    Nested(Vec<Level>, Vec<Expr>),
    Levels(Vec<Level>),
}

/// `Kernel/Env.lean` `RecRule`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct RecRule {
    pub ctor: Name,
    pub nfields: Nat,
    pub fire: RecRuleFire,
    pub rhs: Expr,
}

/// `Kernel/Env.lean` `ReducibilityHint`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum ReducibilityHint {
    Opaque,
    Abbrev,
    Regular(Nat),
}

/// `Kernel/Env.lean` `IndCaps`; `Default` gives the structure's field defaults.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct IndCaps {
    pub eta: bool,
    pub all: Vec<Name>,
    pub nparams: Nat,
    pub n_idx: Nat,
    pub ctors: Vec<Name>,
    pub never_zero: bool,
}

/// `Kernel/Env.lean` `ProjTable`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct ProjTable {
    pub struct_name: Name,
    pub level_params: Vec<Name>,
    pub num_params: Nat,
    pub ctor: Name,
    pub num_fields: Nat,
    pub bodies: Vec<Expr>,
}

/// `Kernel/Env.lean` `ConstantInfo`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum ConstantInfo {
    AxiomInfo(ConstantVal),
    DefnInfo(ConstantVal, Expr, ReducibilityHint),
    ThmInfo(ConstantVal),
    IndInfo(ConstantVal, IndCaps),
    /// The value, `numParams`, `numFields` and `induct`.
    CtorInfo(ConstantVal, Nat, Nat, Name),
    /// The value, `majorIdx`, `rulePrefix`, `isK` and the rules.
    RecInfo(ConstantVal, Nat, Nat, bool, Vec<RecRule>),
}

impl ConstantInfo {
    // Kernel/Env.lean ConstantInfo.toConstantVal
    pub fn to_constant_val(&self) -> &ConstantVal {
        match self {
            ConstantInfo::AxiomInfo(v)
            | ConstantInfo::DefnInfo(v, ..)
            | ConstantInfo::ThmInfo(v)
            | ConstantInfo::IndInfo(v, _)
            | ConstantInfo::CtorInfo(v, ..)
            | ConstantInfo::RecInfo(v, ..) => v,
        }
    }

    // Kernel/Env.lean ConstantInfo.name
    pub fn name(&self) -> Name {
        self.to_constant_val().name
    }
}

/// `Kernel/Env.lean` `Env`: the constants and the projection tables, each newest first.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Env {
    pub consts: Vec<ConstantInfo>,
    pub tables: Vec<ProjTable>,
}

impl Env {
    // Kernel/Env.lean Env.find?
    pub fn find(&self, n: Name) -> Option<ConstantInfo> {
        self.consts.iter().find(|c| c.name() == n).cloned()
    }
}

/// The indexed environment. `mkFEnv env` answers every lookup as `Env.find? env` does
/// (`Kernel/FEnv.lean` `FEnv.find?`, "`= Env.find?` for `mkFEnv`"), so it is represented by the
/// environment it indexes.
pub type FEnv = Env;

// Kernel/FEnv.lean mkFEnv
pub fn mk_fenv(env: &Env) -> FEnv {
    env.clone()
}
