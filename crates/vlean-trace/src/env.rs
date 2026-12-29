//! Port of the parts of `kernel/declaration.cpp` and `environment.cpp` that the type checker reads,
//! and a loader from lean4export NDJSON (via `vlean-export`).

use std::collections::HashMap;

use vlean_export::NameNode;

use crate::expr::{ExprNode, Store, E, N};

pub use vlean_export::Hints;

/// `compare(reducibility_hints, reducibility_hints)`: negative means unfold the first.
pub fn compare_hints(h1: Hints, h2: Hints) -> i32 {
    match (h1, h2) {
        (Hints::Regular(a), Hints::Regular(b)) => {
            if a == b {
                0
            } else if a > b {
                -1
            } else {
                1
            }
        }
        (Hints::Opaque, Hints::Opaque) | (Hints::Abbrev, Hints::Abbrev) => 0,
        (Hints::Opaque, _) => 1,
        (_, Hints::Opaque) => -1,
        (Hints::Abbrev, _) => -1,
        (_, Hints::Abbrev) => 1,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuotKind {
    Type,
    Ctor,
    Lift,
    Ind,
}

impl QuotKind {
    pub fn slot_kind(self) -> vlean_cert::SlotKind {
        use vlean_cert::SlotKind;
        match self {
            Self::Type => SlotKind::Quot,
            Self::Ctor => SlotKind::QuotMk,
            Self::Lift => SlotKind::QuotLift,
            Self::Ind => SlotKind::QuotInd,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecRule {
    pub ctor: N,
    pub nfields: u32,
    pub rhs: E,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstKind {
    Axiom,
    Def {
        value: E,
        hints: Hints,
    },
    Thm {
        value: E,
    },
    /// A theorem of the initial tree whose proof the export leaves out. It can only be imported.
    ReplacedThm,
    Opaque {
        value: E,
    },
    Quot(QuotKind),
    Induct {
        num_params: u32,
        num_indices: u32,
        all: Vec<N>,
        ctors: Vec<N>,
        is_rec: bool,
        num_nested: u32,
    },
    Ctor {
        induct: N,
        cidx: u32,
        num_params: u32,
        num_fields: u32,
    },
    Rec {
        all: Vec<N>,
        num_params: u32,
        num_indices: u32,
        num_motives: u32,
        num_minors: u32,
        rules: Vec<RecRule>,
        k: bool,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstInfo {
    pub name: N,
    pub lparams: Vec<N>,
    pub ty: E,
    pub kind: ConstKind,
}

impl ConstKind {
    pub fn is_theorem(&self) -> bool {
        matches!(self, Self::Thm { .. } | Self::ReplacedThm)
    }
}

impl ConstInfo {
    /// `get_hints`: definitions carry hints, everything else is opaque.
    pub fn hints(&self) -> Hints {
        match self.kind {
            ConstKind::Def { hints, .. } => hints,
            _ => Hints::Opaque,
        }
    }
    /// `has_value()` as `is_delta` uses it: definitions and theorems.
    pub fn value(&self) -> Option<E> {
        match self.kind {
            ConstKind::Def { value, .. } | ConstKind::Thm { value } => Some(value),
            _ => None,
        }
    }
    /// `recursor_val::get_major_idx`
    pub fn major_idx(&self) -> Option<u32> {
        match &self.kind {
            ConstKind::Rec {
                num_params,
                num_indices,
                num_motives,
                num_minors,
                ..
            } => Some(num_params + num_motives + num_minors + num_indices),
            _ => None,
        }
    }
}

/// A declaration as it appears in the export, to be checked and added in order.
#[derive(Clone, Debug)]
pub enum Declaration {
    /// Axioms, definitions, theorems, opaque constants, quotient constants.
    Simple(ConstInfo),
    Inductive {
        types: Vec<ConstInfo>,
        ctors: Vec<ConstInfo>,
        recs: Vec<ConstInfo>,
    },
}

/// Names the kernel hardcodes.
#[derive(Clone, Debug, Default)]
pub struct Prims {
    pub nat: Option<N>,
    pub nat_zero: Option<N>,
    pub nat_succ: Option<N>,
    /// add, sub, mul, pow, gcd, mod, div, beq, ble, land, lor, xor, shiftLeft, shiftRight
    pub nat_ops: HashMap<N, &'static str>,
    pub bool_true: Option<N>,
    pub bool_false: Option<N>,
    pub string: Option<N>,
    pub string_of_list: Option<N>,
    pub list_cons: Option<N>,
    pub list_nil: Option<N>,
    pub char: Option<N>,
    pub char_of_nat: Option<N>,
    pub eager_reduce: Option<N>,
    pub eq: Option<N>,
    pub quot: Option<N>,
    pub quot_mk: Option<N>,
    pub quot_lift: Option<N>,
    pub quot_ind: Option<N>,
    /// Type annotation gadgets removed by `consume_type_annotations`.
    pub opt_param: Option<N>,
    pub auto_param: Option<N>,
    pub out_param: Option<N>,
    pub semi_out_param: Option<N>,
}

pub struct Env {
    pub store: Store,
    pub consts: HashMap<N, ConstInfo>,
    pub names: Vec<NameNode>,
    pub prims: Prims,
    /// Whether the four quotient constants are installed (`is_quot_initialized`).
    pub quot_initialized: bool,
}

impl Default for Env {
    fn default() -> Self {
        Self::from_tables(Store::new(), vec![NameNode::Anon])
    }
}

impl Env {
    /// Independent scratch space over the same import. Call
    /// Store::separate_input_index before starting workers to share the input.
    pub fn for_worker(&self) -> Self {
        Self {
            store: self.store.for_worker(),
            consts: self.consts.clone(),
            names: self.names.clone(),
            prims: self.prims.clone(),
            quot_initialized: self.quot_initialized,
        }
    }

    pub(crate) fn from_tables(store: Store, names: Vec<NameNode>) -> Self {
        let mut env = Self {
            store,
            names,
            consts: HashMap::new(),
            prims: Prims::default(),
            quot_initialized: false,
        };
        env.prims = prims(&env);
        env
    }

    pub fn get(&self, n: N) -> Option<&ConstInfo> {
        self.consts.get(&n)
    }
    pub(crate) fn type_annotation(&self, expr: E) -> Option<E> {
        let store = &self.store;
        let ExprNode::Const(name, _) = store.node(store.app_fn(expr)) else {
            return None;
        };
        let count = store.app_num_args(expr);
        let prims = &self.prims;
        let one = count == 1 && [prims.out_param, prims.semi_out_param].contains(&Some(name));
        let two = count == 2 && [prims.opt_param, prims.auto_param].contains(&Some(name));
        if one || two {
            Some(store.app_args(expr)[0])
        } else {
            None
        }
    }
    pub fn add(&mut self, c: ConstInfo) {
        let p = &self.prims;
        let quot_name = [p.quot, p.quot_mk, p.quot_lift, p.quot_ind].contains(&Some(c.name));
        self.consts.insert(c.name, c);
        if quot_name {
            self.quot_initialized = self.quot_package_present();
        }
    }

    /// `add_quot` installs `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` together. Quotient
    /// reduction is enabled only when all four are present as quotient constants of their kinds.
    pub fn quot_package_present(&self) -> bool {
        let p = &self.prims;
        [
            (p.quot, QuotKind::Type),
            (p.quot_mk, QuotKind::Ctor),
            (p.quot_lift, QuotKind::Lift),
            (p.quot_ind, QuotKind::Ind),
        ]
        .into_iter()
        .all(|(n, k)| {
            n.and_then(|n| self.get(n))
                .is_some_and(|c| c.kind == ConstKind::Quot(k))
        })
    }

    pub fn is_atomic_name(&self, n: N, s: &str) -> bool {
        matches!(&self.names[n as usize], NameNode::Str(0, x) if x == s)
    }

    pub fn name_string(&self, n: N) -> String {
        vlean_import::name_string(&self.names, n)
    }
}

pub use crate::load::{load, load_observed, load_with_import};

fn prims(env: &Env) -> Prims {
    // Look names up structurally: `«Quot.lift»` (one component) is not `Quot.lift`.
    let mut children: HashMap<(N, &str), N> = HashMap::new();
    // Keep only the names below these. A prefix precedes the names that extend it.
    let mut prefixes = vec![0];
    for (i, n) in env.names.iter().enumerate() {
        match n {
            NameNode::Str(p, s) if prefixes.contains(p) => {
                children.entry((*p, s.as_str())).or_insert(i as N);
                if *p == 0 && ["Nat", "Bool", "String", "List", "Char", "Quot"].contains(&&**s) {
                    prefixes.push(i as N);
                }
            }
            _ => {}
        }
    }
    let g = |s: &str| {
        s.split('.')
            .try_fold(0, |p, c| children.get(&(p, c)).copied())
    };
    let mut p = Prims {
        nat: g("Nat"),
        nat_zero: g("Nat.zero"),
        nat_succ: g("Nat.succ"),
        bool_true: g("Bool.true"),
        bool_false: g("Bool.false"),
        string: g("String"),
        string_of_list: g("String.ofList"),
        list_cons: g("List.cons"),
        list_nil: g("List.nil"),
        char: g("Char"),
        char_of_nat: g("Char.ofNat"),
        eager_reduce: g("eagerReduce"),
        eq: g("Eq"),
        quot: g("Quot"),
        quot_mk: g("Quot.mk"),
        quot_lift: g("Quot.lift"),
        quot_ind: g("Quot.ind"),
        opt_param: g("optParam"),
        auto_param: g("autoParam"),
        out_param: g("outParam"),
        semi_out_param: g("semiOutParam"),
        ..Default::default()
    };
    for op in [
        "add",
        "sub",
        "mul",
        "pow",
        "gcd",
        "mod",
        "div",
        "beq",
        "ble",
        "land",
        "lor",
        "xor",
        "shiftLeft",
        "shiftRight",
    ] {
        if let Some(n) = g(&format!("Nat.{op}")) {
            p.nat_ops.insert(n, op);
        }
    }
    p
}
