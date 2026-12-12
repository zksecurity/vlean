//! Controls of the `compare` rules (`docs/nested-public/compare.md`): per rule, an accepted control
//! and a rejected control built with `super::harness::Rows`. Facts of other families (`NpInstL`,
//! `NpViewDefn`, `ClEq`, the header and level bounds of the rigid rows) are stated by hand; the
//! `infer` facts come from that family's rows.

use vlean_circuit::air::Bus;

use super::harness::{air_of, Rows};
use super::np_infer::{bundle, Np};
use super::*;

/// The rules of `docs/nested-public/compare.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-compare-cmp-scalar",
    "np-compare-cmp-pi",
    "np-compare-tele-next",
    "np-compare-tele-last",
    "np-compare-scalar-levels",
    "np-compare-scalar-wrapper",
    "np-compare-scalar-wrapper-rev",
    "np-compare-scalar-wrapper-alias",
    "np-compare-scalar-wrapper-alias-rev",
    "np-compare-scalar-alias",
    "np-compare-scalar-alias-rev",
    "np-compare-scalar-head-left",
    "np-compare-scalar-head-right",
    "np-compare-ls-refl",
    "np-compare-ls-sort",
    "np-compare-ls-pi",
    "np-compare-at",
    "np-compare-stream-cmp",
    "np-compare-stream-lam",
    "np-compare-lam-peel",
    "np-compare-lam-stop",
];

const SHAPE: &str = "shape mismatch";
const BELOW: &str = "height not below";

fn missing(bus: &str) -> String {
    format!("missing structural premise NestedPublic({bus}(")
}

fn shape(m: &Mutations, rule: &str) -> Expect {
    Expect::Air(air_of(m, rule))
}

fn sort0_and_pi(rows: &mut Rows) -> (u64, u64) {
    let s0 = rows.sort_zero();
    (s0, rows.pi(s0, s0))
}

impl Np {
    /// Rows deriving `Concat(a, b)`; returns the array `a ++ b`.
    fn concat(&mut self, a: &[u64], b: &[u64]) -> u64 {
        let a_id = self.rows.exprs(a);
        let b_id = self.rows.exprs(b);
        let Some((&x, p)) = b.split_last() else {
            self.row("concat-nil", &[("a", a_id), ("b", b_id)]);
            return a_id;
        };
        let q = self.concat(a, p);
        let p_id = self.rows.exprs(p);
        let out = self.rows.exprs(&[a, b].concat());
        let fields = [("a", a_id), ("b", b_id), ("p", p_id), ("out", out)];
        self.row(
            "concat-snoc",
            &[&fields[..], &[("q", q), ("x", x)]].concat(),
        );
        out
    }

    /// `LevelShape e e` and the scalar comparison of `e` with itself at height `h`.
    fn scalar_refl(&mut self, b: u64, h: u64, e: u64) {
        self.row("np-compare-ls-refl", &[("e", e)]);
        self.row_k(
            "np-compare-scalar-levels",
            &[("b", b), ("h", h), ("x", e), ("y", e)],
        );
    }

    /// `CompareDerivation fuel d e e` at height 1 through the scalar leaf.
    fn cmp_refl(&mut self, b: u64, fuel: u64, d: u64, e: u64) {
        self.scalar_refl(b, 0, e);
        let fields = [("b", b), ("h", 1), ("fuel", fuel), ("d", d), ("x", e)];
        self.row_k(
            "np-compare-cmp-scalar",
            &[&fields[..], &[("y", e), ("h_s", 0)]].concat(),
        );
    }

    /// `CompareAt d e e` through `cmp_refl` at fuel 0.
    fn cmp_at_refl(&mut self, b: u64, d: u64, e: u64) {
        self.cmp_refl(b, 0, d, e);
        let fields = [
            ("b", b),
            ("h_c", 1),
            ("fuel", 0),
            ("d", d),
            ("x", e),
            ("y", e),
        ];
        self.row_k("np-compare-at", &fields);
    }

    /// The fields opening the domain `t` (closed, so `t.instantiateList fvs = t`) over `fvs` at
    /// depth `d`: the stated `NpInstL`, `fv = fvar d t`, `[fv]` and `fv :: fvs`; returns them and
    /// the new list.
    fn open_cons(&mut self, t: u64, fvs: &[u64], d: u64) -> (Vec<(&'static str, u64)>, Vec<u64>) {
        let fvs_id = self.rows.exprs(fvs);
        self.assume(Bus::NpInstL, &[t, fvs_id, 0, t]);
        let fv = self.rows.fvar(d, t);
        let nil = self.rows.exprs(&[]);
        let one = self.rows.exprs(&[fv]);
        let out = self.concat(&[fv], fvs);
        let mut list = vec![fv];
        list.extend_from_slice(fvs);
        let fields = vec![
            ("left", t),
            ("opened", t),
            ("fv", fv),
            ("nil", nil),
            ("one", one),
            ("fvs_prime", out),
        ];
        (fields, list)
    }

    /// `TelescopeComparison.last` with the domain `Sort 0` against itself and the closed bodies
    /// `x`, `y`, at fuel `fuel`, depth `d`, over `fvs`, at height `h`.
    fn tele_last(&mut self, h: u64, fuel: u64, d: u64, fvs: &[u64], x: u64, y: u64) {
        let a = self.rows.sort_zero();
        let (open, list) = self.open_cons(a, fvs, d);
        let fvs_id = self.rows.exprs(fvs);
        let list_id = self.rows.exprs(&list);
        self.cmp_refl(0, fuel, d, a);
        self.assume(Bus::NpInstL, &[x, list_id, 0, x]);
        self.assume(Bus::NpInstL, &[y, list_id, 0, y]);
        self.cmp_refl(0, fuel, d + 1, x);
        let fields = [
            ("b", 0),
            ("h", h),
            ("fuel", fuel),
            ("d", d),
            ("fvs", fvs_id),
        ];
        let sides = [
            ("a", a),
            ("x", x),
            ("a2", a),
            ("y", y),
            ("ox", x),
            ("oy", y),
        ];
        self.row_k(
            "np-compare-tele-last",
            &[&fields[..], &sides, &open, &[("h_d", 1), ("h_b", 1)]].concat(),
        );
    }
}

fn cmp_scalar_rows(h: u64) -> Np {
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    np.scalar_refl(0, h, s0);
    let fields = [("b", 0), ("h", 1), ("fuel", 0), ("d", 0), ("x", s0)];
    np.row_k(
        "np-compare-cmp-scalar",
        &[&fields[..], &[("y", s0), ("h_s", h)]].concat(),
    );
    np
}

#[test]
fn cmp_scalar() {
    let m = Mutations::new();
    cmp_scalar_rows(0).rows.accept(&m);
    // Rejected: the leaf is read at the row's own height.
    cmp_scalar_rows(1).rows.reject(
        &m,
        BELOW,
        Expect::Bus(Bus::Range12),
        "scalar leaf not below",
    );
}

/// `CompareDerivation.pi` of `Sort 0 → Sort 0` against `y` (that type, or `Sort 0`).
fn cmp_pi_rows(y_is_pi: bool) -> Np {
    let mut np = Np::new();
    let (s0, p) = sort0_and_pi(&mut np.rows);
    np.tele_last(2, 0, 0, &[], s0, s0);
    let nil = np.rows.exprs(&[]);
    let y = if y_is_pi { p } else { s0 };
    let fields = [
        ("b", 0),
        ("h", 3),
        ("fuel", 1),
        ("d", 0),
        ("x", p),
        ("y", y),
    ];
    let parts = [("a", s0), ("bx", s0), ("a2", s0), ("by", s0), ("nil", nil)];
    np.row_k(
        "np-compare-cmp-pi",
        &[&fields[..], &parts, &[("h_t", 2)]].concat(),
    );
    np
}

#[test]
fn cmp_pi() {
    let m = Mutations::new();
    cmp_pi_rows(true).rows.accept(&m);
    // Rejected: a `∀` against a sort.
    cmp_pi_rows(false).rows.reject(
        &m,
        SHAPE,
        shape(&m, "np-compare-cmp-pi"),
        "pi against a sort",
    );
}

/// `TelescopeComparison.next` of `Sort 0` and `Sort 0 → Sort 0` against themselves at fuel 1,
/// with the rest (a `last` at depth 1) derived at height `h_last` and read at `h_r`.
fn tele_next_rows(h_r: u64, h_last: u64) -> Np {
    let mut np = Np::new();
    let (s0, p) = sort0_and_pi(&mut np.rows);
    let (open, list) = np.open_cons(s0, &[], 0);
    np.tele_last(h_last, 0, 1, &list, s0, s0);
    np.cmp_refl(0, 1, 0, s0);
    let nil = np.rows.exprs(&[]);
    let fields = [("b", 0), ("h", 3), ("fuel", 1), ("d", 0), ("fvs", nil)];
    let sides = [("a", s0), ("x", p), ("a2", s0), ("y", p)];
    let parts = [("t", s0), ("bx", s0), ("t2", s0), ("by", s0)];
    np.row_k(
        "np-compare-tele-next",
        &[
            &fields[..],
            &sides,
            &parts,
            &open,
            &[("h_d", 1), ("h_r", h_r)],
        ]
        .concat(),
    );
    np
}

#[test]
fn tele_next() {
    let m = Mutations::new();
    tele_next_rows(2, 2).rows.accept(&m);
    // Rejected: the rest of the telescope is read at the row's own height.
    tele_next_rows(3, 3).rows.reject(
        &m,
        BELOW,
        Expect::Bus(Bus::Range12),
        "telescope rest not below",
    );
}

#[test]
fn tele_last() {
    let m = Mutations::new();
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    np.tele_last(2, 0, 0, &[], s0, s0);
    np.rows.accept(&m);
    // Rejected: both bodies are `∀`s, so `next` applies and `last` does not.
    let mut np = Np::new();
    let (_, p) = sort0_and_pi(&mut np.rows);
    np.tele_last(2, 0, 0, &[], p, p);
    np.rows.reject(
        &m,
        "is not terminal",
        shape(&m, "np-compare-tele-last"),
        "last on two pis",
    );
}

#[test]
fn scalar_levels() {
    let m = Mutations::new();
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    np.scalar_refl(0, 0, s0);
    np.rows.accept(&m);
    // Rejected: no level shape relates `Sort 0` and `Sort 0 → Sort 0`.
    let mut np = Np::new();
    let (s0, p) = sort0_and_pi(&mut np.rows);
    np.row_k(
        "np-compare-scalar-levels",
        &[("b", 0), ("h", 0), ("x", s0), ("y", p)],
    );
    np.rows.reject(
        &m,
        &missing("NpLS"),
        Expect::Bus(Bus::NpLS),
        "levels without a shape",
    );
}

/// `ScalarCompare.wrapper` (or `wrapperRev`) of `T = Sort 0 → Sort 0` against `Nat.{0} T v`,
/// with the stated definition `Nat.{u} := λ _ : Sort u. λ _ : bvar 0. bvar 1` of arity 1 and
/// type `Sort 0 → Sort 0 → Sort 0`, except for `flaw`.
fn wrapper_rows(rev: bool, flaw: Flaw) -> Np {
    let (mut np, nat) = Np::with_nat();
    let (s0, ty) = sort0_and_pi(&mut np.rows);
    if !matches!(flaw, Flaw::NoRigid | Flaw::AliasNoRigid) {
        np.head("np-infer-rigid-pi", 0, 0, ty, &[]);
    }
    let zero = np.rows.zero();
    let levels: &[u64] = if flaw == Flaw::TwoLevels {
        &[zero, zero]
    } else {
        &[zero]
    };
    let (us, nil) = (np.rows.levels(levels), np.rows.levels(&[]));
    let mut extra = vec![];
    let ty = if matches!(
        flaw,
        Flaw::Alias
            | Flaw::WrongBody
            | Flaw::AliasNoRigid
            | Flaw::LaterView
            | Flaw::AliasLevels
            | Flaw::AliasArity
            | Flaw::AliasType
    ) {
        let alias = nested::slot_named(np.rows.certificate(), "Nat.zero") as u64;
        let stored = if flaw == Flaw::WrongBody { s0 } else { ty };
        let lvl = u64::from(flaw == Flaw::LaterView);
        let arity = u64::from(flaw == Flaw::AliasArity);
        let ctype = if flaw == Flaw::AliasType { ty } else { s0 };
        np.assume_k(Bus::NpViewDefn, &[lvl, alias, arity, ctype, stored]);
        extra.extend([
            ("alias", alias),
            ("alias_lvl", lvl),
            ("alias_type", ctype),
            ("alias_sort", zero),
            ("body", ty),
        ]);
        np.rows
            .cnst(alias, if flaw == Flaw::AliasLevels { us } else { nil })
    } else {
        ty
    };
    let head = np.rows.cnst(nat, us);
    let partial = np.rows.app(head, ty);
    let value = np.rows.fvar(0, ty);
    let wrapped = np.rows.app(partial, value);
    let pu = np.rows.param(u64::from(flaw == Flaw::Param1));
    let su = np.rows.sort(pu);
    let (second, b1) = (
        np.rows.bvar(0),
        np.rows.bvar(u64::from(flaw != Flaw::Bvar0)),
    );
    let inner = np.rows.lam(second, b1);
    let cvalue = np.rows.lam(su, inner);
    let pb = np.rows.pi(s0, s0);
    let ctype = if flaw == Flaw::OnePi {
        pb
    } else {
        np.rows.pi(s0, pb)
    };
    let arity = u64::from(flaw != Flaw::Arity0);
    np.assume_k(Bus::NpViewDefn, &[0, nat, arity, ctype, cvalue]);
    let fields = [
        ("h", 0),
        ("type", ty),
        ("value", value),
        ("c", nat),
        ("us", us),
    ];
    let app = [
        ("nil", nil),
        ("level", zero),
        ("head", head),
        ("partial", partial),
        ("wrapped", wrapped),
    ];
    let def = [
        ("lvl", 0),
        ("ctype", ctype),
        ("cvalue", cvalue),
        ("a", s0),
        ("pb", pb),
        ("bb", s0),
        ("sv", s0),
        ("v", zero),
        ("su", su),
        ("pu", pu),
        ("inner", inner),
        ("second", second),
        ("b1", b1),
    ];
    let rule = match (extra.is_empty(), rev) {
        (true, false) => "np-compare-scalar-wrapper",
        (true, true) => "np-compare-scalar-wrapper-rev",
        (false, false) => "np-compare-scalar-wrapper-alias",
        (false, true) => "np-compare-scalar-wrapper-alias-rev",
    };
    np.row_k(
        rule,
        &[&bundle(0)[..], &fields, &app, &def, &extra].concat(),
    );
    np
}

/// One departure of a wrapper control from `WrapperAt` and `EncodedRigid`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Flaw {
    None,
    /// The stored definition has no level parameter.
    Arity0,
    /// The stored type has one `∀`, not two.
    OnePi,
    /// The stored value's sort is `Sort (param 1)`, not `Sort (param 0)`.
    Param1,
    /// The stored value's body is `bvar 0`, not `bvar 1`.
    Bvar0,
    /// The constant is applied at two levels.
    TwoLevels,
    /// The compared type has no `EncodedRigid` fact.
    NoRigid,
    /// Use a monomorphic alias for the rigid Pi.
    Alias,
    WrongBody,
    AliasNoRigid,
    LaterView,
    AliasLevels,
    AliasArity,
    AliasType,
}

#[test]
fn scalar_wrapper_alias() {
    let m = Mutations::new();
    for rev in [false, true] {
        wrapper_rows(rev, Flaw::Alias).rows.accept(&m);
        let rule = if rev {
            "np-compare-scalar-wrapper-alias-rev"
        } else {
            "np-compare-scalar-wrapper-alias"
        };
        wrapper_rows(rev, Flaw::LaterView).rows.reject(
            &m,
            "reads a later view",
            Expect::Bus(Bus::Range12),
            "alias from a later view",
        );
        wrapper_rows(rev, Flaw::AliasArity).rows.reject(
            &m,
            &missing("NpViewDefn"),
            Expect::Bus(Bus::NpViewDefn),
            "polymorphic alias",
        );
        for flaw in [Flaw::AliasLevels, Flaw::AliasType] {
            wrapper_rows(rev, flaw).rows.reject(
                &m,
                SHAPE,
                shape(&m, rule),
                "applied levels or non-sort type",
            );
        }
        wrapper_rows(rev, Flaw::WrongBody).rows.reject(
            &m,
            &missing("NpViewDefn"),
            Expect::Bus(Bus::NpViewDefn),
            "different stored alias body",
        );
        wrapper_rows(rev, Flaw::AliasNoRigid).rows.reject(
            &m,
            &missing("NpRigid"),
            Expect::Bus(Bus::NpRigid),
            "alias without rigid body",
        );
    }
}

#[test]
fn scalar_wrapper() {
    let m = Mutations::new();
    wrapper_rows(false, Flaw::None).rows.accept(&m);
    // Rejected: the stored definition has no level parameter.
    wrapper_rows(false, Flaw::Arity0).rows.reject(
        &m,
        &missing("NpViewDefn"),
        Expect::Bus(Bus::NpViewDefn),
        "wrapper of arity 0",
    );
    // Rejected: the stored value's sort is not at the definition's level parameter.
    wrapper_rows(false, Flaw::Param1).rows.reject(
        &m,
        SHAPE,
        shape(&m, "np-compare-scalar-wrapper"),
        "wrapper value at param 1",
    );
    // Rejected: the constant is applied at two levels.
    wrapper_rows(false, Flaw::TwoLevels).rows.reject(
        &m,
        SHAPE,
        shape(&m, "np-compare-scalar-wrapper"),
        "wrapper at two levels",
    );
}

#[test]
fn scalar_wrapper_rev() {
    let m = Mutations::new();
    wrapper_rows(true, Flaw::None).rows.accept(&m);
    // Rejected: the stored type has one `∀`, not two.
    wrapper_rows(true, Flaw::OnePi).rows.reject(
        &m,
        SHAPE,
        shape(&m, "np-compare-scalar-wrapper-rev"),
        "wrapper of the wrong type shape",
    );
    // Rejected: the stored value returns its first argument (`bvar 0` under two binders).
    wrapper_rows(true, Flaw::Bvar0).rows.reject(
        &m,
        SHAPE,
        shape(&m, "np-compare-scalar-wrapper-rev"),
        "wrapper value returning bvar 0",
    );
    // Rejected: the compared type is not shown rigid.
    wrapper_rows(true, Flaw::NoRigid).rows.reject(
        &m,
        &missing("NpRigid"),
        Expect::Bus(Bus::NpRigid),
        "wrapper without rigidity",
    );
}

/// `ScalarCompare.alias` (or `aliasRev`) of `Nat` against `T = Sort 0 → Sort 0` with the stated
/// definition `Nat := T` of arity `arity` and type `ctype` (`Sort 1`, or `T` itself).
fn alias_rows(rev: bool, arity: u64, sort_type: bool) -> Np {
    let (mut np, nat) = Np::with_nat();
    let (_, ty) = sort0_and_pi(&mut np.rows);
    np.head("np-infer-rigid-pi", 0, 0, ty, &[]);
    let nil = np.rows.levels(&[]);
    let cnst = np.rows.cnst(nat, nil);
    let zero = np.rows.zero();
    let u = np.rows.succ(zero);
    let ctype = if sort_type { np.rows.sort(u) } else { ty };
    np.assume_k(Bus::NpViewDefn, &[0, nat, arity, ctype, ty]);
    let fields = [
        ("h", 0),
        ("type", ty),
        ("c", nat),
        ("nil", nil),
        ("cnst", cnst),
    ];
    let def = [("lvl", 0), ("ctype", ctype), ("u", u)];
    let rule = if rev {
        "np-compare-scalar-alias-rev"
    } else {
        "np-compare-scalar-alias"
    };
    np.row_k(rule, &[&bundle(0)[..], &fields, &def].concat());
    np
}

#[test]
fn scalar_alias() {
    let m = Mutations::new();
    alias_rows(false, 0, true).rows.accept(&m);
    // Rejected: the stored definition's type is not a sort.
    alias_rows(false, 0, false).rows.reject(
        &m,
        SHAPE,
        shape(&m, "np-compare-scalar-alias"),
        "alias of a non-sort type",
    );
}

#[test]
fn scalar_alias_rev() {
    let m = Mutations::new();
    alias_rows(true, 0, true).rows.accept(&m);
    // Rejected: the stored definition has a level parameter.
    alias_rows(true, 1, true).rows.reject(
        &m,
        &missing("NpViewDefn"),
        Expect::Bus(Bus::NpViewDefn),
        "alias of arity 1",
    );
}

/// A side of a head comparison that head-reduces to `P = Sort 0 → Sort 0` by one beta step:
/// `(λ _ : Sort 0. P) (fvar 0 (Sort 0))`, whose non-proof head is true (through `app`, `lam`,
/// `pi`), or `(λ _ : Sort 0. bvar 0) P`, whose head is a bound variable (false).
fn redex_to_pi(np: &mut Np, head_true: bool) -> u64 {
    let (s0, p) = sort0_and_pi(&mut np.rows);
    let (body, arg) = if head_true {
        (p, np.rows.fvar(0, s0))
    } else {
        (np.rows.bvar(0), p)
    };
    let l = np.rows.lam(s0, body);
    let x = np.rows.app(l, arg);
    np.assume(Bus::NpInst1, &[body, arg, 0, p]);
    let beta = [
        ("h", 0),
        ("e", x),
        ("e2", p),
        ("l", l),
        ("t", s0),
        ("body", body),
    ];
    np.row("np-infer-hr-beta", &[&beta[..], &[("a", arg)]].concat());
    assert_eq!(np.nph(0, x), u64::from(head_true));
    x
}

/// One side of a head comparison: a redex of [`redex_to_pi`], `P` itself (true) or `Sort 0`
/// (which reduces only to itself).
#[derive(Clone, Copy)]
enum Side {
    Redex(bool),
    Pi,
    Sort,
}

/// `ScalarCompare.head` by the `left` (`true || _`) or `right` (`false || b`) arm, with the sides
/// `x`, `y` and the common reduct `P`, rigid unless `rigid` is false.
fn head_rows(right: bool, x: Side, y: Side, rigid: bool) -> Np {
    let mut np = Np::new();
    let (s0, p) = sort0_and_pi(&mut np.rows);
    if rigid {
        np.head("np-infer-rigid-pi", 0, 0, p, &[]);
    }
    let side = |np: &mut Np, side: Side| match side {
        Side::Redex(head_true) => redex_to_pi(np, head_true),
        Side::Pi | Side::Sort => {
            let e = if matches!(side, Side::Pi) { p } else { s0 };
            np.refl(0, e);
            np.nph(0, e);
            e
        }
    };
    let (x, y) = (side(&mut np, x), side(&mut np, y));
    let fields = [("h", 1), ("x", x), ("y", y), ("type", p)];
    let rule = if right {
        "np-compare-scalar-head-right"
    } else {
        "np-compare-scalar-head-left"
    };
    np.row_k(
        rule,
        &[&bundle(0)[..], &fields, &[("h_x", 0), ("h_y", 0)]].concat(),
    );
    np
}

#[test]
fn scalar_head_left() {
    let m = Mutations::new();
    head_rows(false, Side::Redex(true), Side::Pi, true)
        .rows
        .accept(&m);
    // Rejected: the left side's head is a bound variable (`nonProofHead a = false`).
    head_rows(false, Side::Redex(false), Side::Pi, true)
        .rows
        .reject(
            &m,
            &missing("NpNonProof"),
            Expect::Bus(Bus::NpNonProof),
            "left arm with a proof on the left",
        );
    // Rejected: the common reduct is not shown rigid.
    head_rows(false, Side::Redex(true), Side::Pi, false)
        .rows
        .reject(
            &m,
            &missing("NpRigid"),
            Expect::Bus(Bus::NpRigid),
            "head without rigidity",
        );
    // Rejected: `Sort 0` does not reduce to the other side's reduct.
    head_rows(false, Side::Redex(true), Side::Sort, true)
        .rows
        .reject(
            &m,
            &missing("NpHR"),
            Expect::Bus(Bus::NpHR),
            "head with different reducts",
        );
}

#[test]
fn scalar_head_right() {
    let m = Mutations::new();
    // Accepted only through this arm: the left side's head is a bound variable, the right side's
    // a `∀`.
    head_rows(true, Side::Redex(false), Side::Pi, true)
        .rows
        .accept(&m);
    head_rows(false, Side::Redex(false), Side::Pi, true)
        .rows
        .reject(
            &m,
            &missing("NpNonProof"),
            Expect::Bus(Bus::NpNonProof),
            "the same comparison by the left arm",
        );
    // Rejected: the left side is a non-proof head, so `true || _` applies, not `false || b`.
    head_rows(true, Side::Redex(true), Side::Pi, true)
        .rows
        .reject(
            &m,
            &missing("NpNonProof"),
            Expect::Bus(Bus::NpNonProof),
            "right arm with a true left side",
        );
    // Rejected: neither side is a non-proof head.
    head_rows(true, Side::Redex(false), Side::Redex(false), true)
        .rows
        .reject(
            &m,
            &missing("NpNonProof"),
            Expect::Bus(Bus::NpNonProof),
            "right arm with a proof on the right",
        );
    // Rejected: the common reduct is not shown rigid.
    head_rows(true, Side::Redex(false), Side::Pi, false)
        .rows
        .reject(
            &m,
            &missing("NpRigid"),
            Expect::Bus(Bus::NpRigid),
            "right arm without rigidity",
        );
}

#[test]
fn ls_refl() {
    let m = Mutations::new();
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    np.row("np-compare-ls-refl", &[("e", s0)]);
    np.rows.accept(&m);
    // Rejected: `refl` relates a term only to itself.
    let mut np = Np::new();
    let (s0, p) = sort0_and_pi(&mut np.rows);
    np.row("np-compare-ls-refl", &[("e", s0)]);
    np.row("np-compare-ls-refl", &[("e", p)]);
    np.row_k(
        "np-compare-scalar-levels",
        &[("b", 0), ("h", 0), ("x", s0), ("y", p)],
    );
    np.rows.reject(
        &m,
        &missing("NpLS"),
        Expect::Bus(Bus::NpLS),
        "refl between two terms",
    );
}

/// `LevelShape (Sort 0) (Sort (max 0 0))` with `ClEq(0, max 0 0) = res` stated.
fn ls_sort_rows(np: &mut Np, res: u64) -> (u64, u64) {
    let zero = np.rows.zero();
    let v = np.rows.max(zero, zero);
    let (x, y) = (np.rows.sort(zero), np.rows.sort(v));
    np.assume(Bus::ClEq, &[zero, v, res]);
    np.row(
        "np-compare-ls-sort",
        &[("x", x), ("y", y), ("u", zero), ("v", v)],
    );
    (x, y)
}

#[test]
fn ls_sort() {
    let m = Mutations::new();
    let mut np = Np::new();
    ls_sort_rows(&mut np, 2);
    np.rows.accept(&m);
    // Rejected: the levels are not equivalent (`isEquiv` gives `some false`).
    let mut np = Np::new();
    ls_sort_rows(&mut np, 1);
    np.rows.reject(
        &m,
        &missing("ClEq"),
        Expect::Bus(Bus::ClEq),
        "sorts of different levels",
    );
}

/// `LevelShape (Sort 0 → Sort 0) (Sort 0 → Sort (max 0 0))`, the bodies related or not.
fn ls_pi_rows(body: bool) -> Np {
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let (bx, by) = if body {
        ls_sort_rows(&mut np, 2)
    } else {
        let zero = np.rows.zero();
        let v = np.rows.max(zero, zero);
        (s0, np.rows.sort(v))
    };
    np.row("np-compare-ls-refl", &[("e", s0)]);
    let (x, y) = (np.rows.pi(s0, bx), np.rows.pi(s0, by));
    let parts = [("a", s0), ("bx", bx), ("a2", s0), ("by", by)];
    np.row(
        "np-compare-ls-pi",
        &[&[("x", x), ("y", y)][..], &parts].concat(),
    );
    np
}

#[test]
fn ls_pi() {
    let m = Mutations::new();
    ls_pi_rows(true).rows.accept(&m);
    // Rejected: the bodies have no level shape.
    ls_pi_rows(false).rows.reject(
        &m,
        &missing("NpLS"),
        Expect::Bus(Bus::NpLS),
        "pi with unrelated bodies",
    );
}

#[test]
fn at() {
    let m = Mutations::new();
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    np.cmp_at_refl(0, 0, s0);
    np.rows.accept(&m);
    // Rejected: a derivation of fuel 4097, over the comparison limit.
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    np.assume_k(Bus::NpCmp, &[0, 1, 4097, 0, s0, s0]);
    let fields = [
        ("b", 0),
        ("h_c", 1),
        ("fuel", 4097),
        ("d", 0),
        ("x", s0),
        ("y", s0),
    ];
    np.row_k("np-compare-at", &fields);
    np.rows.reject(
        &m,
        "comparison limit",
        Expect::Bus(Bus::Range12),
        "at over the limit",
    );
}

#[test]
fn stream_cmp() {
    let m = Mutations::new();
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    np.cmp_at_refl(0, 0, s0);
    let fields = [("b", 0), ("h", 0), ("d", 0), ("x", s0), ("y", s0)];
    np.row_k("np-compare-stream-cmp", &fields);
    np.rows.accept(&m);
    // Rejected: the comparison is at another depth.
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    np.cmp_at_refl(0, 0, s0);
    let fields = [("b", 0), ("h", 0), ("d", 1), ("x", s0), ("y", s0)];
    np.row_k("np-compare-stream-cmp", &fields);
    np.rows.reject(
        &m,
        &missing("NpCmpAt"),
        Expect::Bus(Bus::NpCmpAt),
        "stream at another depth",
    );
}

/// `LambdaTeleAt.stop` at depth `d` over the closed domain `Sort 0` and `fvs`, with bodies `x`,
/// `y` opened to `body` (stated) and `body` typed at `d + 1`; derived at height `h`.
fn lam_stop_rows(np: &mut Np, h: u64, d: u64, fvs: &[u64], x: u64, y: u64, body: u64) {
    let s0 = np.rows.sort_zero();
    let (open, list) = np.open_cons(s0, fvs, d);
    let list_id = np.rows.exprs(&list);
    let fvs_id = np.rows.exprs(fvs);
    np.cmp_at_refl(0, d, s0);
    np.assume(Bus::NpInstL, &[x, list_id, 0, body]);
    if y != x {
        np.assume(Bus::NpInstL, &[y, list_id, 0, body]);
    }
    let ty = np.infer_fvar(0, 0, d + 1, body);
    let fields = [("b", 0), ("h", h), ("d", d), ("fvs", fvs_id), ("t1", s0)];
    let sides = [("x", x), ("t2", s0), ("y", y), ("body", body), ("ty", ty)];
    np.row_k(
        "np-compare-lam-stop",
        &[&fields[..], &sides, &open, &[("h_i", 0)]].concat(),
    );
}

#[test]
fn lam_stop() {
    let m = Mutations::new();
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let (b0, fv) = (np.rows.bvar(0), np.rows.fvar(0, s0));
    lam_stop_rows(&mut np, 1, 0, &[], b0, b0, fv);
    np.rows.accept(&m);
    // Rejected: the bodies `bvar 0` and `Sort 0` open to different terms; the row claims one.
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let (b0, fv) = (np.rows.bvar(0), np.rows.fvar(0, s0));
    let (open, list) = np.open_cons(s0, &[], 0);
    let list_id = np.rows.exprs(&list);
    let nil = np.rows.exprs(&[]);
    np.cmp_at_refl(0, 0, s0);
    np.assume(Bus::NpInstL, &[b0, list_id, 0, fv]);
    np.infer_fvar(0, 0, 1, fv);
    let fields = [("b", 0), ("h", 1), ("d", 0), ("fvs", nil), ("t1", s0)];
    let sides = [("x", b0), ("t2", s0), ("y", s0), ("body", fv), ("ty", s0)];
    np.row_k(
        "np-compare-lam-stop",
        &[&fields[..], &sides, &open, &[("h_i", 0)]].concat(),
    );
    np.rows.reject(
        &m,
        &missing("NpInstL"),
        Expect::Bus(Bus::NpInstL),
        "stop with different bodies",
    );
    // Rejected: both bodies are `λ`s, so `peel` applies and `stop` does not (the opened body
    // `λ _ : Sort 0. bvar 0` and its type are stated).
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let b0 = np.rows.bvar(0);
    let x = np.rows.lam(s0, b0);
    let ty = np.rows.pi(s0, s0);
    let (open, list) = np.open_cons(s0, &[], 0);
    let list_id = np.rows.exprs(&list);
    let nil = np.rows.exprs(&[]);
    np.cmp_at_refl(0, 0, s0);
    np.assume(Bus::NpInstL, &[x, list_id, 0, x]);
    np.assume_k(Bus::NpInfer, &[0, 0, 1, x, ty]);
    let fields = [("b", 0), ("h", 1), ("d", 0), ("fvs", nil), ("t1", s0)];
    let sides = [("x", x), ("t2", s0), ("y", x), ("body", x), ("ty", ty)];
    np.row_k(
        "np-compare-lam-stop",
        &[&fields[..], &sides, &open, &[("h_i", 0)]].concat(),
    );
    np.rows.reject(
        &m,
        "is not terminal",
        shape(&m, "np-compare-lam-stop"),
        "stop on two lambdas",
    );
}

/// `LambdaTeleAt.peel` at depth 0 of the bodies `λ _ : Sort 0. bvar 0` and `y`, the rest a
/// `stop` at depth 1.
fn lam_peel_rows(y_is_lam: bool) -> Np {
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let b0 = np.rows.bvar(0);
    let x = np.rows.lam(s0, b0);
    let y = if y_is_lam { x } else { s0 };
    let (open, list) = np.open_cons(s0, &[], 0);
    np.cmp_at_refl(0, 0, s0);
    let fv1 = np.rows.fvar(1, s0);
    lam_stop_rows(&mut np, 1, 1, &list, b0, b0, fv1);
    let nil = np.rows.exprs(&[]);
    let fields = [("b", 0), ("h", 2), ("n", 1), ("d", 0), ("fvs", nil)];
    let sides = [("t1", s0), ("x", x), ("t2", s0), ("y", y)];
    let parts = [("a", s0), ("cx", b0), ("a2", s0), ("cy", b0)];
    np.row_k(
        "np-compare-lam-peel",
        &[&fields[..], &sides, &parts, &open, &[("h_r", 1)]].concat(),
    );
    np
}

#[test]
fn lam_peel() {
    let m = Mutations::new();
    lam_peel_rows(true).rows.accept(&m);
    // Rejected: the second body is not a `λ`.
    lam_peel_rows(false).rows.reject(
        &m,
        SHAPE,
        shape(&m, "np-compare-lam-peel"),
        "peel without a lambda",
    );
}

/// `StreamCompareAt` of `λ _ : Sort 0. bvar 0` against itself through a `λ` telescope of `n`
/// peeled binders (`n = 0`: the `stop` row; otherwise the telescope is stated).
fn stream_lam_rows(n: u64) -> Np {
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let (b0, fv) = (np.rows.bvar(0), np.rows.fvar(0, s0));
    let x = np.rows.lam(s0, b0);
    let nil = np.rows.exprs(&[]);
    if n == 0 {
        lam_stop_rows(&mut np, 1, 0, &[], b0, b0, fv);
    } else {
        np.assume_k(Bus::NpLamTele, &[0, 1, n, 0, nil, s0, b0, s0, b0]);
    }
    let fields = [("b", 0), ("h", 2), ("d", 0), ("x", x), ("y", x), ("n", n)];
    let parts = [("t", s0), ("xb", b0), ("t2", s0), ("yb", b0), ("nil", nil)];
    np.row_k(
        "np-compare-stream-lam",
        &[&fields[..], &parts, &[("h_l", 1)]].concat(),
    );
    np
}

#[test]
fn stream_lam() {
    let m = Mutations::new();
    stream_lam_rows(0).rows.accept(&m);
    // Rejected: a telescope of 4097 binders, over the comparison limit.
    stream_lam_rows(4097).rows.reject(
        &m,
        "comparison limit",
        Expect::Bus(Bus::Range12),
        "stream lam over the limit",
    );
}

/// The field value `p - 1` of BabyBear: a natural `n - 1` at `n = 0`.
const MINUS_ONE: u64 = 2_013_265_920;

/// `cmp-pi`, `tele-next`, `tele-last` and `lam-peel` with each guard and height failing alone:
/// no fuel (`fuel = 0`, `n = 0`), the premise stated at `fuel - 1`; a premise read at the row's
/// own height, derived there too.
#[test]
fn guards_and_heights() {
    let m = Mutations::new();
    // `cmp-pi` at fuel 0.
    let mut np = cmp_pi_rows(true);
    let (s0, _) = sort0_and_pi(&mut np.rows);
    let nil = np.rows.exprs(&[]);
    np.assume_k(Bus::NpTele, &[0, 2, MINUS_ONE, 0, nil, s0, s0, s0, s0]);
    np.rows.set("np-compare-cmp-pi", 0, "fuel", 0);
    np.rows.reject(
        &m,
        "has no fuel",
        Expect::Bus(Bus::Range12),
        "cmp-pi at fuel 0",
    );
    // `cmp-pi` reading its telescope at its own height.
    let mut np = cmp_pi_rows(true);
    let s0 = np.rows.sort_zero();
    np.tele_last(3, 0, 0, &[], s0, s0);
    np.rows.set("np-compare-cmp-pi", 0, "h_t", 3);
    np.rows.reject(
        &m,
        BELOW,
        Expect::Bus(Bus::Range12),
        "cmp-pi telescope height",
    );
    // `tele-next` at fuel 0: its domain compared at fuel 0, its rest stated at `fuel - 1`.
    let mut np = tele_next_rows(2, 2);
    let (s0, _) = sort0_and_pi(&mut np.rows);
    np.cmp_refl(0, 0, 0, s0);
    let fv = np.rows.fvar(0, s0);
    let list = np.rows.exprs(&[fv]);
    np.assume_k(Bus::NpTele, &[0, 2, MINUS_ONE, 1, list, s0, s0, s0, s0]);
    np.rows.set("np-compare-tele-next", 0, "fuel", 0);
    np.rows.reject(
        &m,
        "has no fuel",
        Expect::Bus(Bus::Range12),
        "tele-next at fuel 0",
    );
    // `tele-next` and `tele-last` reading the domain comparison at their own height.
    let mut np = tele_next_rows(2, 2);
    let (s0, _) = sort0_and_pi(&mut np.rows);
    np.assume_k(Bus::NpCmp, &[0, 3, 1, 0, s0, s0]);
    np.rows.set("np-compare-tele-next", 0, "h_d", 3);
    np.rows.reject(
        &m,
        BELOW,
        Expect::Bus(Bus::Range12),
        "tele-next domain height",
    );
    for (height, value) in [("h_d", 2), ("h_b", 2)] {
        let mut np = Np::new();
        let s0 = np.rows.sort_zero();
        np.tele_last(2, 0, 0, &[], s0, s0);
        let d = if height == "h_d" { 0 } else { 1 };
        np.assume_k(Bus::NpCmp, &[0, 2, 0, d, s0, s0]);
        np.rows.set("np-compare-tele-last", 0, height, value);
        np.rows.reject(
            &m,
            BELOW,
            Expect::Bus(Bus::Range12),
            &format!("tele-last {height}"),
        );
    }
    // `lam-peel` peeling no binder, its rest stated at `n - 1`.
    let mut np = lam_peel_rows(true);
    let s0 = np.rows.sort_zero();
    let b0 = np.rows.bvar(0);
    let fv = np.rows.fvar(0, s0);
    let list = np.rows.exprs(&[fv]);
    np.assume_k(Bus::NpLamTele, &[0, 1, MINUS_ONE, 1, list, s0, b0, s0, b0]);
    np.rows.set("np-compare-lam-peel", 0, "n", 0);
    np.rows.reject(
        &m,
        "peels no binder",
        Expect::Bus(Bus::Range12),
        "lam-peel at n = 0",
    );
    // `lam-peel` reading its rest at its own height.
    let mut np = lam_peel_rows(true);
    let s0 = np.rows.sort_zero();
    let b0 = np.rows.bvar(0);
    let fv = np.rows.fvar(0, s0);
    let list = np.rows.exprs(&[fv]);
    np.assume_k(Bus::NpLamTele, &[0, 2, 0, 1, list, s0, b0, s0, b0]);
    np.rows.set("np-compare-lam-peel", 0, "h_r", 2);
    np.rows
        .reject(&m, BELOW, Expect::Bus(Bus::Range12), "lam-peel rest height");
}

/// The opened domain of a telescope over a non-empty `fvs`: `tele-last` at depth 1 over
/// `[fvar 0]` with the domain `bvar 0` on both sides, opened to `fvar 0` (`NpInstL`), whose
/// local is `fvar 1 : fvar 0`. Refused: the local at another depth, and the new list not
/// `[local] ++ fvs`.
#[test]
fn open_cons_over_a_variable() {
    let m = Mutations::new();
    let build = || {
        let mut np = Np::new();
        let s0 = np.rows.sort_zero();
        let f0 = np.rows.fvar(0, s0);
        let b0 = np.rows.bvar(0);
        let fvs = np.rows.exprs(&[f0]);
        np.assume(Bus::NpInstL, &[b0, fvs, 0, f0]);
        let fv = np.rows.fvar(1, f0);
        let nil = np.rows.exprs(&[]);
        let one = np.rows.exprs(&[fv]);
        let out = np.concat(&[fv], &[f0]);
        np.cmp_refl(0, 0, 1, f0);
        np.assume(Bus::NpInstL, &[s0, out, 0, s0]);
        np.cmp_refl(0, 0, 2, s0);
        let fields = [("b", 0), ("h", 2), ("fuel", 0), ("d", 1), ("fvs", fvs)];
        let sides = [
            ("a", b0),
            ("x", s0),
            ("a2", b0),
            ("y", s0),
            ("ox", s0),
            ("oy", s0),
        ];
        let open = [
            ("left", f0),
            ("opened", f0),
            ("fv", fv),
            ("nil", nil),
            ("one", one),
            ("fvs_prime", out),
        ];
        np.row_k(
            "np-compare-tele-last",
            &[&fields[..], &sides, &open, &[("h_d", 1), ("h_b", 1)]].concat(),
        );
        np
    };
    build().rows.accept(&m);
    let mut np = build();
    let s0 = np.rows.sort_zero();
    let f0 = np.rows.fvar(0, s0);
    let other = np.rows.fvar(2, f0);
    np.rows.set("np-compare-tele-last", 0, "fv", other);
    np.rows.reject(
        &m,
        SHAPE,
        shape(&m, "np-compare-tele-last"),
        "local at another depth",
    );
    let mut np = build();
    let s0 = np.rows.sort_zero();
    let f0 = np.rows.fvar(0, s0);
    let wrong = np.rows.exprs(&[f0]);
    np.assume(Bus::NpInstL, &[s0, wrong, 0, s0]);
    np.assume_k(Bus::NpCmp, &[0, 1, 0, 2, s0, s0]);
    np.rows.set("np-compare-tele-last", 0, "fvs_prime", wrong);
    np.rows.reject(
        &m,
        "missing structural premise Concat(",
        Expect::Bus(Bus::Concat),
        "new list not local :: fvs",
    );
}
