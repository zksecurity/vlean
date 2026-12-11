//! Controls of the `apps` rules (`docs/nested-public/apps.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, and a comparison of each relation with
//! its `vlean-conleche` mirror.

use vlean_circuit::air::Bus;
use vlean_conleche::classes::target_abs;
use vlean_conleche::expr::{self as cl, Expr as Cl, Literal, NatLit};
use vlean_conleche::level::Level as ClLevel;
use vlean_conleche::positivity::{nest_canon_sub, ph_app, replace_apps};

use super::harness::{air_of, Rows};
use super::np_tele::{next, take};
use super::*;

/// The rules of `docs/nested-public/apps.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-apps-repf-bvar",
    "np-apps-repf-hit",
    "np-apps-repf-keep",
    "np-apps-repf-high",
    "np-apps-repf-sort",
    "np-apps-repf-const",
    "np-apps-repf-app",
    "np-apps-repf-lam",
    "np-apps-repf-pi",
    "np-apps-repf-let",
    "np-apps-repf-lit",
    "np-apps-repf-proj",
    "np-apps-erase-bvar",
    "np-apps-erase-fvar",
    "np-apps-erase-sort",
    "np-apps-erase-const",
    "np-apps-erase-app",
    "np-apps-erase-lam",
    "np-apps-erase-pi",
    "np-apps-erase-let",
    "np-apps-erase-lit",
    "np-apps-erase-proj",
    "np-apps-phapp-const",
    "np-apps-phapp-step",
    "np-apps-phapp-badidx",
    "np-apps-phapp-badkind",
    "np-apps-phapp-zero",
    "np-apps-phapp-constn",
    "np-apps-phapp-other",
    "np-apps-repapps-app-hit",
    "np-apps-repapps-app-nophapp",
    "np-apps-repapps-app-levels",
    "np-apps-repapps-app-member",
    "np-apps-repapps-const-hit",
    "np-apps-repapps-const-nophapp",
    "np-apps-repapps-const-levels",
    "np-apps-repapps-const-member",
    "np-apps-repapps-lam",
    "np-apps-repapps-pi",
    "np-apps-repapps-let",
    "np-apps-repapps-proj",
    "np-apps-repapps-bvar",
    "np-apps-repapps-fvar",
    "np-apps-repapps-sort",
    "np-apps-repapps-lit",
    "np-apps-repconst-bvar",
    "np-apps-repconst-fvar",
    "np-apps-repconst-sort",
    "np-apps-repconst-lit",
    "np-apps-repconst-hit",
    "np-apps-repconst-miss-range",
    "np-apps-repconst-miss-member",
    "np-apps-repconst-miss-levels",
    "np-apps-repconst-app",
    "np-apps-repconst-lam",
    "np-apps-repconst-pi",
    "np-apps-repconst-let",
    "np-apps-repconst-proj",
];

/// Rows over a certificate with slots, and the slots standing for con-leche names `0, 1, 2, 3`
/// (`Nat`, an inductive, first, for projections).
struct Ctx {
    rows: Rows,
    slots: [u64; 4],
}

fn fresh() -> Ctx {
    let cert = emit(INDUCTIVES, &["Nat"]);
    let slots = ["Nat", "Nat.zero", "Nat.succ", "Nat.rec"]
        .map(|name| nested::slot_named(&cert, name) as u64);
    Ctx {
        rows: Rows::from_certificate(cert),
        slots,
    }
}

impl Ctx {
    fn level(&mut self, l: &ClLevel) -> u64 {
        match l {
            ClLevel::Zero => self.rows.zero(),
            ClLevel::Succ(l) => {
                let l = self.level(l);
                self.rows.succ(l)
            }
            ClLevel::Param(i) => self.rows.param(*i),
            _ => unreachable!("only zero, succ and param are generated"),
        }
    }

    fn levels(&mut self, us: &[ClLevel]) -> u64 {
        let ids: Vec<_> = us.iter().map(|l| self.level(l)).collect();
        self.rows.levels(&ids)
    }

    /// Store a con-leche term; name `k` is `slots[k]`.
    fn store(&mut self, e: &Cl) -> u64 {
        match e {
            Cl::BVar(i) => self.rows.bvar(*i),
            Cl::FVar(i, ty) => {
                let ty = self.store(ty);
                self.rows.fvar(*i, ty)
            }
            Cl::Sort(l) => {
                let l = self.level(l);
                self.rows.sort(l)
            }
            Cl::Const(name, us) => {
                let us = self.levels(us);
                self.rows.cnst(self.slots[*name as usize], us)
            }
            Cl::App(f, a) => {
                let (f, a) = (self.store(f), self.store(a));
                self.rows.app(f, a)
            }
            Cl::Lam(t, b) => {
                let (t, b) = (self.store(t), self.store(b));
                self.rows.lam(t, b)
            }
            Cl::ForallE(t, b) => {
                let (t, b) = (self.store(t), self.store(b));
                self.rows.pi(t, b)
            }
            Cl::LetE(t, x, b) => {
                let (t, x, b) = (self.store(t), self.store(x), self.store(b));
                self.rows.let_(t, x, b)
            }
            Cl::Lit(Literal::NatVal(_)) => self.rows.nat(7),
            Cl::Proj(name, i, x) => {
                let x = self.store(x);
                self.rows.proj(self.slots[*name as usize], *i, x)
            }
            Cl::Lit(Literal::StrVal(value)) => self.rows.node(ExprNode::Str {
                value: value.clone(),
            }),
        }
    }

    fn exprs(&mut self, xs: &[Cl]) -> Vec<u64> {
        xs.iter().map(|x| self.store(x)).collect()
    }

    /// Add the rows deriving `Get(xs, i)` and return the entry.
    fn get(&mut self, xs: &[u64], i: usize) -> u64 {
        let (&last, prefix) = xs.split_last().expect("index within the array");
        let (a, p) = (self.rows.exprs(xs), self.rows.exprs(prefix));
        if i + 1 == xs.len() {
            let fields = [("a", a), ("p", p), ("e", last), ("i", i as u64)];
            self.rows.row("get-last", &fields);
            return last;
        }
        let e = self.get(prefix, i);
        let fields = [
            ("a", a),
            ("p", p),
            ("e", e),
            ("tail", last),
            ("i", i as u64),
        ];
        self.rows.row("get-prev", &fields);
        e
    }

    /// Add the rows deriving `IndMember(c, block)` for the constants `block` and return the bit.
    fn member(&mut self, slot: u64, block: &[u64]) -> u64 {
        let id = self.rows.exprs(block);
        let Some((&entry, prefix)) = block.split_last() else {
            self.rows
                .row("ind-member-nil", &[("block", id), ("c", slot)]);
            return 0;
        };
        let inner = self.member(slot, prefix);
        let ExprNode::Const { slot: t, .. } = self.rows.expr(entry).node else {
            unreachable!("names are constants")
        };
        let bit = u64::from(t == slot || inner == 1);
        let p = self.rows.exprs(prefix);
        let fields = [
            ("bit", bit),
            ("block", id),
            ("c", slot),
            ("entry", entry),
            ("inner", inner),
            ("p", p),
            ("t", t),
        ];
        self.rows.row("ind-member-snoc", &fields);
        bit
    }

    /// The fields `c`, `m`/`t`, `entry`, `pre` of a row reading `names.findIdx? (· == c) =
    /// some m`, with its `Get`, `NpTake` and `IndMember` rows.
    fn find_idx(
        &mut self,
        names: &[u64],
        slot: u64,
        m: usize,
        index: &'static str,
    ) -> Vec<(&'static str, u64)> {
        let entry = self.get(names, m);
        let pre = take(&mut self.rows, names, m as u64);
        assert_eq!(self.member(slot, &names[..m]), 0);
        vec![
            ("c", slot),
            (index, m as u64),
            ("entry", entry),
            ("pre", pre),
        ]
    }

    /// The fields `s`, `l` of a row building `fvar(_, sort zero)`.
    fn sort_zero(&mut self) -> [(&'static str, u64); 2] {
        [("s", self.rows.sort_zero()), ("l", self.rows.zero())]
    }

    /// Add the row of the compound case of `e` (`relation` maps every child by `map`) and
    /// return `out`; `None` if `e` is not compound.
    fn compound(
        &mut self,
        relation: &str,
        base: &[(&'static str, u64)],
        e: u64,
        map: &mut dyn FnMut(&mut Self, u64) -> u64,
    ) -> Option<u64> {
        let node = self.rows.expr(e).node.clone();
        let (case, children, out): (_, Vec<(&str, u64)>, u64) = match node {
            ExprNode::App { function, argument } => {
                let (h, a) = (map(self, function), map(self, argument));
                let out = self.rows.app(h, a);
                let children = vec![
                    ("h", function),
                    ("a", argument),
                    ("h_prime", h),
                    ("a_prime", a),
                ];
                ("app", children, out)
            }
            ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => {
                let lam = matches!(node, ExprNode::Lam { .. });
                let (t, b) = (map(self, domain), map(self, body));
                let out = if lam {
                    self.rows.lam(t, b)
                } else {
                    self.rows.pi(t, b)
                };
                let children = vec![
                    ("t", domain),
                    ("body", body),
                    ("t_prime", t),
                    ("body_prime", b),
                ];
                (if lam { "lam" } else { "pi" }, children, out)
            }
            ExprNode::Let { ty, value, body } => {
                let (t, x, b) = (map(self, ty), map(self, value), map(self, body));
                let out = self.rows.let_(t, x, b);
                let children = vec![
                    ("t", ty),
                    ("x", value),
                    ("body", body),
                    ("t_prime", t),
                    ("x_prime", x),
                    ("body_prime", b),
                ];
                ("let", children, out)
            }
            ExprNode::Proj {
                structure,
                index,
                target,
            } => {
                let t = map(self, target);
                let out = self.rows.proj(structure, index, t);
                ("proj", vec![("t", target), ("t_prime", t)], out)
            }
            _ => return None,
        };
        let fields = [base, &[("e", e), ("out", out)], &children].concat();
        self.rows
            .row(&format!("np-apps-{relation}-{case}"), &fields);
        Some(out)
    }

    /// Add the rows deriving `NpRepF(e, f)` and return the image.
    fn repf(&mut self, e: u64, f: &[u64]) -> u64 {
        let fid = self.rows.exprs(f);
        let base = [("f", fid)];
        if let ExprNode::Fvar { level: i, .. } = self.rows.expr(e).node {
            let fields = [("e", e), ("f", fid), ("i", i)];
            if i as usize >= f.len() {
                self.rows.row("np-apps-repf-high", &fields);
                return e;
            }
            let x = self.get(f, i as usize);
            let sentinel = self.rows.expr(x).node == ExprNode::Bvar { index: 0 };
            let rule = if sentinel { "keep" } else { "hit" };
            self.rows.row(
                &format!("np-apps-repf-{rule}"),
                &[&fields[..], &[("x", x)]].concat(),
            );
            return if sentinel { e } else { x };
        }
        self.compound("repf", &base, e, &mut |ctx, x| ctx.repf(x, f))
            .unwrap_or_else(|| self.leaf("repf", &base, e))
    }

    /// Add the rows deriving `NpErase(e)` and return the image.
    fn erase(&mut self, e: u64) -> u64 {
        if let ExprNode::Fvar { level: i, .. } = self.rows.expr(e).node {
            let s = self.rows.sort_zero();
            let out = self.rows.fvar(i, s);
            let fields = [&[("e", e), ("i", i), ("out", out)][..], &self.sort_zero()].concat();
            self.rows.row("np-apps-erase-fvar", &fields);
            return out;
        }
        self.compound("erase", &[], e, &mut |ctx, x| ctx.erase(x))
            .unwrap_or_else(|| self.leaf("erase", &[], e))
    }

    /// Add the row of the leaf case of `e` (`.bvar`, `.sort`, `.const`, `.lit`) that `relation`
    /// returns unchanged, and return `e`.
    fn leaf(&mut self, relation: &str, base: &[(&'static str, u64)], e: u64) -> u64 {
        let case = match self.rows.expr(e).node {
            ExprNode::Bvar { .. } => "bvar",
            ExprNode::Sort { .. } => "sort",
            ExprNode::Const { .. } => "const",
            ExprNode::Nat { .. } | ExprNode::Str { .. } => "lit",
            ref node => unreachable!("{node:?} is not a leaf"),
        };
        let fields = [base, &[("e", e)]].concat();
        self.rows
            .row(&format!("np-apps-{relation}-{case}"), &fields);
        e
    }

    /// Add the rows deriving `NpPhApp(e, b, n)` and return `phApp? b e n`.
    fn phapp(&mut self, e: u64, b: u64, n: u64) -> Option<(u64, u64)> {
        let base = [("e", e), ("b", b)];
        let row = |ctx: &mut Self, case: &str, extra: &[(&str, u64)]| {
            ctx.rows.row(
                &format!("np-apps-phapp-{case}"),
                &[&base[..], extra].concat(),
            );
        };
        match self.rows.expr(e).node {
            ExprNode::Const { slot, levels } if n == 0 => {
                row(self, "const", &[("c", slot), ("us", levels)]);
                Some((slot, levels))
            }
            ExprNode::Const { .. } => {
                row(self, "constn", &[("k", n - 1)]);
                None
            }
            ExprNode::App { .. } if n == 0 => {
                row(self, "zero", &[]);
                None
            }
            ExprNode::App { function, argument } => {
                let fields = [("k", n - 1), ("f", function), ("x", argument)];
                match self.rows.expr(argument).node {
                    ExprNode::Fvar { level: j, .. } if j == b + n - 1 => {
                        let result = self.phapp(function, b, n - 1);
                        let (ok, c, us) = result.map_or((0, 0, 0), |(c, us)| (1, c, us));
                        row(
                            self,
                            "step",
                            &[&fields[..], &[("ok", ok), ("c", c), ("us", us)]].concat(),
                        );
                        result
                    }
                    ExprNode::Fvar { level: j, .. } => {
                        row(self, "badidx", &[&fields[..], &[("j", j)]].concat());
                        None
                    }
                    _ => {
                        row(self, "badkind", &fields);
                        None
                    }
                }
            }
            _ => {
                row(self, "other", &[("n", n)]);
                None
            }
        }
    }

    /// Add the rows deriving `NpRepApps(e, names, us, b, n)` (`replaceApps (nestCanonSub names
    /// us n) b n e`) and return the image.
    fn repapps(&mut self, e: u64, names: &[u64], us: u64, b: u64, n: u64) -> u64 {
        let ids = self.rows.exprs(names);
        let base = [("names", ids), ("us", us), ("b", b), ("n", n)];
        let node = self.rows.expr(e).node.clone();
        let shape = match node {
            ExprNode::App { .. } => "app",
            ExprNode::Const { .. } => "const",
            _ => {
                let mut map = |ctx: &mut Self, x| ctx.repapps(x, names, us, b, n);
                if let Some(out) = self.compound("repapps", &base, e, &mut map) {
                    return out;
                }
                let case = match node {
                    ExprNode::Bvar { .. } => "bvar",
                    ExprNode::Fvar { .. } => "fvar",
                    ExprNode::Sort { .. } => "sort",
                    _ => "lit",
                };
                let fields = [&base[..], &[("e", e)]].concat();
                self.rows.row(&format!("np-apps-repapps-{case}"), &fields);
                return e;
            }
        };
        let (case, extra) = match self.phapp(e, b, n) {
            None => ("nophapp", vec![]),
            Some((c, v)) if v != us => {
                self.rows.assume(Bus::NpLvNeqA, &[v, us]);
                ("levels", vec![("c", c), ("v", v)])
            }
            Some((c, _)) => {
                let slot_of = |rows: &Rows, x: u64| match rows.expr(x).node {
                    ExprNode::Const { slot, .. } => slot,
                    _ => unreachable!("names are constants"),
                };
                match names.iter().position(|&x| slot_of(&self.rows, x) == c) {
                    Some(m) => {
                        let mut fields = self.find_idx(names, c, m, "m");
                        let s = self.rows.sort_zero();
                        let out = self.rows.fvar(n + m as u64, s);
                        fields.extend(self.sort_zero());
                        fields.extend([("e", e), ("out", out)]);
                        let rule = format!("np-apps-repapps-{shape}-hit");
                        self.rows.row(&rule, &[&base[..], &fields].concat());
                        return out;
                    }
                    None => {
                        assert_eq!(self.member(c, names), 0);
                        ("member", vec![("c", c)])
                    }
                }
            }
        };
        let rule = format!("np-apps-repapps-{shape}-{case}");
        let fields = [&base[..], &extra].concat();
        if shape == "const" {
            self.rows.row(&rule, &[&fields[..], &[("e", e)]].concat());
            return e;
        }
        let ExprNode::App { function, argument } = node else {
            unreachable!()
        };
        let h = self.repapps(function, names, us, b, n);
        let a = self.repapps(argument, names, us, b, n);
        let out = self.rows.app(h, a);
        let children = [
            ("e", e),
            ("out", out),
            ("h", function),
            ("a", argument),
            ("h_prime", h),
            ("a_prime", a),
        ];
        self.rows.row(&rule, &[&fields[..], &children].concat());
        out
    }

    /// Add the rows deriving `NpRepConst(e, names, us, holes)` (`targetAbs names us holes e`) and
    /// return the image.
    fn repconst(&mut self, e: u64, names: &[u64], us: u64, holes: &[u64]) -> u64 {
        let (ids, hids) = (self.rows.exprs(names), self.rows.exprs(holes));
        let base = [("names", ids), ("us", us), ("holes", hids), ("e", e)];
        let node = self.rows.expr(e).node.clone();
        let (case, extra, out) = match node {
            ExprNode::Const { levels, .. } if levels != us => {
                self.rows.assume(Bus::NpLvNeqA, &[levels, us]);
                ("miss-levels", vec![("v", levels)], e)
            }
            ExprNode::Const { slot, .. } => {
                let slot_of = |rows: &Rows, x: u64| match rows.expr(x).node {
                    ExprNode::Const { slot, .. } => slot,
                    _ => unreachable!("names are constants"),
                };
                match names.iter().position(|&x| slot_of(&self.rows, x) == slot) {
                    None => {
                        assert_eq!(self.member(slot, names), 0);
                        ("miss-member", vec![("c", slot)], e)
                    }
                    Some(t) => {
                        let fields = self.find_idx(names, slot, t, "t");
                        if t < holes.len() {
                            let out = self.get(holes, t);
                            ("hit", [&fields[..], &[("out", out)]].concat(), out)
                        } else {
                            ("miss-range", fields, e)
                        }
                    }
                }
            }
            ExprNode::Bvar { .. } => ("bvar", vec![], e),
            ExprNode::Fvar { .. } => ("fvar", vec![], e),
            ExprNode::Sort { .. } => ("sort", vec![], e),
            ExprNode::Nat { .. } | ExprNode::Str { .. } => ("lit", vec![], e),
            _ => {
                let base = [("names", ids), ("us", us), ("holes", hids)];
                let mut map = |ctx: &mut Self, x| ctx.repconst(x, names, us, holes);
                return self.compound("repconst", &base, e, &mut map).unwrap();
            }
        };
        let rule = format!("np-apps-repconst-{case}");
        self.rows.row(&rule, &[&base[..], &extra].concat());
        out
    }
}

const NAT: Name = 0;
const ZERO: Name = 1;
const SUCC: Name = 2;
type Name = vlean_conleche::Name;

fn c0(name: Name) -> Cl {
    cl::cnst(name, vec![])
}

fn fv(i: u64) -> Cl {
    cl::fvar(i, cl::sort0())
}

fn seven() -> Cl {
    Cl::Lit(Literal::NatVal(NatLit::from_u128(7)))
}

fn one() -> ClLevel {
    vlean_conleche::level::succ(ClLevel::Zero)
}

/// Add a row of the compound case of `e` for `relation` in which the first child is claimed to
/// map to itself (its image is not derived) and the others are derived by `map`; the expected
/// failure is the missing fact on that child.
fn child_kept(
    ctx: &mut Ctx,
    relation: &str,
    base: &[(&'static str, u64)],
    e: u64,
    keep: usize,
    map: &mut dyn FnMut(&mut Ctx, u64) -> u64,
) {
    let mut next = 0;
    ctx.compound(relation, base, e, &mut |ctx, x| {
        let at = next;
        next += 1;
        if at == keep {
            x
        } else {
            map(ctx, x)
        }
    })
    .expect("a compound term");
}

/// The compound terms with `x` as child `keep` (0: [`compounds`]; 1: the second child of an
/// application, a `λ`, a `∀` and a `let`; 2: a `let`'s body).
fn compounds_at(x: &Cl, keep: usize) -> Vec<(&'static str, Cl)> {
    let s = cl::sort0();
    match keep {
        0 => compounds(x).to_vec(),
        1 => vec![
            ("app", cl::app(s.clone(), x.clone())),
            ("lam", cl::lam(s.clone(), x.clone())),
            ("pi", cl::pi(s.clone(), x.clone())),
            ("let", cl::let_e(s.clone(), x.clone(), s.clone())),
        ],
        _ => vec![("let", cl::let_e(s.clone(), s, x.clone()))],
    }
}

/// The four compound terms over `x` and a sort: `app x s`, `λ x, s`, `∀ x, s`, `let x s s`,
/// and `x.0` (with `x` first in each).
fn compounds(x: &Cl) -> [(&'static str, Cl); 5] {
    let s = cl::sort0();
    [
        ("app", cl::app(x.clone(), s.clone())),
        ("lam", cl::lam(x.clone(), s.clone())),
        ("pi", cl::pi(x.clone(), s.clone())),
        ("let", cl::let_e(x.clone(), s.clone(), s.clone())),
        ("proj", cl::proj(NAT, 0, x.clone())),
    ]
}

/// Reject, for each compound case of `relation`, a row keeping a first child that `map`
/// changes: `x` is such a child.
fn reject_compounds(
    relation: &str,
    bus: Bus,
    x: &Cl,
    setup: &dyn Fn(&mut Ctx) -> Vec<(&'static str, u64)>,
    map: &dyn Fn(&mut Ctx, u64) -> u64,
) {
    let m = Mutations::new();
    for keep in 0..3 {
        for (case, e) in compounds_at(x, keep) {
            // `replaceApps`'s `.app` case is the whole-application case, not a compound one.
            if relation == "repapps" && case == "app" {
                continue;
            }
            let mut ctx = fresh();
            let base = setup(&mut ctx);
            let e = ctx.store(&e);
            child_kept(&mut ctx, relation, &base, e, keep, &mut |ctx, y| {
                map(ctx, y)
            });
            let reason = format!("missing structural premise NestedPublic({bus:?}");
            let label = format!("{relation} {case} keeps its child {keep}");
            ctx.rows.reject(&m, &reason, Expect::Bus(bus), &label);
        }
    }
    // `proj` concluding at another index than its own (`Nat` is the fixture's one inductive, so
    // another structure would fail the store's own projection check first).
    {
        let (structure, index) = (NAT, 1);
        let mut ctx = fresh();
        let base = setup(&mut ctx);
        let e = ctx.store(&cl::proj(NAT, 0, x.clone()));
        ctx.compound(relation, &base, e, &mut |ctx, y| map(ctx, y))
            .expect("a projection");
        let rule = format!("np-apps-{relation}-proj");
        let t = {
            let row = ctx.rows.nth(&rule, 0);
            let vlean_cert::Field::Integer(t) = row.fields["t_prime"] else {
                unreachable!()
            };
            t
        };
        let other = ctx.rows.proj(ctx.slots[structure as usize], index, t);
        ctx.rows.set(&rule, 0, "out", other);
        let label = format!("{relation} proj at structure {structure}, index {index}");
        ctx.rows
            .reject(&m, "shape mismatch", Expect::Air(air_of(&m, &rule)), &label);
    }
}

/// A rejected row of `rule` over the fields `fields`, expected at the rule's AIR.
fn reject_air(ctx: &mut Ctx, rule: &str, fields: &[(&str, u64)], reason: &str, label: &str) {
    let m = Mutations::new();
    ctx.rows.row(rule, fields);
    ctx.rows
        .reject(&m, reason, Expect::Air(air_of(&m, rule)), label);
}

/// A rejected row of `rule` over the fields `fields`, expected at `bus`.
fn reject_bus(ctx: &mut Ctx, rule: &str, fields: &[(&str, u64)], bus: Bus, label: &str) {
    let m = Mutations::new();
    ctx.rows.row(rule, fields);
    let reason = match bus {
        Bus::IndMember => "missing structural premise Member".to_string(),
        bus => format!("missing structural premise NestedPublic({bus:?}"),
    };
    ctx.rows.reject(&m, &reason, Expect::Bus(bus), label);
}

/// Each leaf case of `replaceFVars` with a term of another kind.
fn leaf_misfits() -> [(&'static str, Cl); 4] {
    [
        ("bvar", cl::sort0()),
        ("sort", cl::bvar(0)),
        ("const", fv(0)),
        ("lit", c0(NAT)),
    ]
}

/// `replaceFVars` at the array `f` read as the contract does: `f[i]` unless `i ≥ |f|` or
/// `f[i]` is `bvar 0`.
fn repf_expected(f: &[Cl], e: &Cl) -> Cl {
    let map = |i: u64| f.get(i as usize).filter(|x| **x != cl::bvar(0)).cloned();
    cl::replace_fvars(&map, e)
}

/// The map of the `repf` controls: `[Nat, bvar 0]`.
fn repf_map() -> [Cl; 2] {
    [c0(NAT), cl::bvar(0)]
}

#[test]
fn repf() {
    let m = Mutations::new();
    // Accepted: every case.
    let mut ctx = fresh();
    let t = cl::pi(fv(0), cl::app(cl::sort0(), cl::app(c0(NAT), seven())));
    let v = cl::lam(fv(1), cl::app(fv(5), cl::bvar(0)));
    let e = cl::let_e(t, v, cl::proj(NAT, 0, fv(0)));
    let f = ctx.exprs(&repf_map());
    let id = ctx.store(&e);
    let expected = ctx.store(&repf_expected(&repf_map(), &e));
    assert_eq!(ctx.repf(id, &f), expected);
    ctx.rows.accept(&m);
    let setup = |ctx: &mut Ctx| {
        let f = ctx.exprs(&repf_map());
        (ctx.rows.exprs(&f), f)
    };
    // Rejected: each leaf case on a term of another kind (a mapped variable for `const`).
    for (case, other) in leaf_misfits() {
        let mut ctx = fresh();
        let (fid, _) = setup(&mut ctx);
        let fields = [("f", fid), ("e", ctx.store(&other))];
        let rule = format!("np-apps-repf-{case}");
        reject_air(&mut ctx, &rule, &fields, "shape mismatch", &rule);
    }
    // Rejected: `hit` at the sentinel.
    let mut ctx = fresh();
    let (fid, f) = setup(&mut ctx);
    let (x, sentinel) = (ctx.store(&fv(1)), ctx.get(&f, 1));
    let fields = [("e", x), ("f", fid), ("i", 1), ("x", sentinel)];
    reject_air(
        &mut ctx,
        "np-apps-repf-hit",
        &fields,
        "misreads the sentinel",
        "hit bvar 0",
    );
    // Rejected: `keep` at a mapped variable.
    let mut ctx = fresh();
    let (fid, f) = setup(&mut ctx);
    let (x, image) = (ctx.store(&fv(0)), ctx.get(&f, 0));
    let fields = [("e", x), ("f", fid), ("i", 0), ("x", image)];
    reject_air(
        &mut ctx,
        "np-apps-repf-keep",
        &fields,
        "misreads the sentinel",
        "keep Nat",
    );
    // Rejected: `high` below the map's length.
    let mut ctx = fresh();
    let (fid, _) = setup(&mut ctx);
    let x = ctx.store(&fv(1));
    let fields = [("e", x), ("f", fid), ("i", 1)];
    ctx.rows.row("np-apps-repf-high", &fields);
    let label = "high at 1 of 2";
    ctx.rows.reject(
        &m,
        "below the map's length",
        Expect::Bus(Bus::Range12),
        label,
    );
    // Rejected: each compound case with its first child kept.
    reject_compounds(
        "repf",
        Bus::NpRepF,
        &fv(0),
        &|ctx| vec![("f", setup(ctx).0)],
        &|ctx, x| {
            let f = setup(ctx).1;
            ctx.repf(x, &f)
        },
    );
}

#[test]
fn erase() {
    let m = Mutations::new();
    // Accepted: every case.
    let mut ctx = fresh();
    let s1 = cl::sort(one());
    let x = cl::fvar(2, s1.clone());
    let t = cl::pi(
        x.clone(),
        cl::app(cl::sort0(), cl::app(cl::bvar(0), seven())),
    );
    let v = cl::lam(cl::app(x.clone(), c0(NAT)), x.clone());
    let e = cl::let_e(t, v, cl::proj(NAT, 0, x.clone()));
    let id = ctx.store(&e);
    let expected = ctx.store(&cl::erase_fvar_tys(&e));
    assert_eq!(ctx.erase(id), expected);
    ctx.rows.accept(&m);
    // Rejected: each leaf case on a term of another kind (a variable for `const`).
    for (case, other) in leaf_misfits() {
        let mut ctx = fresh();
        let fields = [("e", ctx.store(&other))];
        let rule = format!("np-apps-erase-{case}");
        reject_air(&mut ctx, &rule, &fields, "shape mismatch", &rule);
    }
    // Rejected: the variable keeps its annotation `Sort 1`.
    let mut ctx = fresh();
    let y = ctx.store(&x);
    let (s, l) = (ctx.store(&s1), ctx.level(&one()));
    let fields = [("e", y), ("i", 2), ("out", y), ("s", s), ("l", l)];
    reject_air(
        &mut ctx,
        "np-apps-erase-fvar",
        &fields,
        "at sort zero",
        "fvar keeps Sort 1",
    );
    reject_compounds("erase", Bus::NpErase, &x, &|_| vec![], &|ctx, y| {
        ctx.erase(y)
    });
}

#[test]
fn phapp() {
    let m = Mutations::new();
    // Accepted: `Nat.zero fvar2 fvar3` at `b = 2`, `n = 2` (const, step), and every failure.
    let mut ctx = fresh();
    let head = c0(ZERO);
    let spine = cl::mk_app_n(head.clone(), &[fv(2), fv(3)]);
    let cases = [
        (spine.clone(), 2),
        (cl::app(head.clone(), fv(5)), 1),
        (cl::app(head.clone(), cl::sort0()), 1),
        (cl::app(head.clone(), fv(2)), 0),
        (head.clone(), 1),
        (cl::sort0(), 0),
        (fv(2), 3),
    ];
    for (e, n) in &cases {
        let id = ctx.store(e);
        let expected = ph_app(2, e, *n).map(|(c, us)| (ctx.slots[c as usize], ctx.levels(&us)));
        assert_eq!(ctx.phapp(id, 2, *n), expected, "{e:?} {n}");
    }
    ctx.rows.accept(&m);
    let rule = |case: &str| format!("np-apps-phapp-{case}");
    let shape = "shape mismatch";
    // Rejected: each case on a term of another shape.
    let mut ctx = fresh();
    let (app, us) = (ctx.store(&cl::app(head.clone(), fv(2))), ctx.levels(&[]));
    let fields = [("e", app), ("b", 2), ("c", ctx.slots[1]), ("us", us)];
    reject_air(&mut ctx, &rule("const"), &fields, shape, "const on an app");
    let mut ctx = fresh();
    let app = ctx.store(&cl::app(head.clone(), fv(3)));
    let (f, x) = (ctx.store(&head), ctx.store(&fv(3)));
    let us = ctx.levels(&[]);
    ctx.phapp(f, 2, 0);
    let fields = [("e", app), ("b", 2), ("k", 0), ("f", f), ("x", x)];
    let result = [("ok", 1), ("c", ctx.slots[1]), ("us", us)];
    reject_air(
        &mut ctx,
        &rule("step"),
        &[&fields[..], &result].concat(),
        shape,
        "step at fvar 3",
    );
    let mut ctx = fresh();
    let app = ctx.store(&cl::app(head.clone(), fv(2)));
    let (f, x) = (ctx.store(&head), ctx.store(&fv(2)));
    let fields = [("e", app), ("b", 2), ("k", 0), ("f", f), ("x", x), ("j", 2)];
    reject_air(
        &mut ctx,
        &rule("badidx"),
        &fields,
        "index is b + n",
        "badidx at b + n",
    );
    let mut ctx = fresh();
    let app = ctx.store(&cl::app(head.clone(), fv(2)));
    let (f, x) = (ctx.store(&head), ctx.store(&fv(2)));
    let fields = [("e", app), ("b", 2), ("k", 0), ("f", f), ("x", x)];
    reject_air(
        &mut ctx,
        &rule("badkind"),
        &fields,
        shape,
        "badkind at an fvar",
    );
    let mut ctx = fresh();
    let c = ctx.store(&head);
    reject_air(
        &mut ctx,
        &rule("zero"),
        &[("e", c), ("b", 0)],
        shape,
        "zero on a const",
    );
    let mut ctx = fresh();
    let a = ctx.store(&cl::app(head.clone(), fv(2)));
    let fields = [("e", a), ("b", 0), ("k", 0)];
    reject_air(
        &mut ctx,
        &rule("constn"),
        &fields,
        shape,
        "constn on an app",
    );
    let mut ctx = fresh();
    let c = ctx.store(&head);
    let fields = [("e", c), ("b", 0), ("n", 1)];
    reject_air(&mut ctx, &rule("other"), &fields, shape, "other on a const");
    // Rejected: a step claiming `some` over a failed inner spine.
    let mut ctx = fresh();
    let inner = cl::app(head.clone(), cl::sort0());
    let e = ctx.store(&cl::app(inner.clone(), fv(3)));
    let (f, x, us) = (ctx.store(&inner), ctx.store(&fv(3)), ctx.levels(&[]));
    ctx.phapp(f, 2, 1);
    let fields = [("e", e), ("b", 2), ("k", 1), ("f", f), ("x", x)];
    let result = [("ok", 1), ("c", ctx.slots[1]), ("us", us)];
    let fields = [&fields[..], &result].concat();
    reject_bus(
        &mut ctx,
        &rule("step"),
        &fields,
        Bus::NpPhApp,
        "step over none",
    );
}

/// Add a second empty level array (a structural copy of `[]` under a new id) and return its id;
/// the rows are re-indexed from the certificate so that the copy can be built on.
fn copy_of_empty_levels(ctx: &mut Ctx) -> u64 {
    let levels = &mut ctx.rows.certificate_mut().stores.level_arrays;
    let seq = levels.rows.iter().map(|row| row.seq + 1).max().unwrap_or(0);
    levels.rows.push(vlean_cert::Row {
        seq,
        tag: 0,
        node: vlean_cert::LevelArray {
            node: vlean_cert::ArrayNode::Nil,
            len: 0,
            lpb: 0,
        },
    });
    let copy = seq * u64::from(levels.providers);
    ctx.rows = Rows::from_certificate(ctx.rows.certificate().clone());
    assert_ne!(copy, ctx.levels(&[]));
    copy
}

/// The group of the `repapps` and `repconst` controls: `[Nat, Nat.zero]` at no levels.
fn group(ctx: &mut Ctx) -> (Vec<u64>, u64, u64) {
    let names = ctx.exprs(&[c0(NAT), c0(ZERO)]);
    let (ids, us) = (ctx.rows.exprs(&names), ctx.levels(&[]));
    (names, ids, us)
}

#[test]
fn repapps() {
    let m = Mutations::new();
    // Accepted: every case, at `n = 2` and at `n = 0` (`b = 0`).
    let mut ctx = fresh();
    let z1 = cl::cnst(ZERO, vec![ClLevel::Zero]);
    let spine = |h: Cl| cl::mk_app_n(h, &[fv(0), fv(1)]);
    let value = cl::pi(spine(z1.clone()), spine(c0(SUCC)));
    let body = cl::proj(NAT, 0, cl::app(seven(), cl::sort0()));
    let e2 = cl::let_e(cl::lam(cl::bvar(0), spine(c0(ZERO))), value, body);
    let e0 = cl::app(cl::app(c0(ZERO), z1.clone()), c0(SUCC));
    let (names, _, us) = group(&mut ctx);
    for (e, n) in [(&e2, 2), (&e0, 0)] {
        let sub = nest_canon_sub(&[NAT, ZERO], &[], n);
        let expected = replace_apps(&sub, 0, n, e);
        let (id, expected) = (ctx.store(e), ctx.store(&expected));
        assert_eq!(ctx.repapps(id, &names, us, 0, n), expected);
    }
    ctx.rows.accept(&m);
    let rule = |case: &str| format!("np-apps-repapps-{case}");
    let base = |ctx: &mut Ctx, n| {
        let (_, ids, us) = group(ctx);
        vec![("names", ids), ("us", us), ("b", 0), ("n", n)]
    };
    // Rejected: a hit at the second of two equal names (not the first index).
    let mut ctx = fresh();
    let twice = ctx.exprs(&[c0(ZERO), c0(ZERO)]);
    let (ids, us) = (ctx.rows.exprs(&twice), ctx.levels(&[]));
    let z = ctx.store(&c0(ZERO));
    ctx.phapp(z, 0, 0);
    let entry = ctx.get(&twice, 1);
    let pre = take(&mut ctx.rows, &twice, 1);
    let (s, l) = (ctx.rows.sort_zero(), ctx.rows.zero());
    let out = ctx.rows.fvar(1, s);
    let fields = [
        ("names", ids),
        ("us", us),
        ("b", 0),
        ("n", 0),
        ("e", z),
        ("c", ctx.slots[1]),
        ("m", 1),
        ("entry", entry),
        ("pre", pre),
        ("out", out),
        ("s", s),
        ("l", l),
    ];
    reject_bus(
        &mut ctx,
        &rule("const-hit"),
        &fields,
        Bus::IndMember,
        "hit at the second",
    );
    // Rejected: an application hit at the wrong hole.
    let mut ctx = fresh();
    let e = ctx.store(&spine(c0(ZERO)));
    let names = group(&mut ctx).0;
    ctx.repapps(e, &names, us, 0, 2);
    let wrong = ctx.store(&fv(2));
    ctx.rows.set(&rule("app-hit"), 0, "out", wrong);
    let air = Expect::Air(air_of(&m, &rule("app-hit")));
    ctx.rows.reject(&m, "expects fvar", air, "hole 2");
    // Rejected: the misses where the hole is `some`; `levels-copy` reads the head's levels at a
    // copy of `us` under another id, structurally equal, so no `NpLvNeqA` holds either.
    for (shape, case, bus) in [
        ("app", "nophapp", Bus::NpPhApp),
        ("app", "levels", Bus::NpLvNeqA),
        ("app", "levels-copy", Bus::NpLvNeqA),
        ("app", "member", Bus::IndMember),
        ("const", "nophapp", Bus::NpPhApp),
        ("const", "levels", Bus::NpLvNeqA),
        ("const", "levels-copy", Bus::NpLvNeqA),
        ("const", "member", Bus::IndMember),
    ] {
        let mut ctx = fresh();
        let (names, _, us) = group(&mut ctx);
        let n = if shape == "app" { 2 } else { 0 };
        let v = if case == "levels-copy" {
            copy_of_empty_levels(&mut ctx)
        } else {
            us
        };
        let head = ctx.rows.cnst(ctx.slots[1], v);
        let e = if shape == "app" {
            let (x0, x1) = (ctx.store(&fv(0)), ctx.store(&fv(1)));
            let h = ctx.rows.app(head, x0);
            ctx.rows.app(h, x1)
        } else {
            head
        };
        ctx.phapp(e, 0, n);
        let mut fields = base(&mut ctx, n);
        fields.push(("e", e));
        match case {
            "levels" | "levels-copy" => fields.extend([("c", ctx.slots[1]), ("v", v)]),
            "member" => fields.push(("c", ctx.slots[1])),
            _ => {}
        }
        let case = case.trim_end_matches("-copy");
        if shape == "app" {
            let ExprNode::App {
                function: h,
                argument: a,
            } = ctx.rows.expr(e).node
            else {
                unreachable!()
            };
            let (h2, a2) = (
                ctx.repapps(h, &names, us, 0, n),
                ctx.repapps(a, &names, us, 0, n),
            );
            let out = ctx.rows.app(h2, a2);
            fields.extend([
                ("h", h),
                ("a", a),
                ("h_prime", h2),
                ("a_prime", a2),
                ("out", out),
            ]);
        }
        let label = format!("{shape}-{case} at a hole");
        reject_bus(
            &mut ctx,
            &rule(&format!("{shape}-{case}")),
            &fields,
            bus,
            &label,
        );
    }
    // Rejected: each leaf case on a term of another kind.
    for (case, other) in [
        ("bvar", cl::sort0()),
        ("fvar", cl::bvar(0)),
        ("sort", fv(0)),
        ("lit", cl::sort0()),
    ] {
        let mut ctx = fresh();
        let mut fields = base(&mut ctx, 0);
        fields.push(("e", ctx.store(&other)));
        reject_air(
            &mut ctx,
            &rule(case),
            &fields,
            "shape mismatch",
            &format!("{case} leaf"),
        );
    }
    reject_compounds(
        "repapps",
        Bus::NpRepApps,
        &c0(ZERO),
        &|ctx| base(ctx, 0),
        &|ctx, x| {
            let (names, _, us) = group(ctx);
            ctx.repapps(x, &names, us, 0, 0)
        },
    );
}

#[test]
fn repconst() {
    let m = Mutations::new();
    // Accepted: every case.
    let mut ctx = fresh();
    let z1 = cl::cnst(ZERO, vec![ClLevel::Zero]);
    let holes_cl = [fv(9)];
    let body = cl::proj(
        NAT,
        0,
        cl::app(cl::app(seven(), c0(SUCC)), cl::app(fv(0), cl::sort0())),
    );
    let e = cl::let_e(
        cl::lam(cl::bvar(0), c0(NAT)),
        cl::pi(c0(ZERO), z1.clone()),
        body,
    );
    let (names, _, us) = group(&mut ctx);
    let holes = ctx.exprs(&holes_cl);
    let expected = target_abs(&[NAT, ZERO], &[], &holes_cl, &e);
    let (id, expected) = (ctx.store(&e), ctx.store(&expected));
    assert_eq!(ctx.repconst(id, &names, us, &holes), expected);
    ctx.rows.accept(&m);
    let rule = |case: &str| format!("np-apps-repconst-{case}");
    let base = |ctx: &mut Ctx| {
        let (_, ids, us) = group(ctx);
        let holes = ctx.exprs(&[fv(9)]);
        vec![
            ("names", ids),
            ("us", us),
            ("holes", ctx.rows.exprs(&holes)),
        ]
    };
    // Rejected: a hit at the second of two equal names.
    let mut ctx = fresh();
    let twice = ctx.exprs(&[c0(NAT), c0(NAT)]);
    let holes = ctx.exprs(&[fv(9), fv(8)]);
    let (ids, us, hids) = (
        ctx.rows.exprs(&twice),
        ctx.levels(&[]),
        ctx.rows.exprs(&holes),
    );
    let e = ctx.store(&c0(NAT));
    let entry = ctx.get(&twice, 1);
    let pre = take(&mut ctx.rows, &twice, 1);
    let out = ctx.get(&holes, 1);
    let fields = [
        ("names", ids),
        ("us", us),
        ("holes", hids),
        ("e", e),
        ("c", ctx.slots[0]),
        ("t", 1),
        ("entry", entry),
        ("pre", pre),
        ("out", out),
    ];
    reject_bus(
        &mut ctx,
        &rule("hit"),
        &fields,
        Bus::IndMember,
        "hit at the second",
    );
    // Rejected: `miss-range` inside the holes.
    let mut ctx = fresh();
    let (names, _, _) = group(&mut ctx);
    let mut fields = base(&mut ctx);
    let e = ctx.store(&c0(NAT));
    fields.push(("e", e));
    fields.extend(ctx.find_idx(&names, ctx.slots[0], 0, "t"));
    ctx.rows.row(&rule("miss-range"), &fields);
    ctx.rows.reject(
        &m,
        "below the holes' length",
        Expect::Bus(Bus::Range12),
        "range at 0",
    );
    // Rejected: `miss-member` on a member, `miss-levels` at equal levels.
    let mut ctx = fresh();
    let mut fields = base(&mut ctx);
    fields.extend([("e", ctx.store(&c0(NAT))), ("c", ctx.slots[0])]);
    reject_bus(
        &mut ctx,
        &rule("miss-member"),
        &fields,
        Bus::IndMember,
        "member Nat",
    );
    let mut ctx = fresh();
    let mut fields = base(&mut ctx);
    let us = ctx.levels(&[]);
    fields.extend([("e", ctx.store(&c0(ZERO))), ("v", us)]);
    reject_bus(
        &mut ctx,
        &rule("miss-levels"),
        &fields,
        Bus::NpLvNeqA,
        "levels []",
    );
    // Rejected: each leaf case on a term of another kind.
    for (case, other) in [
        ("bvar", cl::sort0()),
        ("fvar", cl::bvar(0)),
        ("sort", fv(0)),
        ("lit", cl::sort0()),
    ] {
        let mut ctx = fresh();
        let mut fields = base(&mut ctx);
        fields.push(("e", ctx.store(&other)));
        reject_air(
            &mut ctx,
            &rule(case),
            &fields,
            "shape mismatch",
            &format!("{case} leaf"),
        );
    }
    reject_compounds(
        "repconst",
        Bus::NpRepConst,
        &c0(NAT),
        &|ctx| base(ctx),
        &|ctx, x| {
            let (names, _, us) = group(ctx);
            let holes = ctx.exprs(&[fv(9)]);
            ctx.repconst(x, &names, us, &holes)
        },
    );
}

/// A small term with constants (names `0..3` at levels `[]`, `[zero]`, `[param 1]`), literals,
/// projections and spines `c x_b … x_{b+k-1}` that `phApp?` reads at `b = 1`.
fn term(seed: &mut u64, depth: u32) -> Cl {
    let pick = next(seed) % if depth == 0 { 6 } else { 12 };
    let child = |seed: &mut u64| term(seed, depth - 1);
    let levels = |seed: &mut u64| match next(seed) % 3 {
        0 => vec![],
        1 => vec![ClLevel::Zero],
        _ => vec![ClLevel::Param(1)],
    };
    match pick {
        0 => cl::bvar(next(seed) % 3),
        1 => cl::fvar(next(seed) % 4, cl::sort0()),
        2 => cl::fvar(next(seed) % 4, cl::sort(one())),
        3 => cl::sort0(),
        4 => seven(),
        5 | 6 => cl::cnst(next(seed) % 4, levels(seed)),
        7 => {
            let head = cl::cnst(next(seed) % 4, levels(seed));
            let args: Vec<_> = (0..next(seed) % 3).map(|k| fv(1 + k)).collect();
            cl::mk_app_n(head, &args)
        }
        8 => cl::app(child(seed), child(seed)),
        9 => {
            if next(seed).is_multiple_of(2) {
                cl::lam(child(seed), child(seed))
            } else {
                cl::pi(child(seed), child(seed))
            }
        }
        10 => cl::let_e(child(seed), child(seed), child(seed)),
        _ => cl::proj(NAT, next(seed) % 2, child(seed)),
    }
}

/// On 40 small terms each, the rows derive exactly con-leche's `replaceFVars` (at maps with and
/// without sentinels), `eraseFVarTys`, `phApp?`, `replaceApps (nestCanonSub …)` and `targetAbs`,
/// and both checkers accept.
#[test]
fn apps_agree_with_conleche() {
    let m = Mutations::new();
    let mut ctx = fresh();
    let mut seed = 3;
    let maps = [
        vec![c0(NAT), cl::bvar(0), fv(7)],
        vec![cl::bvar(0)],
        vec![],
        vec![cl::sort0(), c0(SUCC), cl::bvar(0), fv(1)],
    ];
    let groups: [(&[Name], Vec<ClLevel>); 3] = [
        (&[NAT, ZERO], vec![]),
        (&[ZERO, ZERO, SUCC], vec![ClLevel::Zero]),
        (&[3], vec![ClLevel::Param(1)]),
    ];
    let (mut hits, mut some) = (0, 0);
    for case in 0..40 {
        let e = term(&mut seed, 3);
        let id = ctx.store(&e);
        let f = &maps[case % maps.len()];
        let (f_ids, expected) = (ctx.exprs(f), ctx.store(&repf_expected(f, &e)));
        assert_eq!(ctx.repf(id, &f_ids), expected, "repf {case}");
        let expected = ctx.store(&cl::erase_fvar_tys(&e));
        assert_eq!(ctx.erase(id), expected, "erase {case}");
        for n in 0..3 {
            let expected = ph_app(1, &e, n).map(|(c, us)| (ctx.slots[c as usize], ctx.levels(&us)));
            some += usize::from(expected.is_some());
            assert_eq!(ctx.phapp(id, 1, n), expected, "phapp {case} {n}");
        }
        let (group, us) = &groups[case % groups.len()];
        let n = (case % 3) as u64;
        // A whole application of a group member at the group's levels, beside the term.
        let member = cl::cnst(group[case % group.len()], us.clone());
        let args: Vec<_> = (1..=n).map(fv).collect();
        let e = cl::app(e, cl::mk_app_n(member, &args));
        let id = ctx.store(&e);
        let names = ctx.exprs(&group.iter().map(|&k| c0(k)).collect::<Vec<_>>());
        let lv = ctx.levels(us);
        let sub = nest_canon_sub(group, us, n);
        let image = replace_apps(&sub, 1, n, &e);
        hits += usize::from(image != e);
        let expected = ctx.store(&image);
        assert_eq!(
            ctx.repapps(id, &names, lv, 1, n),
            expected,
            "repapps {case}"
        );
        let holes_cl: Vec<_> = (0..case % 3).map(|k| fv(10 + k as u64)).collect();
        let holes = ctx.exprs(&holes_cl);
        let expected = ctx.store(&target_abs(group, us, &holes_cl, &e));
        assert_eq!(
            ctx.repconst(id, &names, lv, &holes),
            expected,
            "repconst {case}"
        );
    }
    assert!(hits > 30 && some > 5, "{hits} replaced, {some} spines");
    ctx.rows.accept(&m);
}

/// The review's remaining `apps` controls: a string literal through each relation's `lit` case
/// (accepted), `phapp-other` on an application, `repf-keep` at `bvar 1`, the `repapps` miss
/// rows without a child's image or at another output, and `repconst-hit` past the holes, at
/// another output, and `miss-levels` at a copy of `[]`.
#[test]
fn apps_more_premises() {
    let m = Mutations::new();
    let lit = Cl::Lit(Literal::StrVal("ab".into()));
    // Accepted: the string literal through each relation.
    let mut ctx = fresh();
    let e = ctx.store(&lit);
    ctx.repf(e, &[]);
    ctx.erase(e);
    let (names, _, us) = group(&mut ctx);
    ctx.repapps(e, &names, us, 0, 0);
    let holes = ctx.exprs(&[fv(9)]);
    ctx.repconst(e, &names, us, &holes);
    ctx.rows.accept(&m);
    // `phapp-other` on an application.
    let mut ctx = fresh();
    let e = ctx.store(&cl::app(fv(0), fv(1)));
    ctx.rows
        .row("np-apps-phapp-other", &[("e", e), ("b", 0), ("n", 0)]);
    ctx.rows.reject_at(
        &m,
        "shape mismatch",
        &["group-np-replace"],
        &[],
        "phapp-other on an application",
    );
    // `repf-keep` at `bvar 1`, which is no sentinel.
    let mut ctx = fresh();
    let f = ctx.exprs(&[cl::bvar(1)]);
    let fid = ctx.rows.exprs(&f);
    let x = ctx.get(&f, 0);
    let e = ctx.store(&fv(0));
    ctx.rows.row(
        "np-apps-repf-keep",
        &[("e", e), ("f", fid), ("i", 0), ("x", x)],
    );
    ctx.rows.reject_at(
        &m,
        "misreads the sentinel",
        &["group-np-replace"],
        &[],
        "repf-keep at bvar 1",
    );
    // `repapps` on `Nat.succ x0 x1` at `n = 2`: `app-member` at the top, `app-nophapp` at its
    // head `Nat.succ x0`.
    let build = || {
        let mut ctx = fresh();
        let (names, _, us) = group(&mut ctx);
        let e = ctx.store(&cl::mk_app_n(c0(SUCC), &[fv(0), fv(1)]));
        ctx.repapps(e, &names, us, 0, 2);
        ctx
    };
    let mut ctx = build();
    ctx.rows.remove("np-apps-repapps-fvar", 1);
    ctx.rows.reject_at(
        &m,
        "NpRepApps(",
        &[],
        &[Bus::NpRepApps],
        "app-member without its argument's image",
    );
    let mut ctx = build();
    ctx.rows.remove("np-apps-repapps-const-nophapp", 0);
    ctx.rows.reject_at(
        &m,
        "NpRepApps(",
        &[],
        &[Bus::NpRepApps],
        "app-nophapp without its head's image",
    );
    for rule in ["np-apps-repapps-app-member", "np-apps-repapps-app-nophapp"] {
        let mut ctx = build();
        let s0 = ctx.rows.sort_zero();
        ctx.rows.set(rule, 0, "out", s0);
        let buses: &[Bus] = if rule == "np-apps-repapps-app-nophapp" {
            &[Bus::NpRepApps]
        } else {
            &[]
        };
        ctx.rows.reject_at(
            &m,
            "shape mismatch",
            &["group-np-replace"],
            buses,
            &format!("{rule} at another output"),
        );
    }
    // `repconst-hit` on `Zero` (name 1 of `[Nat, Nat.zero]`) over the one hole `fvar 9`.
    let hit = || {
        let mut ctx = fresh();
        let (names, _, us) = group(&mut ctx);
        let holes = ctx.exprs(&[fv(9)]);
        let e = ctx.store(&c0(NAT));
        ctx.repconst(e, &names, us, &holes);
        ctx
    };
    let mut ctx = hit();
    ctx.rows.set("np-apps-repconst-hit", 0, "t", 1);
    ctx.rows.reject_at(
        &m,
        "missing structural premise Get(",
        &[],
        &[Bus::Get, Bus::Range12, Bus::NpTake],
        "repconst-hit past the holes",
    );
    let mut ctx = hit();
    let s0 = ctx.rows.sort_zero();
    ctx.rows.set("np-apps-repconst-hit", 0, "out", s0);
    ctx.rows.reject_at(
        &m,
        "missing structural premise Get(",
        &[],
        &[Bus::Get],
        "repconst-hit at another output",
    );
    // `repconst-miss-levels` at a copy of `[]` under another id: no `NpLvNeqA` holds.
    let mut ctx = fresh();
    let (names, ids, us) = group(&mut ctx);
    let _ = names;
    let v = copy_of_empty_levels(&mut ctx);
    let e = ctx.rows.cnst(ctx.slots[1], v);
    let holes = ctx.rows.exprs(&[]);
    ctx.rows.row(
        "np-apps-repconst-miss-levels",
        &[
            ("names", ids),
            ("us", us),
            ("holes", holes),
            ("e", e),
            ("v", v),
        ],
    );
    ctx.rows.reject_at(
        &m,
        "NpLvNeqA(",
        &[],
        &[Bus::NpLvNeqA],
        "repconst-miss-levels at a copy of []",
    );
}
