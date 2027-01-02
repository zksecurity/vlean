//! Facts of other families that only the `walk` rows read and whose emitter has no public function
//! for them yet: `NpViewCtor` (view), the `NpCtorList` chain of a block member (view) and `NpMap`
//! op 12 (shift, `grpHoles`). When the owning family adds its own function, it
//! replaces the one here.

use vlean_conleche::env::ConstantInfo;
use vlean_conleche::expr::{self, Expr};
use vlean_conleche::level::Level;
use vlean_conleche::{len, Name, Nat};

use super::catalog;
use super::cx::Cx;
use super::sink::Id;
use super::{main, view};

/// `NpViewCtor(K, 0, c, arity, type, np, nf, parent)` (view): `c` is `ctorInfo cv np nf parent`
/// in the source view, `type` raw, from the entry's `view` row ([`view::any`]). Returns the
/// fields `arity`, `type`, `np`, `nf`, `parent` and the entry.
pub fn view_ctor(cx: &mut Cx, c: Name) -> ([Id; 5], ConstantInfo) {
    let ci = cx.view(0).find(c);
    let Some(ConstantInfo::CtorInfo(cv, np, nf, parent)) = &ci else {
        panic!("the constant {c} is no constructor of the source view");
    };
    let f = [
        len(cv.level_params.len()),
        cx.e_in(&cv.ty, &cv.level_params),
        *np,
        *nf,
        cx.slot(*parent),
    ];
    let (lvl, _) = view::any(cx, c);
    assert_eq!(lvl, 0, "NpViewCtor of {c} read at another view level");
    (f, ci.unwrap())
}

/// `NpCtorList(c, n, cs)` over the constructors `ks` of `c`, member `i` of its block
/// (`NestedSources.lean:62`): `ctorlist-nil`, then one `ctorlist-step` per constructor, as the
/// `view` rows derive it. Returns `cs`.
pub fn ctor_list(cx: &mut Cx, c: Name, i: u64, ks: &[Name]) -> Id {
    let (ind, lnil, nil) = (cx.slot(c), cx.la(&[]), cx.ea(&[]));
    cx.row("np-view-ctorlist-nil", &[("c", ind), ("cs", nil)]);
    let mut names = vec![];
    for (j, &k) in ks.iter().enumerate() {
        catalog::ctor_of(cx, k, c, i, j as u64);
        let slot = cx.slot(k);
        let x = cx.cnst(slot, lnil);
        let p = cx.ea(&names);
        names.push(x);
        let cs = cx.ea(&names);
        cx.row(
            "np-view-ctorlist-step",
            &[
                ("c", ind),
                ("j", j as u64),
                ("p", p),
                ("k", slot),
                ("lnil", lnil),
                ("x", x),
                ("cs", cs),
            ],
        );
    }
    cx.ea(&names)
}

/// `NpMap(12, n1, 0, 0, [], la, xs, ys)`: `ys = grp.mapIdx fun i ty => .fvar (n1 + i) ty` over
/// the types in `grpHoles` (`Verify/Inductives/PosDeriv.lean:84–85`), core `mapIdx.go xs #[]`
/// (`Init/Data/List/MapIdx.lean:55–60`): one `hole-go-cons` per entry from `(0, #[])`, then
/// `hole-go-nil`. `la` is carried (the reader passes its `us`). Returns `ys`.
pub fn hole_map(cx: &mut Cx, n1: Nat, us: &[Level], xs: &[Expr]) -> Vec<Expr> {
    let la = cx.ls(us);
    let xi: Vec<Id> = xs.iter().map(|x| cx.e(x)).collect();
    let xsi = cx.ea(&xi);
    let ys: Vec<Expr> = xs
        .iter()
        .enumerate()
        .map(|(i, ty)| expr::fvar(n1 + len(i), ty.clone()))
        .collect();
    let yi: Vec<Id> = ys.iter().map(|y| cx.e(y)).collect();
    let ysi = cx.ea(&yi);
    let fixed = [("la", la), ("n1", n1), ("xs", xsi)];
    for j in 0..=xs.len() {
        let ea = cx.ea(&yi[..j]);
        let mut fields = fixed.to_vec();
        fields.extend([("n3", len(j)), ("ea", ea)]);
        if j == xs.len() {
            // `| [], acc => acc.toList`
            cx.row("np-shift-map-hole-go-nil", &fields);
        } else {
            // `| a :: as, acc => go as (acc.push (f acc.size a))`
            let x = main::get(cx, &xi, j);
            let ea2 = cx.ea(&yi[..=j]);
            fields.extend([("x", x), ("y", yi[j]), ("ea_prime", ea2), ("ys", ysi)]);
            cx.row("np-shift-map-hole-go-cons", &fields);
        }
    }
    ys
}
