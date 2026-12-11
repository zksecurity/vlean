//! The `walk` facts that the `classes` rows read, stated by hand until the `walk` family emits:
//! each function computes the fact with the con-leche mirror over the source view and states it
//! with [`Cx::assume`]. When `walk` emits, its own function replaces the one here.

use vlean_conleche::positivity::{self, env_find};
use vlean_conleche::{Name, Nat};

use super::cx::Cx;
use super::sink::Id;

/// `NpContainerRes(K, container, nPc, cs)` (walk): `targetCtorsOf fe C = some (nPc, cs)` over the
/// source view, `cs` the constructors as `const(k, [])`.
pub fn container_res(cx: &mut Cx, container: Name) -> (Nat, Vec<Name>, Id) {
    let fe = cx.view(0).clone();
    let (n_pc, cs) = positivity::target_ctors_of(&fe, container)
        .unwrap_or_else(|| panic!("{container} is no container"));
    let names: Vec<Name> = cs.iter().map(|(cv, _)| cv.name).collect();
    let nil = cx.la(&[]);
    let ids: Vec<Id> = names
        .iter()
        .map(|n| {
            let slot = cx.slot(*n);
            cx.cnst(slot, nil)
        })
        .collect();
    let csi = cx.ea(&ids);
    let (k, slot) = (cx.key, cx.slot(container));
    cx.assume("NpContainerRes", &[k[0], k[1], slot, n_pc, csi]);
    (n_pc, names, csi)
}

/// `NpCtorEntry(K, container, k, ok, nPc, nF)` (walk): `nestCtorEntry C (find k)` over the
/// source view, at `some`.
pub fn ctor_entry(cx: &mut Cx, container: Name, k: Name) -> (Nat, Nat) {
    let find = env_find(cx.view(0));
    let ci = find(k).unwrap_or_else(|| panic!("{k} is not in the source view"));
    let (_, n_pc, n_f) = positivity::nest_ctor_entry(container, &ci)
        .unwrap_or_else(|| panic!("{k} is no constructor of {container}"));
    let (key, cs, ks) = (cx.key, cx.slot(container), cx.slot(k));
    cx.assume("NpCtorEntry", &[key[0], key[1], cs, ks, 1, n_pc, n_f]);
    (n_pc, n_f)
}
