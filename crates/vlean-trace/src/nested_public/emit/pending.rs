//! The `walk` facts that the `classes` rows read, emitted by the `walk` family's functions
//! ([`super::walk::container_res`], [`super::walk::ctor_entry`]).

use vlean_conleche::{Name, Nat};

use super::cx::Cx;
use super::sink::Id;

/// `NpContainerRes(K, container, nPc, cs)` (walk): `nestContainer ctx C = some (nPc, cs)` over
/// the source view, `cs` the constructors as `const(k, [])`.
pub fn container_res(cx: &mut Cx, container: Name) -> (Nat, Vec<Name>, Id) {
    super::walk::container_res(cx, container)
}

/// `NpCtorEntry(K, container, k, 1, nPc, nF)` (walk): `nestCtorEntry C (find k)` over the source
/// view, at `some`.
pub fn ctor_entry(cx: &mut Cx, container: Name, k: Name) -> (Nat, Nat) {
    super::walk::ctor_entry(cx, container, k)
        .unwrap_or_else(|| panic!("{k} is no constructor of {container}"))
}
