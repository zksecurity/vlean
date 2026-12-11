//! The rows of the nested public rules (`docs/nested-public/<family>.json`) for a certificate
//! [`Produced`] by [`super::produce`].
//!
//! # Layout
//!
//! * [`sink`]: the emission interface [`Sink`] (intern a level, an expression or an array, map a
//!   constant to its slot, add a row) and [`CertSink`], its implementation over a materialized
//!   certificate. The circuit's kernel tests implement it over their `Rows`
//!   (`crates/vlean-circuit/tests/kernel/tests/nested_public/producer.rs`).
//! * [`cx`]: the context [`Cx`]: the key `K = (block, first)`, the five bundles, the translation of
//!   con-leche terms into store ids (judged terms in A2, view entries raw;
//!   `docs/nested-public/contract.md` §0), row dedup and the facts stated for families that do not
//!   emit yet ([`Cx::assume`]).
//! * [`main`]: rows of the main catalog's list relations the rules read (`Concat`, `Get`, `Spine`,
//!   `Apps`).
//! * [`roots`]: the judgment checks `check_relaxed` makes, observed; the roots of `infer` and
//!   `compare` until the families that read them emit.
//! * one module per family, named as the family, registered in [`FAMILIES`].
//!
//! # Adding a family's emitter
//!
//! Work only in `emit/<family>.rs`. The module already exists: it holds `EMITS`, `roots`, and one
//! *stub* function per bus of the family that an emitting family reads. A stub computes the fact's
//! values (from the con-leche function or the witness) and states it with [`Cx::assume`]; the
//! tests then state it by hand.
//!
//! 1. For each stub, keep its signature and replace its body by the emission of the rows that
//!    derive the fact: one row per derivation node or per case of the function, exactly the rules
//!    of `docs/nested-public/<family>.json`, every field of the schema, through [`Cx::keyed`] (rows
//!    whose first fields are `block`, `first`), [`Cx::row`] or [`Cx::ranked`]. Read premises of
//!    another family by calling that family's function (never by computing its fact yourself);
//!    main-catalog relations through [`main`]. A recursive judgment's function returns its height
//!    `h`: 0 for a row without recursive premise, else one more than the largest premise height
//!    (`docs/nested-public/contract.md` §0, "Heights"). Add functions for buses no one called yet
//!    the same way.
//! 2. Translate terms with [`Cx::e`]/[`Cx::l`] (judged, in the level representation),
//!    [`Cx::e_in`]/[`Cx::entry_type`] (view entries, raw), [`Cx::raw`] (vlean terms); build nodes
//!    with the [`Cx`] constructors. Never build a store node outside the sink: structural equality
//!    must be id equality.
//! 3. Set `EMITS = true`. If the family judges something `check_relaxed` checks at the top
//!    (`walk`, `select`, `header`, …), emit those roots in its `roots`.
//! 4. Test: add the family to the emitted families of
//!    `crates/vlean-circuit/tests/kernel/tests/nested_public/producer.rs` and run
//!    `cargo test -p vlean-circuit --test kernel -- nested_public::producer`; the facts the test
//!    states by hand shrink to the remaining stubs. A row the derivation justifies but the circuit
//!    or the replay refuses is a finding against the rule or the contract as often as against the
//!    emitter: check the Lean before changing the emitter, and file contract issues.

pub mod catalog;
pub mod cx;
pub mod digest;
pub mod fields;
pub mod main;
pub mod pending;
pub mod roots;
pub mod sink;

pub mod apart;
pub mod apps;
pub mod classes;
pub mod compare;
pub mod generator;
pub mod header;
pub mod infer;
pub mod iota;
pub mod level;
pub mod occur;
pub mod recursor;
pub mod seal;
pub mod select;
pub mod select_reads;
pub mod shift;
pub mod tables;
pub mod tele;
pub mod view;
pub mod walk;
pub mod walk_reads;

#[cfg(test)]
mod tests;

pub use cx::Cx;
pub use sink::{source_blocks, CertSink, Id, Sink, SourceBlock};

use super::Produced;

/// A family's emitter: whether its functions emit rows (rather than state facts), and its roots.
pub struct Family {
    pub name: &'static str,
    pub emits: bool,
    pub roots: fn(&mut Cx),
}

/// The 18 families, in `vlean_cert::schema::NESTED_PUBLIC_FAMILIES` order.
pub const FAMILIES: [Family; 18] = [
    Family {
        name: "shift",
        emits: shift::EMITS,
        roots: shift::roots,
    },
    Family {
        name: "apps",
        emits: apps::EMITS,
        roots: apps::roots,
    },
    Family {
        name: "occur",
        emits: occur::EMITS,
        roots: occur::roots,
    },
    Family {
        name: "tele",
        emits: tele::EMITS,
        roots: tele::roots,
    },
    Family {
        name: "level",
        emits: level::EMITS,
        roots: level::roots,
    },
    Family {
        name: "header",
        emits: header::EMITS,
        roots: header::roots,
    },
    Family {
        name: "view",
        emits: view::EMITS,
        roots: view::roots,
    },
    Family {
        name: "infer",
        emits: infer::EMITS,
        roots: infer::roots,
    },
    Family {
        name: "compare",
        emits: compare::EMITS,
        roots: compare::roots,
    },
    Family {
        name: "walk",
        emits: walk::EMITS,
        roots: walk::roots,
    },
    Family {
        name: "classes",
        emits: classes::EMITS,
        roots: classes::roots,
    },
    Family {
        name: "generator",
        emits: generator::EMITS,
        roots: generator::roots,
    },
    Family {
        name: "select",
        emits: select::EMITS,
        roots: select::roots,
    },
    Family {
        name: "apart",
        emits: apart::EMITS,
        roots: apart::roots,
    },
    Family {
        name: "recursor",
        emits: recursor::EMITS,
        roots: recursor::roots,
    },
    Family {
        name: "iota",
        emits: iota::EMITS,
        roots: iota::roots,
    },
    Family {
        name: "tables",
        emits: tables::EMITS,
        roots: tables::roots,
    },
    Family {
        name: "seal",
        emits: seal::EMITS,
        roots: seal::roots,
    },
];

/// Every constant name the certificate's views resolve (the last view contains the others): the
/// constants whose slots the rows may mention.
pub fn constants(x: &Produced) -> Vec<u64> {
    let roles = &vlean_conleche::context::no_roles;
    let view = vlean_conleche::layout::rules_bundle(&x.before, roles, &x.src, &x.p, &x.w).view;
    view.consts.iter().map(|c| c.name()).collect()
}

/// The facts the emitted rows read and no emitted row provides, by bus name, with field values in
/// contract order (the key included).
pub type Assumed = Vec<(&'static str, Vec<Id>)>;

/// Emit the rows of `x` reachable from the roots of the families named `families` into `sink`,
/// for the block admitted from rank `first` to rank `q`. Rows of other families are emitted as the
/// rows read them (when the family emits) or their facts are returned as assumed.
pub fn emit(
    sink: &mut dyn Sink,
    x: &Produced,
    first: u64,
    q: u64,
    families: &[&str],
) -> Result<Assumed, String> {
    for f in families {
        if !FAMILIES.iter().any(|g| g.name == *f) {
            return Err(format!("no nested public family {f}"));
        }
    }
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut cx = Cx::new(sink, x, first, q);
        cx.sealed = families.contains(&"seal");
        for f in FAMILIES.iter().filter(|f| families.contains(&f.name)) {
            (f.roots)(&mut cx);
        }
        cx.assumed().to_vec()
    }))
    .map_err(|panic| {
        panic
            .downcast_ref::<&str>()
            .map(|s| s.to_string())
            .or_else(|| panic.downcast_ref::<String>().cloned())
            .unwrap_or_default()
    })
}
