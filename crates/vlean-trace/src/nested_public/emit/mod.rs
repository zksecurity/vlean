//! Emit a nested certificate from the selected families' roots. Cross-family premise
//! calls emit the rows they need. Recursive judgments return their derivation height
//! (zero at a leaf). See [`cx`] for the two representations of universe parameters.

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
