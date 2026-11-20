//! Recompute the intended B4 publication roots from the selected Init declarations.
//! Reads just the export. The batch partition and the library shapes are consumer inputs.
use eyre::{ensure, OptionExt, Result};
use std::{collections::BTreeMap, fs::File, io::BufReader};
use vlean_hash as h;

fn main() -> Result<()> {
    let mut export = vlean_import::Import::new();
    export.read(BufReader::new(File::open(
        std::env::args_os().nth(1).ok_or_eyre("missing export")?,
    )?))?;
    let mut leaves = BTreeMap::new();
    let groups: &[&[&str]] = &[
        &["Nat", "Nat.zero", "Nat.succ", "Nat.rec"],
        &["And", "And.intro", "And.rec"],
        &["False", "False.rec"],
        &["Iff", "Iff.intro", "Iff.rec"],
        &["Iff.mpr", "Iff.mp"],
    ];
    let downstream = ["And.left", "And.right", "iff_iff_implies_and_implies"];
    let names = groups
        .iter()
        .flat_map(|g| g.iter().copied())
        .chain(downstream)
        .collect::<std::collections::HashSet<_>>();
    for i in 0..export.decls.len() {
        let d = &export.decls[i];
        let name = export.name_string(d.name);
        if names.contains(name.as_str()) {
            ensure!(
                export.axiom_sets[d.axioms as usize].is_empty(),
                "unexpected axiom bound"
            );
            ensure!(
                leaves
                    .insert(name, h::leaf(&export.core(i as u32)))
                    .is_none(),
                "ambiguous name"
            );
        }
    }
    ensure!(leaves.len() == names.len(), "missing selected declaration");
    let batches = groups
        .iter()
        .map(|g| h::leaf_tree(&g.iter().map(|n| leaves[*n]).collect::<Vec<_>>()))
        .collect::<Vec<_>>();
    let r = h::leaf_tree(&batches);
    let [a, b, c] = downstream.map(|name| leaves[name]);
    let empty = h::empty();
    let left = h::node(&r, &a);
    let right = h::node(&r, &b);
    let combined = h::node(&right, &a);
    let duplicate = h::node(&left, &right);
    let extended = h::node(&combined, &c);
    let old = h::node(&duplicate, &c);
    let premise = h::node(&empty, &a);
    let mut roots = BTreeMap::new();
    for (dirs, from, to) in [
        (&["R0"][..], empty, r),
        (&["A", "Alift"], r, left),
        (&["Aclosed"], empty, left),
        (&["B", "Blift"], r, right),
        (&["Bclosed"], empty, right),
        (&["combined", "dedup"], empty, combined),
        (&["C", "Clift"], combined, extended),
        (&["finalC", "reused"], empty, extended),
        (&["slot"], empty, h::node(&left, &empty)),
        (&["duplicate"], empty, duplicate),
        (&["stale", "staleLift"], duplicate, old),
        (&["oldClosed"], empty, old),
        (&["newSlot"], empty, h::node(&combined, &empty)),
        (&["attached"], empty, h::node(&combined, &old)),
        (&["embedded"], premise, combined),
        (&["mixed"], premise, extended),
    ] {
        for dir in dirs {
            roots.insert(
                *dir,
                serde_json::json!({"before":h::to_u32s(&from),"after":h::to_u32s(&to)}),
            );
        }
    }
    println!("{}", serde_json::to_string_pretty(&roots)?);
    Ok(())
}
