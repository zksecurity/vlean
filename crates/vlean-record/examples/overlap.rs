//! Find other declarations that use exactly the same normalized rule rows.
//! Only the requested term's row IDs need to stay resident during the scan.
use eyre::{ensure, OptionExt, Result};
use rustc_hash::FxHashSet;
use std::path::Path;
use vlean_record::Registry;

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    ensure!(args.len() == 3, "usage: overlap REGISTRY NAME BYTE_LIMIT");
    let limit = args[2].parse()?;
    let mut reg = Registry::open(Path::new(&args[0]), limit)?;
    let target = reg
        .roots()
        .iter()
        .position(|root| root.names.contains(&args[1]))
        .ok_or_eyre("unknown declaration")?;
    let mut wanted = FxHashSet::default();
    reg.visit_rule_ids(target, limit, |id| {
        wanted.insert(id);
    })?;
    let mut shared = FxHashSet::default();
    let mut common = FxHashSet::default();
    let mut peers = Vec::new();
    for i in 0..reg.roots().len() {
        if i == target {
            continue;
        }
        common.clear();
        reg.visit_rule_ids(i, limit, |id| {
            if wanted.contains(&id) {
                common.insert(id);
            }
        })?;
        if !common.is_empty() {
            peers.push((common.len(), i));
            shared.extend(common.iter().copied());
        }
    }
    println!(
        "{} shares {} of {} distinct rows with {} other roots",
        args[1],
        shared.len(),
        wanted.len(),
        peers.len()
    );
    peers.sort_unstable_by_key(|&(n, i)| (std::cmp::Reverse(n), i));
    for (n, i) in peers.into_iter().take(10) {
        println!("{n}\t{}", reg.roots()[i].names.join(", "));
    }
    Ok(())
}
