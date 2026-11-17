//! Transport/schema audit of a completed coverage scan. Does not validate derivations.
use std::{fs::File, io::BufReader, path::Path};
use vlean_cert::{schema::catalog, Certificate, Format};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let directory = std::env::args().nth(1).ok_or("expected scan directory")?;
    let dir = Path::new(&directory);
    let manifest: Vec<serde_json::Value> =
        serde_json::from_reader(BufReader::new(File::open(dir.join("manifest.json"))?))?;
    let (mut files, mut bytes, mut expressions, mut rules, mut imports) =
        (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut errors = std::collections::BTreeMap::<String, u64>::new();
    let mut unreachable_lower_bound = 0usize;
    for entry in &manifest {
        if let Some(name) = entry["file"].as_str() {
            let path = dir.join(name);
            bytes += std::fs::metadata(&path)?.len();
            let cert = Certificate::read(
                BufReader::new(File::open(&path)?),
                if name.ends_with(".bin") {
                    Format::Bincode
                } else {
                    Format::Json
                },
                1 << 30,
            )?;
            if cert.exports.len() != 1 {
                return Err(format!("{} exports in {name}", cert.exports.len()).into());
            }
            for row in &cert.rules {
                catalog().validate_rule_shape(row)?;
            }
            // Rank alone can have several providers. Following every provider
            // overestimates reachability, so this is a conservative lower bound
            // on rows outside the explicit ranked admission-premise graph.
            let mut ranks = std::collections::HashSet::new();
            let mut pending: Vec<_> = cert
                .rules
                .iter()
                .filter(|r| r.rule.starts_with("adm-"))
                .filter_map(|r| r.rank)
                .collect();
            while let Some(rank) = pending.pop() {
                if !ranks.insert(rank) {
                    continue;
                }
                for row in cert.rules.iter().filter(|r| r.rank == Some(rank)) {
                    for (key, value) in &row.fields {
                        if key.starts_with("premise_") && key.ends_with("_rank") {
                            if let vlean_cert::Field::Integer(r) = value {
                                pending.push(*r);
                            }
                        }
                    }
                }
            }
            unreachable_lower_bound += cert
                .rules
                .iter()
                .filter(|r| r.rank.is_none_or(|rank| !ranks.contains(&rank)))
                .count();

            for import in &cert.imports {
                let slot = cert
                    .slots
                    .rows
                    .iter()
                    .find(|r| r.id(cert.slots.providers) == Some(import.slot))
                    .ok_or("missing import slot")?;
                catalog().validate_import_shape(&slot.node.kind, import)?;
            }
            if cert.rules.len() as u64 != entry["rules"].as_u64().ok_or("missing rule count")? {
                return Err("manifest rule count mismatch".into());
            }
            files += 1;
            expressions += cert.stores.expressions.rows.len() as u64;
            rules += cert.rules.len() as u64;
            imports += cert.imports.len() as u64;
        } else {
            *errors
                .entry(entry["error"].as_str().unwrap_or("unknown").to_string())
                .or_default() += 1;
        }
    }
    println!(
        "{}",
        serde_json::to_string_pretty(
            &serde_json::json!({"version":vlean_cert::VERSION,"declarations":manifest.len(),"certificates":files,"bytes":bytes,"expression_rows":expressions,"rule_rows":rules,"import_openings":imports,"explicit_premise_unreachable_lower_bound":unreachable_lower_bound,"derivations_checked":false,"errors":errors})
        )?
    );
    Ok(())
}
