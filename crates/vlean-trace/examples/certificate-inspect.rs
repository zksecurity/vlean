//! Transport/schema audit of a completed coverage scan. Does not validate derivations.
use std::{fs::File, io::BufReader, path::Path};
use vlean_cert::{schema::catalog, Certificate, Format};
fn number(row: &vlean_cert::RuleInstance, k: &str) -> u64 {
    match row.fields[k] {
        vlean_cert::Field::Integer(x) => x,
        _ => panic!(),
    }
}
fn fact(text: &str, row: &vlean_cert::RuleInstance) -> (String, Vec<u64>) {
    let relation = text.split('(').next().unwrap().to_string();
    let args = text[relation.len()..]
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '+')
        .filter(|s| !s.is_empty())
        .map(|s| {
            let mut p = s.split('+');
            let x = p.next().unwrap();
            x.parse::<u64>().unwrap_or_else(|_| number(row, x))
                + p.next().map(|x| x.parse::<u64>().unwrap()).unwrap_or(0)
        })
        .collect();
    (relation, args)
}
fn check_ranked_premises(cert: &Certificate) {
    let mut facts = std::collections::HashSet::new();
    for i in &cert.imports {
        let slot = &cert.slots.rows[i.slot as usize].node;
        if i.bind_type {
            facts.insert((("ConstType".into(), vec![i.slot, slot.u, slot.ty]), 0));
        }
        if i.bind_value {
            facts.insert((("ConstValue".into(), vec![i.slot, slot.value.unwrap()]), 0));
        }
    }
    for row in &cert.rules {
        let schema = vlean_cert::schema::catalog().rule(&row.rule).unwrap();
        vlean_cert::schema::catalog()
            .validate_rule_shape(row)
            .unwrap();
        if let Some(rank) = row.rank {
            for (i, p) in schema.premises.iter().enumerate() {
                let key = format!("premise_{i}_rank");
                if let Some(vlean_cert::Field::Integer(q)) = row.fields.get(&key) {
                    assert!(*q < rank);
                    assert!(
                        facts.contains(&(
                            fact(p.selected_fact(&row.fields).unwrap().unwrap(), row),
                            *q
                        )),
                        "{} missing {} at {}",
                        row.rule,
                        p.fact,
                        q
                    );
                }
            }
            facts.insert((fact(&schema.conclusion, row), rank));
            if row.rule.starts_with("adm-") {
                let id = number(row, "c");
                let s = &cert.slots.rows[id as usize].node;
                assert_eq!(s.role, vlean_cert::SlotRole::Admitted { rank });
                facts.insert((("ConstType".into(), vec![id, s.u, s.ty]), rank));
                if s.kind == vlean_cert::SlotKind::Definition {
                    facts.insert((("ConstValue".into(), vec![id, s.value.unwrap()]), rank));
                }
            }
        }
    }
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let directory = std::env::args().nth(1).ok_or("expected scan directory")?;
    let dir = Path::new(&directory);
    let manifest: Vec<serde_json::Value> =
        serde_json::from_reader(BufReader::new(File::open(dir.join("manifest.json"))?))?;
    let (mut files, mut bytes, mut expressions, mut rules, mut imports) =
        (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut errors = std::collections::BTreeMap::<String, u64>::new();
    let mut unreachable_lower_bound = 0usize;
    let mut unranked_rows = 0usize;
    let mut ranked_unreachable = 0usize;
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
            check_ranked_premises(&cert);
            let mut providers = std::collections::HashMap::<_, Vec<usize>>::new();
            for (i, row) in cert.rules.iter().enumerate() {
                if let Some(rank) = row.rank {
                    let schema = catalog().rule(&row.rule).unwrap();
                    providers
                        .entry((fact(&schema.conclusion, row), rank))
                        .or_default()
                        .push(i);
                }
            }
            let mut seen = std::collections::HashSet::new();
            let mut pending: Vec<_> = cert
                .rules
                .iter()
                .enumerate()
                .filter(|(_, r)| r.rule.starts_with("adm-"))
                .map(|(i, _)| i)
                .collect();
            while let Some(i) = pending.pop() {
                if !seen.insert(i) {
                    continue;
                }
                let row = &cert.rules[i];
                for (j, p) in catalog()
                    .rule(&row.rule)
                    .unwrap()
                    .premises
                    .iter()
                    .enumerate()
                {
                    if let Some(vlean_cert::Field::Integer(rank)) =
                        row.fields.get(&format!("premise_{j}_rank"))
                    {
                        if let Some(indices) = providers.get(&(
                            fact(p.selected_fact(&row.fields).unwrap().unwrap(), row),
                            *rank,
                        )) {
                            pending.extend(indices);
                        }
                    }
                }
            }
            unreachable_lower_bound += cert.rules.len() - seen.len();
            unranked_rows += cert.rules.iter().filter(|r| r.rank.is_none()).count();
            ranked_unreachable += cert
                .rules
                .iter()
                .enumerate()
                .filter(|(i, r)| r.rank.is_some() && !seen.contains(i))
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
            &serde_json::json!({"declarations":manifest.len(),"certificates":files,"bytes":bytes,"expression_rows":expressions,"rule_rows":rules,"import_openings":imports,"explicit_premise_unreachable_rows":unreachable_lower_bound,"unranked_rule_rows":unranked_rows,"ranked_unreachable_rows":ranked_unreachable,"ranked_premise_identities_checked":true,"derivations_checked":false,"errors":errors})
        )?
    );
    Ok(())
}
