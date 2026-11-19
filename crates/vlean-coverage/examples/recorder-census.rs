//! Count rule rows, duplicate instances and repeated ranked subtrees in coverage certificates.
use eyre::{ensure, Result};
use serde_json::json;
use std::collections::{BTreeMap, HashMap, HashSet};
use vlean_cert::{schema, Certificate, Field, Format, RuleInstance};

type Judgment<'a> = (&'a str, Vec<u64>);

/// Decode the catalogue notation for the five base judgments.
fn fields(notation: &str) -> Option<(&str, Vec<&str>)> {
    let (relation, rest) = notation.split_once('(')?;
    matches!(relation, "Check" | "Infer" | "Red" | "DefEq" | "LvlLeq")
        .then(|| (relation, rest.trim_end_matches(')').split(',').collect()))
}

fn instantiate<'a>(pattern: &(&'a str, Vec<&str>), row: &RuleInstance) -> Judgment<'a> {
    (
        pattern.0,
        pattern
            .1
            .iter()
            .map(|f| {
                if *f == "0" {
                    return 0;
                }
                let name = f.strip_suffix("+1").unwrap_or(f);
                match row.fields[name] {
                    Field::Integer(id) => id + u64::from(name != *f),
                    _ => unreachable!(),
                }
            })
            .collect(),
    )
}

fn main() -> Result<()> {
    let mut patterns = HashMap::new();
    for s in &schema::catalog().rules {
        if let Some(conclusion) = fields(&s.conclusion) {
            let premises = s
                .premises
                .iter()
                .enumerate()
                .filter_map(|(i, p)| {
                    fields(&p.fact).map(|pattern| (format!("premise_{i}_rank"), pattern))
                })
                .collect::<Vec<_>>();
            patterns.insert(s.rule.as_str(), (conclusion, premises));
        }
    }
    for file in std::env::args().skip(1) {
        let cert = Certificate::read(std::fs::File::open(&file)?, Format::Bincode, 4 << 30)?;
        let mut seen = HashSet::new();
        let mut judgments = HashMap::new();
        let mut sizes = HashMap::new();
        let mut neighbors: HashMap<u64, HashSet<u64>> = HashMap::new();
        let mut distinct_equalities = 0;
        let mut two_edge_paths = 0;
        let mut rules = BTreeMap::new();
        let mut duplicates = BTreeMap::new();
        let mut alternatives = BTreeMap::new();
        for row in &cert.rules {
            *rules.entry(&row.rule).or_insert(0u64) += 1;
            let exact = !seen.insert(serde_json::to_vec(row)?);
            if exact {
                *duplicates.entry(&row.rule).or_insert(0u64) += 1;
            }
            if let Some((conclusion, premises)) = patterns.get(row.rule.as_str()) {
                let mut size = 1u64;
                for (field, pattern) in premises {
                    if let Some(Field::Integer(rank)) = row.fields.get(field) {
                        let key = (instantiate(pattern, row), *rank);
                        ensure!(
                            sizes.contains_key(&key),
                            "missing earlier provider for {key:?}"
                        );
                        size = size.saturating_add(sizes[&key]);
                    }
                }
                let key = instantiate(conclusion, row);
                // Count first-seen unordered pairs that already have a two-edge proof path.
                // This ignores midpoint typing, symmetry costs and shared subtrees.
                if key.0 == "DefEq" {
                    let (a, b) = (key.1[0], key.1[1]);
                    if !neighbors.get(&a).is_some_and(|ns| ns.contains(&b)) {
                        distinct_equalities += 1;
                        if let (Some(left), Some(right)) = (neighbors.get(&a), neighbors.get(&b)) {
                            two_edge_paths += u64::from(!left.is_disjoint(right));
                        }
                        neighbors.entry(a).or_default().insert(b);
                        neighbors.entry(b).or_default().insert(a);
                    }
                }
                sizes.insert((key.clone(), row.rank.unwrap()), size);
                let (count, min_size) = judgments.entry(key).or_insert((0u64, size));
                if *count > 0 && !exact {
                    *alternatives.entry(conclusion.0).or_insert(0u64) += 1;
                }
                *min_size = size.min(*min_size);
                *count += 1;
            }
        }
        let mut top = judgments.into_iter().collect::<Vec<_>>();
        top.sort_unstable_by(|a, b| b.1 .0.cmp(&a.1 .0).then(a.0.cmp(&b.0)));
        let most_repeated = top
            .iter()
            .take(10)
            .map(|(key, (count, _))| (key, *count))
            .collect::<Vec<_>>();
        let most_repeated = serde_json::to_value(most_repeated)?;
        top.retain(|(_, (count, _))| *count > 1);
        top.sort_by_cached_key(|(key, (count, size))| {
            (
                std::cmp::Reverse((count - 1).saturating_mul(*size)),
                key.clone(),
            )
        });
        top.truncate(10);
        println!(
            "{}",
            json!({"file":file,"rules":rules,"exact":duplicates,"alternate_judgment":alternatives,"most_repeated":most_repeated,"largest_repeated_ranked_subtrees":top,"distinct_equality_pairs":distinct_equalities,"earlier_two_edge_paths":two_edge_paths})
        );
    }
    Ok(())
}
