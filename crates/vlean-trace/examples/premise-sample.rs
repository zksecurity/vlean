//! Measure a time-limited prefix or a named selection in export order.
//! Optional `--first N` fixes the prefix length. Optional `--rows N` bounds one admission.
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    env,
    fs::File,
    io::BufReader,
    time::{Duration, Instant},
};
use vlean_trace::{
    certificate::{emit_unit, Boundary},
    emission::diagnostics,
    env::{self as kernel, Declaration},
};

/// Identify the actual reduction targets of a named selection.
fn targets(
    cert: &vlean_cert::Certificate,
    names: &HashMap<vlean_cert::Digest, String>,
) -> BTreeMap<String, usize> {
    use vlean_cert::Field;
    let mut counts = BTreeMap::new();
    for row in &cert.rules {
        let field = match row.rule.as_str() {
            "red-iota" | "red-iota-succ" | "red-iota-eta" | "red-iota-string" | "red-iota-k" => "r",
            "defeq-struct" | "defeq-unit" | "red-quot-lift" | "infer-proj" | "check-proj" => "c",
            _ => continue,
        };
        let Field::Integer(id) = row.fields[field] else {
            unreachable!()
        };
        let digest = cert.slots.rows[id as usize].node.name;
        let name = names
            .get(&digest)
            .cloned()
            .unwrap_or_else(|| format!("{digest:?}"));
        *counts.entry(format!("{} {}", row.rule, name)).or_default() += 1;
    }
    counts
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args().skip(1);
    let path = args
        .next()
        .ok_or("expected export path, seconds and optional names")?;
    let seconds: u64 = args
        .next()
        .ok_or("expected time budget in seconds")?
        .parse()?;
    let mut wanted = BTreeSet::new();
    let mut first = usize::MAX;
    let mut max_rows = usize::MAX;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--first" => first = args.next().ok_or("expected unit count")?.parse()?,
            "--rows" => max_rows = args.next().ok_or("expected row count")?.parse()?,
            _ => {
                wanted.insert(arg);
            }
        }
    }
    let prefix = wanted.is_empty();
    let start = Instant::now();
    let (mut env, decls, mut source) = kernel::load_with_import(BufReader::new(File::open(path)?))?;
    let mut boundary = Boundary::from_export(&env, &decls, &mut source)?;
    let mut names = HashMap::new();
    if !prefix {
        for i in 0..source.decls.len() {
            let n = source.decls[i].name;
            names.insert(
                vlean_hash::to_u32s(&source.name_digest(n)),
                env.name_string(n),
            );
        }
    }
    drop(source);
    let ((attempts, success), report) =
        diagnostics::collect(env::var_os("VLEAN_PREMISE_STATS").is_some(), || {
            let mut attempts = 0;
            let mut success = 0;
            for decl in decls {
                if start.elapsed() >= Duration::from_secs(seconds)
                    || attempts == first
                    || (!prefix && wanted.is_empty())
                {
                    break;
                }
                let members = match &decl {
                    Declaration::Simple(c) => vec![c],
                    Declaration::Inductive { types, ctors, recs } => {
                        types.iter().chain(ctors).chain(recs).collect()
                    }
                };
                let mut select = prefix;
                for c in &members {
                    select |= wanted.remove(&env.name_string(c.name));
                }
                if select {
                    let name = env.name_string(members[0].name);
                    attempts += 1;
                    match emit_unit(&mut env, &mut boundary, &decl, max_rows) {
                        Ok(cert) => {
                            success += 1;
                            if prefix {
                                eprintln!("{}\t{}", name, cert.rules.len());
                            } else {
                                eprintln!(
                                    "{}\t{}\t{}",
                                    name,
                                    cert.rules.len(),
                                    serde_json::to_string(&targets(&cert, &names)).unwrap()
                                );
                            }
                        }
                        Err((e, _)) => eprintln!("{}\t{}", name, e.0),
                    }
                }
                for c in members {
                    env.add(c.clone());
                }
            }
            (attempts, success)
        });
    println!(
        "{}",
        serde_json::json!({"attempts":attempts,"certificates":success,"unvisited":wanted,"measurements":report})
    );
    Ok(())
}
