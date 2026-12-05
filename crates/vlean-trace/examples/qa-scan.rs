//! Recorder/reference-only census used to reproduce the Init comparison.
//! Arguments: export, first index, count, recorder row budget, optional unit names.
//! Kernel AIR checks live in the opt-in init_premise_sample kernel test.
use std::{
    collections::BTreeMap,
    env,
    fs::File,
    io::{self, BufReader, Write},
    time::{Duration, Instant},
};
use vlean_trace::{
    certificate::{emit_unit, Boundary},
    env::{self as kernel, Declaration},
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().skip(1).collect();
    let start: usize = args[1].parse()?;
    let count: usize = args[2].parse()?;
    let budget: usize = args[3].parse()?;
    let names = &args[4..];
    let begin = Instant::now();
    let (mut env, decls, mut source) =
        kernel::load_with_import(BufReader::new(File::open(&args[0])?))?;
    let mut boundary = Boundary::from_export(&env, &decls, &mut source)?;
    drop(source);
    let total = decls.len();
    let mut stdout = io::stdout().lock();
    writeln!(
        stdout,
        "{}",
        serde_json::json!({"units": total, "start": start, "count": count, "budget":budget})
    )?;
    stdout.flush()?;
    let end = start.saturating_add(count).min(total);
    for (index, decl) in decls.into_iter().enumerate() {
        if index >= end {
            break;
        }
        let members = match &decl {
            Declaration::Simple(c) => vec![c],
            Declaration::Inductive { types, ctors, recs } => {
                types.iter().chain(ctors).chain(recs).collect()
            }
        };
        if index >= start
            && (names.is_empty()
                || members
                    .iter()
                    .any(|c| names.contains(&env.name_string(c.name))))
        {
            if index != start && begin.elapsed() > Duration::from_secs(1280) {
                break;
            }
            let name = env.name_string(members[0].name);
            eprintln!("{index}\t{name}");
            let t = Instant::now();
            let result = match emit_unit(&mut env, &mut boundary, &decl, budget) {
                Ok(cert) => {
                    let mut histogram = BTreeMap::<_, usize>::new();
                    for row in &cert.rules {
                        *histogram.entry(&row.rule).or_default() += 1;
                    }
                    let (status, error) = match vlean_refcheck::check(&cert) {
                        Ok(_) => ("accepted", None),
                        Err(error) => ("replay", Some(error.to_string())),
                    };
                    serde_json::json!({"status":status,"error":error,"rows":cert.rules.len(),"rules":histogram})
                }
                Err((e, limited)) => {
                    serde_json::json!({"status":if limited {"budget"} else {"emission"},"error":e.0})
                }
            };
            let mut result = result;
            result["index"] = index.into();
            result["unit"] = name.into();
            result["ms"] = (t.elapsed().as_millis() as u64).into();
            writeln!(stdout, "{result}")?;
            stdout.flush()?;
        }
        for c in members {
            env.add(c.clone());
        }
    }
    Ok(())
}
