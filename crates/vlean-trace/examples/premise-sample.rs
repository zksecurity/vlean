//! Measure a time-limited prefix or a named selection in export order.
use std::{
    collections::BTreeSet,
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

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args().skip(1);
    let path = args
        .next()
        .ok_or("expected export path, seconds and optional names")?;
    let seconds: u64 = args
        .next()
        .ok_or("expected time budget in seconds")?
        .parse()?;
    let mut wanted: BTreeSet<_> = args.collect();
    let prefix = wanted.is_empty();
    let start = Instant::now();
    let (mut env, decls, mut source) = kernel::load_with_import(BufReader::new(File::open(path)?))?;
    let mut boundary = Boundary::from_export(&env, &decls, &mut source)?;
    drop(source);
    let ((attempts, success), report) =
        diagnostics::collect(env::var_os("VLEAN_PREMISE_STATS").is_some(), || {
            let mut attempts = 0;
            let mut success = 0;
            for decl in decls {
                if start.elapsed() >= Duration::from_secs(seconds) || (!prefix && wanted.is_empty())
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
                    match emit_unit(&mut env, &mut boundary, &decl, 50_000) {
                        Ok(cert) => {
                            success += 1;
                            eprintln!("{}\t{}", name, cert.rules.len());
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
