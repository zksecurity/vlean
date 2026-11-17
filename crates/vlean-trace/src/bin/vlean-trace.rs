//! `vlean-trace [FILE | -] [--opaque-theorems]`: check a lean4export file with the ported kernel.

use std::{fs::File, io::BufReader, time::Instant};

use vlean_trace::{check_all, env::load, tc::Options};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let opaque = args.iter().any(|a| a == "--opaque-theorems");
    let input = args.iter().find(|a| !a.starts_with("--")).cloned();
    // Deep terms need a deep stack, as in nanoda's and Lean's checkers.
    let child = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || {
            let t = Instant::now();
            let (mut env, decls) = match input.as_deref() {
                None | Some("-") => load(std::io::stdin().lock()),
                Some(p) => load(BufReader::with_capacity(1 << 20, File::open(p).unwrap())),
            }
            .unwrap();
            eprintln!("loaded {} declarations, {} expressions in {:.1} s", decls.len(), env.store.len(), t.elapsed().as_secs_f64());
            let t = Instant::now();
            let rep = check_all(&mut env, decls, Options { unfold_theorems: !opaque });
            eprintln!("checked in {:.1} s", t.elapsed().as_secs_f64());
            println!("checked {} declarations and {} inductive blocks; {} failed; {} nested blocks added unchecked; theorem unfolds {}", rep.checked, rep.checked_blocks, rep.failed.len(), rep.unchecked_blocks, rep.stats.theorem_unfolds);
            let mut counts: Vec<_> = rep.stats.counts.iter().collect();
            counts.sort();
            println!("steps: {counts:?}");
            println!("need theorem unfolding: {} {:?}", rep.needs_theorem_unfold.len(), rep.needs_theorem_unfold.iter().take(50).collect::<Vec<_>>());
            for (n, e) in rep.failed.iter().take(30) {
                println!("FAILED {n}: {e}");
            }
            if !rep.failed.is_empty() { std::process::exit(1); }
        })
        .unwrap();
    child.join().unwrap();
}
