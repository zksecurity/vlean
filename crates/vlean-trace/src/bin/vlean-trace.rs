//! `vlean-trace [FILE | -] [--opaque-theorems] [--unsupported-report PATH]`: check a lean4export file with the ported kernel.

use std::{
    fs::File,
    io::{BufReader, BufWriter, Write},
    time::Instant,
};

use vlean_trace::{
    check_all, check_all_with_fragment_report, env::load, fragment::FragmentStatus, tc::Options,
};

fn main() {
    let mut args = std::env::args().skip(1);
    let (mut input, mut report_path) = (None, None);
    let mut opaque = false;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--opaque-theorems" => opaque = true,
            "--unsupported-report" => {
                if report_path.is_some() {
                    eprintln!("--unsupported-report specified twice");
                    std::process::exit(2);
                }
                report_path = Some(
                    args.next()
                        .filter(|path| !path.starts_with("--"))
                        .unwrap_or_else(|| {
                            eprintln!("--unsupported-report requires a path");
                            std::process::exit(2)
                        }),
                );
            }
            "--help" | "-h" => {
                println!("vlean-trace [FILE | -] [--opaque-theorems] [--unsupported-report PATH]");
                return;
            }
            "-" => {
                if input.replace(arg).is_some() {
                    eprintln!("multiple input files");
                    std::process::exit(2);
                }
            }
            a if a.starts_with('-') => {
                eprintln!("unknown option {a}");
                std::process::exit(2);
            }
            _ => {
                if input.replace(arg).is_some() {
                    eprintln!("multiple input files");
                    std::process::exit(2);
                }
            }
        }
    }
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
            let opts=Options {unfold_theorems: !opaque};
            let rep=if report_path.is_some() {check_all_with_fragment_report(&mut env,decls,opts)}else{check_all(&mut env,decls,opts)};
            eprintln!("checked in {:.1} s", t.elapsed().as_secs_f64());
            println!("checked {} declarations and {} inductive blocks; {} failed; {} nested blocks added unchecked; theorem unfolds {}", rep.checked, rep.checked_blocks, rep.failed.len(), rep.unchecked_blocks, rep.stats.theorem_unfolds);
            let mut counts: Vec<_> = rep.stats.counts.iter().collect();
            counts.sort();
            println!("steps: {counts:?}");
            println!("need theorem unfolding: {} {:?}", rep.needs_theorem_unfold.len(), rep.needs_theorem_unfold.iter().take(50).collect::<Vec<_>>());
            for (n, e) in rep.failed.iter().take(30) {
                println!("FAILED {n}: {e}");
            }
            if let (Some(path),Some(report))=(report_path,rep.fragment.as_ref()) {
                let mut writer=BufWriter::new(File::create(&path).unwrap());
                serde_json::to_writer_pretty(&mut writer,report).unwrap();writer.write_all(b"\n").unwrap();writer.flush().unwrap();
                println!("fragment report {path}: {} candidates, {} unsupported, {} rejected, {} unchecked",report.count(FragmentStatus::Candidate),report.count(FragmentStatus::Unsupported),report.count(FragmentStatus::Rejected),report.count(FragmentStatus::Unchecked));
            }
            if !rep.failed.is_empty() { std::process::exit(1); }
        })
        .unwrap();
    child.join().unwrap();
}
