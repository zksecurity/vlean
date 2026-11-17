//! `vlean-import [FILE | -] [--report OUT.json] [--axioms OUT.tsv]`
//!
//! Reads a lean4export NDJSON file (or standard input), prints the step 3 report, and optionally
//! writes `name <TAB> kind <TAB> address <TAB> axiom names` for every declaration.

use std::{
    fs::File,
    io::{BufReader, BufWriter, Write},
    time::Instant,
};

use vlean_import::{report::report, Import};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut input = None;
    let mut report_path = None;
    let mut axioms_path = None;
    let mut it = args.into_iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--report" => report_path = it.next(),
            "--axioms" => axioms_path = it.next(),
            _ => input = Some(a),
        }
    }
    let t = Instant::now();
    let mut im = Import::new();
    match input.as_deref() {
        None | Some("-") => im.read(std::io::stdin().lock())?,
        Some(p) => im.read(BufReader::with_capacity(1 << 20, File::open(p)?))?,
    }
    eprintln!("read and hashed in {:.1} s", t.elapsed().as_secs_f64());
    let r = report(&mut im);
    let text = serde_json::to_string_pretty(&r)?;
    println!("{text}");
    if let Some(p) = report_path {
        std::fs::write(p, &text)?;
    }
    if let Some(p) = axioms_path {
        let mut w = BufWriter::new(File::create(p)?);
        for d in &im.decls {
            let axioms: Vec<String> = im.axiom_sets[d.axioms as usize]
                .iter()
                .map(|&a| im.name_string(im.decls[a as usize].name))
                .collect();
            let addr: String = vlean_hash::to_u32s(&d.address)
                .iter()
                .map(|x| format!("{x:08x}"))
                .collect();
            writeln!(
                w,
                "{}\t{:?}\t{}\t{}",
                im.name_string(d.name),
                d.kind,
                addr,
                axioms.join(",")
            )?;
        }
    }
    Ok(())
}
