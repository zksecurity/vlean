//! Selected certificate emission with explicit conditional imports, and base-calculus coverage scans.
use std::{
    fs::File,
    io::{BufReader, BufWriter, Write},
    path::Path,
};
use vlean_trace::{
    certificate::{emit_selected, emit_supported_filtered, Boundary},
    env,
};
fn run() -> Result<(), Box<dyn std::error::Error + Send + Sync>> {
    let mut args = std::env::args().skip(1);
    let mut input = None;
    let mut output = None;
    let mut exports = vec![];
    let mut prims = None;
    let mut binary = false;
    let mut all_supported = false;
    let mut max_rows = None;
    let mut shard = None;
    let mut selected = None;
    while let Some(a) = args.next() {
        match a.as_str() {
            "--export" => exports.push(args.next().ok_or("--export needs a name")?),
            "--prims" => {
                if prims.is_some() {
                    return Err("duplicate --prims".into());
                }
                let s = args
                    .next()
                    .ok_or("--prims needs eight comma-separated limbs")?;
                let limbs: Vec<u32> = s.split(',').map(str::parse).collect::<Result<_, _>>()?;
                let d: [u32; 8] = limbs.try_into().map_err(|_| "expected eight limbs")?;
                if d.iter().any(|x| *x >= 2_013_265_921) {
                    return Err("noncanonical primitive digest".into());
                }
                prims = Some(d);
            }
            "--scan-indices" => {
                let path = args
                    .next()
                    .ok_or("--scan-indices requires a JSON array file")?;
                selected = Some(serde_json::from_reader::<
                    _,
                    std::collections::HashSet<usize>,
                >(File::open(path)?)?);
            }
            "--scan-shard" => {
                let s = args.next().ok_or("--scan-shard needs INDEX/COUNT")?;
                let (a, b) = s.split_once('/').ok_or("--scan-shard needs INDEX/COUNT")?;
                let (a, b) = (a.parse::<usize>()?, b.parse::<usize>()?);
                if b == 0 || a >= b {
                    return Err("invalid scan shard".into());
                }
                shard = Some((a, b));
            }
            "--bincode" => binary = true,
            "--all-supported" => all_supported = true,
            "--max-rows" => {
                let n = args
                    .next()
                    .ok_or("--max-rows needs a positive integer")?
                    .parse::<usize>()?;
                if n == 0 {
                    return Err("--max-rows must be positive".into());
                }
                max_rows = Some(n);
            }
            "--help" => {
                println!("vlean-certify INPUT OUTPUT (--export NAME... | --all-supported) --prims limb,limb,limb,limb,limb,limb,limb,limb [--bincode] [--max-rows N] [--scan-shard INDEX/COUNT]");
                return Ok(());
            }
            x if x.starts_with('-') => return Err(format!("unknown option {x}").into()),
            _ => {
                if input.is_none() {
                    input = Some(a)
                } else if output.is_none() {
                    output = Some(a)
                } else {
                    return Err("extra positional argument".into());
                }
            }
        }
    }
    let input = input.ok_or("missing INPUT")?;
    let output = output.ok_or("missing OUTPUT")?;
    let prims = prims.ok_or("explicit --prims commitment required")?;
    let mut source = vlean_import::Import::new();
    source.read(BufReader::new(File::open(&input)?))?;
    let (env, decls) =
        env::load(BufReader::new(File::open(&input)?)).map_err(|e| format!("load: {e:?}"))?;
    let boundary = Boundary::from_export(&env, &decls, &mut source)?;
    drop(source);
    if all_supported {
        if !exports.is_empty() {
            return Err("--all-supported conflicts with --export".into());
        }
        std::fs::create_dir(&output)?;
        let dir = Path::new(&output);
        let mut emitted = 0usize;
        let report = emit_supported_filtered(
            env,
            decls,
            boundary,
            prims,
            max_rows,
            (shard, selected.as_ref()),
            |i, cert| {
                let name = format!("{i}.{}", if binary { "bin" } else { "json" });
                let file = std::fs::OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(dir.join(&name))
                    .map_err(|e| vlean_trace::tc::KernelError::operational(e.to_string()))?;
                let mut writer = BufWriter::new(file);
                cert.write(
                    &mut writer,
                    if binary {
                        vlean_cert::Format::Bincode
                    } else {
                        vlean_cert::Format::Json
                    },
                )
                .map_err(|e| vlean_trace::tc::KernelError::operational(e.to_string()))?;
                writer
                    .flush()
                    .map_err(|e| vlean_trace::tc::KernelError::operational(e.to_string()))?;
                emitted += 1;
                if emitted.is_multiple_of(100) {
                    eprintln!("emitted {emitted} certificates (declaration {i})");
                }
                Ok(name)
            },
        )?;
        let mut manifest = BufWriter::new(File::create(dir.join("manifest.json"))?);
        serde_json::to_writer_pretty(&mut manifest, &report)?;
        manifest.flush()?;
        println!("{emitted} independent conditional certificates; {} declarations outside emission coverage",report.len()-emitted);
        return Ok(());
    }
    if max_rows.is_some() || shard.is_some() {
        return Err("--max-rows and --scan-shard apply only to --all-supported".into());
    }
    let cert = emit_selected(env, decls, boundary, &exports, prims)?;
    // Prepare completely before replacing the destination; failed selection leaves it intact.
    let path = Path::new(&output);
    let temp = path.with_extension(format!("tmp-{}", std::process::id()));
    let file = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&temp)?;
    let result = (|| -> Result<(), Box<dyn std::error::Error + Send + Sync>> {
        let mut w = BufWriter::new(file);
        cert.write(
            &mut w,
            if binary {
                vlean_cert::Format::Bincode
            } else {
                vlean_cert::Format::Json
            },
        )?;
        w.flush()?;
        drop(w);
        std::fs::rename(&temp, path)?;
        Ok(())
    })();
    if result.is_err() {
        let _ = std::fs::remove_file(&temp);
    }
    result?;
    println!(
        "{} exports, {} imports, {} expressions, {} rule rows",
        cert.exports.len(),
        cert.imports.len(),
        cert.stores.expressions.rows.len(),
        cert.rules.len()
    );
    Ok(())
}
fn main() {
    let child = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(run)
        .unwrap();
    match child.join() {
        Ok(Ok(())) => {}
        Ok(Err(e)) => {
            eprintln!("{e}");
            std::process::exit(1)
        }
        Err(_) => std::process::exit(1),
    }
}
