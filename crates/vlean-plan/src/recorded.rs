//! Focused planning for a saved plain admission. Only the requested unit is replayed.
use crate::{assemble, cut, h, pieces, pipeline, select, Budget, Selected};
use eyre::{ensure, Result};
use std::{collections::HashMap, fs::File, io::BufReader, path::Path, time::Instant};
use vlean_cert::{Certificate, Format};

pub fn plan(cert: &Path, budget: Budget, publication: Option<(&Path, usize, &Path)>) -> Result<()> {
    budget.validate()?;
    let start = Instant::now();
    let source = if cert == Path::new("-") {
        Certificate::read(std::io::stdin().lock(), Format::Bincode, 1 << 32)?
    } else {
        let f = File::open(cert)?;
        let limit = f.metadata()?.len();
        Certificate::read(BufReader::new(f), Format::Bincode, limit)?
    };
    let mut histogram = std::collections::BTreeMap::new();
    for r in &source.rules {
        *histogram.entry(r.rule.clone()).or_insert(0usize) += 1;
    }
    let costs = cut::KernelCosts::new();
    let mut summary = Vec::new();
    let mut spool = Vec::new();
    let mut declarations = HashMap::new();
    if let Some((_, _, run)) = publication {
        std::fs::create_dir_all(run)?;
        std::fs::create_dir(run.join("pieces"))?;
    }
    let cut_start = Instant::now();
    let target_rows = std::env::var("VLEAN_CUT_TARGET_ROWS")
        .ok()
        .map(|x| x.parse::<usize>())
        .transpose()?
        .unwrap_or(150000);
    let target_mib = std::env::var("VLEAN_CUT_TARGET_MIB")
        .ok()
        .map(|s| s.parse())
        .transpose()?
        .unwrap_or(budget.memory_mib);
    let expected = cut::partition(&source, budget, target_rows, target_mib, &costs, |piece| {
        let i = summary.len();
        for import in piece.certificate.declaration_imports() {
            let payload = (import.info, import.axioms);
            ensure!(
                declarations
                    .insert(import.address, payload)
                    .is_none_or(|old| old == payload),
                "inconsistent declaration import"
            );
        }
        let c = piece.checked;
        summary.push(serde_json::json!({"cost":piece.cost, "imports":c.imports.len(), "exports":c.exports.len(),
            "judgment_imports":c.import_openings.iter().filter(|op| matches!(op, vlean_refcheck::CheckedOpening::Judgment{..})).count()}));
        eprintln!(
            "accepted piece {i}: {} rows, {} cells, {:.1}s",
            piece.cost.rows,
            piece.cost.padded_cells,
            cut_start.elapsed().as_secs_f64()
        );
        if let Some((_, _, run)) = publication {
            pipeline::publish(&run.join("pieces").join(format!("{i}.bin")), |w| {
                Ok(piece.certificate.write(w, Format::Bincode)?)
            })?;
            spool.push((None, c, piece.cost));
        }
        Ok(())
    })?;
    drop(source);
    let cut_seconds = cut_start.elapsed().as_secs_f64();
    if let Some((input, index, run)) = publication {
        let imports = expected
            .imports
            .iter()
            .map(select::core)
            .collect::<Vec<_>>();

        // Read independent importer metadata only after the full rule graph is freed.
        let (assumptions, entry) = select::recorded_entries(input, index, &expected)?;
        let chosen = Selected {
            units: vec![entry.name.clone()],
            indices: vec![index],
            entries: vec![entry],
            imports,
            rows: spool.iter().map(|p| p.2.rows).sum(),
            estimate_mib: 0,
        };
        let logical = assemble(budget, None, assumptions, vec![], vec![chosen], vec![])?;
        let plan = pieces::refine_checked(logical, [(index, spool)].into(), 1 << 19)?;
        pipeline::save_plan(run, &plan)?;
    }
    println!(
        "{}",
        serde_json::json!({"target_rows":target_rows,"target_mib":target_mib,"cut_seconds":cut_seconds, "elapsed_seconds":start.elapsed().as_secs_f64(),
        "rule_counts":histogram, "export_triple":[expected.exports[0].address,expected.exports[0].info,expected.exports[0].axioms], "export_core":h::to_u32s(&expected.exports[0].digest()),"pieces":summary})
    );
    Ok(())
}
