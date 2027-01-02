use super::{
    core, cut_jobs, graph, on_planner_stack, pipeline, units, unresolved_cycles, Budget,
    BudgetLimit, Coverage, Mode, Selection, Source, Unit, Work,
};
use crate::{
    assemble, cut, h, pieces, Arena, Assembly, Entry, Exclusion, Inventory, Manifest, Plan,
    Refusal, Selected, Words,
};
use eyre::{ensure, eyre, Result, WrapErr};
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    path::Path,
    time::{Duration, Instant},
};

/// What the planner did to find the batches. The planner fixture serializes these
/// counters so tests can check which paths ran without parsing progress messages.
#[derive(Default, Debug, Serialize)]
pub struct PlanStats {
    /// Assembled ranges, including those that were not accepted.
    attempts: usize,
    splits: usize,
    refills: usize,
    cuts: usize,
    /// Cuts that kept their pieces on disk.
    spooled_cuts: usize,
}

enum Outcome {
    Recorded {
        imports: Vec<Words>,
        exports: Vec<Words>,
        rows: u64,
        shape: cut::KernelShape,
        certificate: Option<pipeline::StagedCertificate>,
    },
    Cut {
        imports: Vec<Words>,
        work: Work,
        pieces: Vec<pieces::CheckedPiece>,
        spooled: bool,
    },
    Budget(String),
    Refused(String),
}

// Estimate reuse per unit. Most of the work in short declarations is
// shared, but keep the release estimate on the portion of a single unit
// exceeding an eighth of the budget. Adding work never lowers the price.
fn proposal_price(work: Work, rows: u64) -> Work {
    let price = |value: u64, shared: u64| {
        value
            .saturating_mul(25)
            .saturating_add(value.saturating_sub(shared).saturating_mul(30))
            .div_ceil(100)
    };
    Work::new(
        price(work.rows, rows / 8),
        price(work.expressions, rows / 16),
    )
}

pub(super) fn ranges(units: &[Unit], budget: Budget, selection: &Selection) -> Vec<Vec<usize>> {
    // Long ranges of small declarations share much more of the certificate
    // than a few large declarations do. Only discount proposals. Recording,
    // shape checks and bisection still decide what can actually be proved.
    let target = Budget {
        rows: budget.rows.saturating_mul(88) / 100,
        memory_mib: 1700 + budget.memory_mib.saturating_sub(1700).saturating_mul(88) / 100,
    };
    let mut groups = Vec::new();
    let mut group = Vec::new();
    let mut work = Work::default();
    for unit in units {
        let isolated = selection.record_rows.is_some() || selection.isolated.contains(&unit.index);
        let price = proposal_price(unit.work, budget.rows);
        if !group.is_empty() && (isolated || !work.plus(price).fits(target)) {
            groups.push(std::mem::take(&mut group));
            work = Work::default();
        }
        if isolated {
            groups.push(vec![unit.index]);
        } else {
            group.push(unit.index);
            work = work.plus(price);
        }
    }
    if !group.is_empty() {
        groups.push(group);
    }
    groups
}

/// The units that the export, the base and the selection leave to record, in
/// export order. A unit whose provider is left out is left out too if that
/// excludes it. Failed proofs do not matter here, so that a plan that recovers
/// from one uses the same graph.
fn candidates(
    units: &[Unit],
    base: &HashSet<Words>,
    selection: &Selection,
    mode: Mode,
) -> Vec<usize> {
    let mut available = base.clone();
    let mut candidates = Vec::new();
    for unit in units {
        if unit.cores.iter().all(|c| base.contains(c)) {
            continue;
        }
        let recorded = coverage_refusal(unit).is_none()
            && selected(unit, selection)
            && (mode == Mode::Assume || unit.deps.iter().all(|c| available.contains(c)));
        if recorded {
            candidates.push(unit.index);
        }
        if recorded || mode == Mode::Assume {
            available.extend(&unit.cores);
        }
    }
    // The planner asks for more if it cannot admit all of these.
    candidates.truncate(selection.first.unwrap_or(usize::MAX));
    candidates
}

fn selected(unit: &Unit, selection: &Selection) -> bool {
    selection.names.is_empty()
        || unit
            .entries
            .iter()
            .any(|e| selection.names.contains(&e.name))
}

fn coverage_refusal(unit: &Unit) -> Option<String> {
    unit.reason
        .clone()
        .filter(|reason| !cut_jobs::can_retry(reason))
}

/// Single units have no limit by default, since a cut can still make them fit.
fn row_limit(indices: &[usize], budget: Budget, selection: &Selection) -> Option<u64> {
    match (indices, selection.record_rows) {
        ([_], rows) => rows,
        // With an explicit limit the only multi-unit attempts are optional
        // refills. Bound them too, so packing does not undo the operator's
        // small-host limit. A failed refill leaves the original batches alone.
        (_, rows) => Some(rows.unwrap_or(u64::MAX).min(budget.recording_limit())),
    }
}

/// Cut a unit, and archive the pieces in `run` if there is one.
fn cut_unit(
    src: &mut Source,
    unit: &Unit,
    prepared: Result<cut_jobs::PreparedCut>,
    budget: Budget,
    run: Option<&Path>,
) -> Result<Outcome> {
    let prepared = match prepared {
        Ok(prepared) => prepared,
        Err(error) if error.is::<BudgetLimit>() => {
            return Ok(Outcome::Refused(format!("certificate: {error:#}")));
        }
        Err(error) => return Err(error),
    };
    let (imports, work) = prepared.boundary.clone();
    // A scratch strategy threshold, not a row limit or a fit decision.
    let spool_rows = 2_000_000;
    #[cfg(debug_assertions)]
    let spool_rows = std::env::var("VLEAN_PLAN_TEST_SPOOL_ROWS")
        .ok()
        .and_then(|value| value.parse::<u64>().ok())
        .unwrap_or(spool_rows);
    let scratch = run.filter(|_| work.rows >= spool_rows);
    let pieces = match prepared.split(src, unit, budget, scratch) {
        Ok(pieces) => pieces,
        Err(error) if error.is::<BudgetLimit>() => {
            return Ok(Outcome::Refused(format!("certificate: {error:#}")));
        }
        Err(error) => return Err(error),
    };
    let pieces = pieces
        .into_iter()
        .map(|piece| {
            let archive = run
                .map(|run| pipeline::archive_cut(run, &piece.certificate))
                .transpose()?;
            Ok(pieces::CheckedPiece {
                certificate: archive.is_none().then_some(piece.certificate),
                archive,
                checked: piece.checked,
                cost: piece.cost,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(Outcome::Cut {
        imports,
        work,
        pieces,
        spooled: scratch.is_some(),
    })
}

#[allow(clippy::too_many_arguments)]
fn record(
    src: &mut Source,
    indices: &[usize],
    budget: Budget,
    selection: &Selection,
    cache: Option<&pipeline::CertificateCache>,
    run_dir: Option<&Path>,
    units: &[Unit],
) -> Result<Outcome> {
    record_with_replay(
        src,
        indices,
        budget,
        selection,
        cache,
        run_dir,
        units,
        |cert| Ok(vlean_refcheck::check(cert)?),
    )
}

#[allow(clippy::too_many_arguments)]
fn record_with_replay(
    src: &mut Source,
    indices: &[usize],
    budget: Budget,
    selection: &Selection,
    cache: Option<&pipeline::CertificateCache>,
    run_dir: Option<&Path>,
    units: &[Unit],
    replay: impl FnOnce(&vlean_cert::Certificate) -> Result<vlean_refcheck::CheckedBatch>,
) -> Result<Outcome> {
    let limit = row_limit(indices, budget, selection);
    let cut = match indices {
        [i] if cut_jobs::may_split(&units[*i], src) => Some(&units[*i]),
        _ => None,
    };
    let cert = match src.assemble(indices, limit) {
        Ok(cert) => cert,
        Err(error) if error.is::<BudgetLimit>() => {
            if let ([i], Some(limit)) = (indices, limit) {
                let name = &units[*i].entries[0].name;
                return Ok(Outcome::Refused(graph::row_limit_refusal(name, limit)));
            }
            return Ok(Outcome::Budget(format!("{error:#}")));
        }
        Err(error) => return Err(error).wrap_err("assembling the recorded graph"),
    };
    let checked = match replay(&cert) {
        Ok(checked) => checked,
        Err(error) if indices.len() == 1 && src.graph.as_ref().is_some_and(|g| !g.supplied()) => {
            return Ok(Outcome::Refused(format!(
                "replay-reject: reference-check: {error:#}"
            )));
        }
        Err(error) => return Err(error).wrap_err("reference-check failed for the recorded batch"),
    };
    let imports: Vec<_> = checked.imports.iter().map(core).collect();
    let exports: Vec<_> = checked.exports.iter().map(core).collect();
    src.check_exports(indices, exports.iter().copied())?;
    let rows = cert.rules.len() as u64;
    if rows > budget.rows {
        if let Some(unit) = cut {
            let prepared = Ok(cut_jobs::PreparedCut::from_checked(cert, checked));
            return cut_unit(src, unit, prepared, budget, run_dir);
        }
        if let [i] = indices {
            // A unit that cannot be cut is refused whole: measure its K shape so the
            // refusal states everything it needs, or that no budget can prove it.
            drop(checked);
            let shape = src.costs().shape_owned(cert)?;
            return Ok(Outcome::Budget(whole_unit_refusal(
                &units[*i], rows, shape, budget,
            )));
        }
        return Ok(Outcome::Budget(format!(
            "certificate needs {rows} rows within a {}-row budget",
            budget.rows
        )));
    }
    drop(checked);

    // Write before measuring so the trace builder can take the certificate
    // by value and avoid a full witness clone.
    let certificate = if let Some(cache) = cache {
        let key = pipeline::certificate_key(imports.iter().copied(), exports.iter().copied())?;
        cache.stage(&key, &cert)
    } else {
        None
    };
    let shape = src.costs().shape_owned(cert)?;
    if let Err(error) = budget.check_shape(shape) {
        if let Some(unit) = cut {
            let saved = certificate.and_then(|staged| staged.read().ok());
            let prepared = if let Some(cert) = saved {
                cut_jobs::PreparedCut::from_certificate(src, unit, cert)
            } else {
                cut_jobs::PreparedCut::assemble(src, unit)
            };
            return cut_unit(src, unit, prepared, budget, run_dir);
        }
        if let [i] = indices {
            return Ok(Outcome::Budget(whole_unit_refusal(
                &units[*i], rows, shape, budget,
            )));
        }
        return Ok(Outcome::Budget(format!("{error:#}")));
    }
    Ok(Outcome::Recorded {
        imports,
        exports,
        rows,
        shape,
        certificate,
    })
}

struct Recorder<'a> {
    src: Source,
    cache: Option<&'a pipeline::CertificateCache>,
    run_dir: Option<&'a Path>,
    /// Where the planner keeps its graph.
    graph_dir: Option<&'a Path>,
    units: &'a [Unit],
    budget: Budget,
    selection: &'a Selection,
    /// Its threads have room for the deep terms that replay walks.
    pool: rayon::ThreadPool,
}

impl Recorder<'_> {
    /// Assemble and measure exactly these units.
    fn record(&mut self, indices: &[usize], stats: &mut PlanStats) -> Result<Outcome> {
        stats.attempts += 1;
        let outcome = self.pool.install(|| {
            record(
                &mut self.src,
                indices,
                self.budget,
                self.selection,
                self.cache,
                self.run_dir,
                self.units,
            )
        });
        // Freed certificates and traces must release their pages between batches.
        cut::trim_heap();
        outcome
    }

    /// Make sure that the graph has all of `indices`, as far as they have a
    /// derivation. Returns whether that took another graph.
    fn request(&mut self, indices: &[usize]) -> Result<bool> {
        let known = match &self.src.graph {
            Some(graph) if indices.iter().all(|&i| graph.requested(i)) => return Ok(false),
            Some(graph) => graph.units(),
            None => &[],
        };
        let units: BTreeSet<_> = known.iter().chain(indices).copied().collect();
        self.src.graph = Some(graph::Graph::record(
            &self.src,
            self.graph_dir,
            units.into_iter().collect(),
            self.selection.record_rows,
        )?);
        Ok(true)
    }

    fn refusal(&self, index: usize) -> Result<Option<String>> {
        let graph = self.src.graph.as_ref();
        Ok(graph.map(|g| g.refusal(index)).transpose()?.flatten())
    }
}

enum UnitStatus {
    Covered,
    Skipped,
    Refused(String),
}

struct StrictOutput<'a> {
    assembly: Assembly,
    refinement: pieces::Refinement,
    writer: Option<(&'a Path, pipeline::BatchWriter)>,
}

impl StrictOutput<'_> {
    fn push(&mut self, selected: Selected, cut: Option<Vec<pieces::CheckedPiece>>) -> Result<()> {
        let logical = self.assembly.plan.manifest.batches.len();
        let physical = self.assembly.plan.batches.len();
        let batch = self.assembly.next(selected)?;
        self.refinement
            .push(&mut self.assembly.plan, logical, batch, cut)?;
        if let Some((run, writer)) = &mut self.writer {
            let plan = &mut self.assembly.plan;
            for i in physical..plan.batches.len() {
                writer.push(
                    run,
                    plan.budget,
                    i,
                    &plan.batches[i],
                    &plan.manifest.batches[logical],
                    plan.pieces.get(&i),
                )?;
                if let Some(piece) = plan.pieces.get_mut(&i) {
                    piece.certificate.take();
                }
            }
        }
        Ok(())
    }

    fn finish(mut self, excluded: Vec<Refusal>) -> (Plan, Option<pipeline::BatchWriter>) {
        let plan = &mut self.assembly.plan;
        plan.excluded = excluded;
        self.refinement.finish(plan);
        (self.assembly.plan, self.writer.map(|(_, writer)| writer))
    }
}

struct Recorded {
    indices: Vec<usize>,
    imports: Vec<Words>,
    rows: u64,
    shape: cut::KernelShape,
    certificate: Option<pipeline::StagedCertificate>,
}

impl Recorded {
    fn large_stack(rows: u64, padded: u64) -> bool {
        rows >= 550_000 && Budget::padded_mib(padded) >= 18_000
    }

    fn can_refill(&self, next: &Self, budget: Budget) -> bool {
        let rows = self.rows.saturating_add(next.rows);
        let padded = self
            .shape
            .padded_cells
            .saturating_add(next.shape.padded_cells);
        // Interaction slots add up across the merged units; their GKR leaves follow the sum.
        let slots = Budget::interaction_slots(self.shape)
            .saturating_add(Budget::interaction_slots(next.shape));
        let merged = cut::KernelShape {
            padded_cells: padded,
            gkr_leaves: slots.saturating_add(1).next_power_of_two(),
            interaction_slots: slots,
            // Only the recording tells how the tables merge.
            max_air_height: self.shape.max_air_height.max(next.shape.max_air_height),
        };
        rows <= budget.rows
            && budget.check_shape(merged).is_ok()
            && self.keeps_stack_class(next, rows, padded)
    }

    fn keeps_stack_class(&self, next: &Self, rows: u64, padded: u64) -> bool {
        // Avoid turning two compact batches into a single large-stack one.
        // These bands depend on the recorded input, never on the machine.
        !Self::large_stack(rows, padded)
            || Self::large_stack(self.rows, self.shape.padded_cells)
            || Self::large_stack(next.rows, next.shape.padded_cells)
    }
}

struct Consumer<'a> {
    units: &'a [Unit],
    provider_units: HashMap<Words, usize>,
    /// Units put back because a provider is still to come. Only groups that
    /// leave export order can need this.
    postponed: BTreeSet<usize>,
    may_postpone: bool,
    base: HashSet<Words>,
    available: HashSet<Words>,
    selection: &'a Selection,
    mode: Mode,
    statuses: Vec<Option<UnitStatus>>,
    accepted: usize,
    /// Whether a recorded batch has been published. The first one is never held.
    published: bool,
    chosen: Vec<Selected>,
    cuts: BTreeMap<usize, Vec<pieces::CheckedPiece>>,
    strict: Option<StrictOutput<'a>>,
    held: Option<Recorded>,
    unfit: HashSet<Vec<usize>>,
}

impl<'a> Consumer<'a> {
    fn missing(&self, core: &Words) -> String {
        let provider = self.provider_units.get(core).and_then(|&unit| {
            let unit = &self.units[unit];
            let member = unit.cores.iter().position(|c| c == core)?;
            Some(&unit.entries[member].name)
        });
        if let Some(name) = provider {
            format!("dependency: {name}")
        } else {
            format!("dependency: {core:?}")
        }
    }

    /// Whether a later group can still provide `core`.
    fn outstanding(&self, core: &Words) -> bool {
        self.may_postpone
            && self
                .provider_units
                .get(core)
                .is_some_and(|&unit| self.statuses[unit].is_none())
    }

    fn missing_import(&self, imports: &[Words]) -> Result<Option<String>> {
        imports
            .iter()
            .find(|core| !self.available.contains(*core))
            .map(|core| {
                ensure!(
                    self.mode == Mode::Assume || self.provider_units.contains_key(core),
                    "recorded import differs from importer"
                );
                Ok(self.missing(core))
            })
            .transpose()
    }

    fn reject(&mut self, index: usize, reason: String) {
        if self.mode == Mode::Assume {
            self.available.extend(&self.units[index].cores);
        }
        self.statuses[index] = Some(UnitStatus::Refused(reason));
    }

    /// Settle the units of a group that cannot be admitted, and return the rest.
    fn eligible(&mut self, recorder: &Recorder<'_>, group: &[usize]) -> Result<Vec<usize>> {
        let mut local = HashSet::new();
        let mut eligible = Vec::new();
        for &index in group {
            if self.statuses[index].is_some() {
                continue;
            }
            let unit = &self.units[index];
            if unit.cores.iter().all(|c| self.base.contains(c)) {
                self.statuses[index] = Some(UnitStatus::Skipped);
                continue;
            }
            let outside = self.selection.first.is_some_and(|n| self.accepted >= n)
                || !selected(unit, self.selection);
            let missing = unit.deps.iter().find(|c| {
                self.mode == Mode::Strict && !local.contains(*c) && !self.available.contains(*c)
            });
            let mut reason = coverage_refusal(unit)
                .or_else(|| {
                    self.selection
                        .failed
                        .get(&index)
                        .map(|reason| format!("reproducible singleton K proof failure: {reason}"))
                })
                .or_else(|| outside.then(|| "outside selection".into()));
            if let (None, Some(core)) = (&reason, missing) {
                if self.outstanding(core) {
                    self.postponed.insert(index);
                    continue;
                }
                reason = Some(self.missing(core));
            }
            // The graph only matters once nothing else excludes the unit.
            if reason.is_none() {
                reason = recorder.refusal(index)?;
            }
            if let Some(reason) = reason {
                self.reject(index, reason);
            } else {
                local.extend(unit.cores.iter().copied());
                eligible.push(index);
            }
        }
        Ok(eligible)
    }

    fn outputs(&self, indices: &[usize]) -> Vec<Words> {
        indices
            .iter()
            .flat_map(|&i| self.units[i].cores.iter().copied())
            .filter(|core| !self.base.contains(core))
            .collect()
    }

    fn accept(
        &mut self,
        indices: Vec<usize>,
        imports: Vec<Words>,
        rows: u64,
        estimate_mib: u64,
        pieces: Option<Vec<pieces::CheckedPiece>>,
    ) -> Result<()> {
        self.commit(&indices);
        self.append(indices, imports, rows, estimate_mib, pieces, None)
    }

    fn commit(&mut self, indices: &[usize]) {
        for &index in indices {
            self.statuses[index] = Some(UnitStatus::Covered);
            self.available.extend(&self.units[index].cores);
        }
        self.accepted += indices.len();
    }

    fn append(
        &mut self,
        indices: Vec<usize>,
        imports: Vec<Words>,
        rows: u64,
        estimate_mib: u64,
        pieces: Option<Vec<pieces::CheckedPiece>>,
        kernel_shape: Option<cut::KernelShape>,
    ) -> Result<()> {
        let selected = Selected {
            units: indices
                .iter()
                .map(|&i| self.units[i].entries[0].name.clone())
                .collect(),
            entries: indices
                .iter()
                .flat_map(|&i| self.units[i].entries.iter().zip(&self.units[i].cores))
                .filter(|(_, c)| !self.base.contains(*c))
                .map(|(e, _)| e.clone())
                .collect(),
            indices,
            imports,
            rows,
            estimate_mib,
            kernel_shape,
        };
        if let Some(strict) = &mut self.strict {
            strict.push(selected, pieces)?;
        } else {
            if let Some(pieces) = pieces {
                self.cuts.insert(selected.indices[0], pieces);
            }
            self.chosen.push(selected);
        }
        Ok(())
    }

    fn publish_recorded(&mut self, recorder: &Recorder<'_>, batch: Recorded) -> Result<()> {
        if let Some((cache, certificate)) = recorder.cache.zip(batch.certificate) {
            cache.accept(certificate);
        }
        self.append(
            batch.indices,
            batch.imports,
            batch.rows,
            Budget::padded_mib(batch.shape.padded_cells),
            None,
            Some(batch.shape),
        )?;
        self.published = true;
        Ok(())
    }

    fn flush(&mut self, recorder: &Recorder<'_>) -> Result<()> {
        if let Some(batch) = self.held.take() {
            self.publish_recorded(recorder, batch)?;
        }
        Ok(())
    }

    fn offer(
        &mut self,
        recorder: &mut Recorder<'_>,
        mut next: Recorded,
        stats: &mut PlanStats,
    ) -> Result<()> {
        let budget = recorder.budget;
        let may_hold = self.mode == Mode::Strict
            && budget.rows >= 4096
            && self.published
            && self.selection.first.is_none()
            && self.selection.names.is_empty()
            && !next
                .indices
                .iter()
                .any(|i| self.selection.isolated.contains(i));
        let mut committed = false;
        if let Some(held) = self.held.take() {
            let mut combined: Vec<_> = held.indices.iter().chain(&next.indices).copied().collect();
            // Groups chosen by overlap can interleave. Admit in export order.
            combined.sort_unstable();
            if may_hold
                && held.can_refill(&next, budget)
                && recorder
                    .src
                    .graph
                    .as_ref()
                    .is_some_and(|g| g.registry.same_partition(&combined))
                && !self.unfit.contains(&combined)
            {
                let outcome = recorder
                    .record(&combined, stats)
                    .wrap_err_with(|| format!("recording refill starting at {}", combined[0]))?;
                match outcome {
                    Outcome::Recorded {
                        imports,
                        exports,
                        rows,
                        shape,
                        certificate,
                    } => {
                        let padded = shape.padded_cells;
                        ensure!(
                            exports == self.outputs(&combined),
                            "refill returned wrong exports"
                        );
                        ensure!(rows <= budget.rows, "refill exceeded row budget");
                        let held_exports: HashSet<_> =
                            self.outputs(&held.indices).into_iter().collect();
                        ensure!(
                            !imports.iter().any(|core| held_exports.contains(core)),
                            "refill imports one of its own exports"
                        );
                        if budget.check_shape(shape).is_ok()
                            && held.keeps_stack_class(&next, rows, padded)
                            && self.missing_import(&imports)?.is_none()
                        {
                            self.commit(&next.indices);
                            committed = true;
                            next = Recorded {
                                indices: combined.clone(),
                                imports,
                                rows,
                                shape,
                                certificate,
                            };
                            stats.refills += 1;
                        }
                    }
                    Outcome::Budget(_) | Outcome::Refused(_) => {}
                    Outcome::Cut { .. } => {
                        eyre::bail!("invalid response for a refill of multiple batches")
                    }
                }
                if !committed {
                    self.unfit.insert(combined);
                }
            }
            if !committed {
                self.publish_recorded(recorder, held)?;
            }
        }
        if !committed {
            self.commit(&next.indices);
        }
        if may_hold && next.rows <= budget.rows.saturating_mul(65) / 100 {
            self.held = Some(next);
        } else {
            self.publish_recorded(recorder, next)?;
        }
        Ok(())
    }

    /// Record a proposed group and settle each of its units in order. A group
    /// that cannot be proved as a whole is halved.
    fn resolve(
        &mut self,
        recorder: &mut Recorder<'_>,
        group: Vec<usize>,
        stats: &mut PlanStats,
    ) -> Result<()> {
        let mut pending = vec![group];
        while let Some(group) = pending.pop() {
            let mut group = self.eligible(recorder, &group)?;
            if group.is_empty() {
                continue;
            }
            if let Some(remaining) = self.selection.first.map(|n| n - self.accepted) {
                if group.len() > remaining {
                    let tail = group.split_off(remaining);
                    pending.extend([tail, group]);
                    continue;
                }
            }
            if recorder.request(&group)? {
                pending.push(group);
                continue;
            }
            let outcome = recorder
                .record(&group, stats)
                .wrap_err_with(|| format!("recording batch starting at {}", group[0]))?;
            let mut postpone = false;
            let refusal = match outcome {
                Outcome::Recorded {
                    imports,
                    exports,
                    rows,
                    shape,
                    certificate,
                } => {
                    let expected = self.outputs(&group);
                    ensure!(exports == expected, "batch recorder returned wrong exports");
                    ensure!(
                        rows <= recorder.budget.rows,
                        "batch recorder exceeded row budget"
                    );
                    recorder
                        .budget
                        .check_shape(shape)
                        .wrap_err("batch recorder exceeded the K budget")?;
                    if let Some(reason) = self.missing_import(&imports)? {
                        self.flush(recorder)?;
                        postpone = imports.iter().any(|core| self.outstanding(core));
                        reason
                    } else {
                        self.offer(
                            recorder,
                            Recorded {
                                indices: group,
                                imports,
                                rows,
                                shape,
                                certificate,
                            },
                            stats,
                        )?;
                        continue;
                    }
                }
                Outcome::Cut {
                    imports,
                    work,
                    pieces,
                    spooled,
                } => {
                    self.flush(recorder)?;
                    ensure!(group.len() == 1 && !pieces.is_empty(), "invalid cut reply");
                    for piece in &pieces {
                        piece
                            .cost
                            .check(recorder.budget)
                            .wrap_err("cut piece exceeds the K budget")?;
                    }
                    let last = &pieces.last().unwrap().checked;
                    let declarations = last
                        .exports
                        .iter()
                        .zip(&last.export_openings)
                        .filter(|(_, occurrence)| {
                            matches!(
                                occurrence,
                                vlean_refcheck::CheckedOpening::Declaration { .. }
                            )
                        })
                        .map(|(export, _)| core(export));
                    ensure!(
                        declarations.eq(self.outputs(&group)),
                        "cut reply changed the unit exports"
                    );
                    if let Some(reason) = self.missing_import(&imports)? {
                        postpone = imports.iter().any(|core| self.outstanding(core));
                        reason
                    } else {
                        self.accept(group, imports, work.rows, work.mib(), Some(pieces))?;
                        stats.cuts += 1;
                        stats.spooled_cuts += usize::from(spooled);
                        continue;
                    }
                }
                Outcome::Budget(reason) | Outcome::Refused(reason) => {
                    self.flush(recorder)?;
                    if group.len() > 1 {
                        self.unfit.insert(group.clone());
                    }
                    reason
                }
            };
            if group.len() > 1 {
                stats.splits += 1;
                let tail = group.split_off(group.len() / 2);
                pending.extend([tail, group]);
                continue;
            }
            let index = group[0];
            if postpone {
                self.postponed.insert(index);
                continue;
            }
            self.reject(index, refusal);
        }
        Ok(())
    }
}

/// The refusal of `unit`, which cannot be cut (a nested block is one admission), when its
/// `rows` and K `shape` exceed `budget`: what it needs and the plan options that would admit it,
/// or that no budget can, when its K is over the proof system's limits.
fn whole_unit_refusal(unit: &Unit, rows: u64, shape: cut::KernelShape, budget: Budget) -> String {
    let name = &unit.entries[0].name;
    let slots = Budget::interaction_slots(shape);
    if slots >= Budget::INTERACTION_BOUND {
        return format!(
            "{name} cannot be cut, and its K trace has {slots} LogUp interaction slots, at or \
             above the proof system's bound of {}: no --rows or --memory-mib can prove it",
            Budget::INTERACTION_BOUND
        );
    }
    if shape.max_air_height > Budget::MAX_AIR_HEIGHT {
        return format!(
            "{name} cannot be cut, and its K trace has an AIR of height {}, above the verifier's \
             limit of {}: no --rows or --memory-mib can prove it",
            shape.max_air_height,
            Budget::MAX_AIR_HEIGHT
        );
    }
    let mib = Budget::shape_mib(shape);
    format!(
        "{name} cannot be cut: it needs {rows} rule rows and an estimated {mib} MiB of K memory \
         ({} padded cells, {} GKR leaves) within a budget of {} rows / {} MiB; plan with --rows \
         {} --memory-mib {} or more (the options apply to every batch; there is no per-unit \
         override)",
        shape.padded_cells,
        shape.gkr_leaves,
        budget.rows,
        budget.memory_mib,
        rows.max(budget.rows),
        mib.max(budget.memory_mib)
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn plan(
    input: &Path,
    coverage: &Coverage,
    budget: Budget,
    mode: Mode,
    base: Option<&Manifest>,
    selection: &Selection,
    storage: Option<(&Path, &pipeline::CertificateCache)>,
) -> Result<(Plan, PlanStats, Option<pipeline::BatchWriter>)> {
    budget.validate()?;
    let cache = storage.map(|(_, cache)| cache);
    let start = Instant::now();
    let mut stats = PlanStats::default();
    let mut src = on_planner_stack(|| Source::new(input))?;
    let units = units(&src, coverage)?;
    let mut base_tree = Arena::default();
    if let Some(base) = base {
        base_tree.read(base)?;
    }
    let base_cores: HashSet<_> = base_tree.entries.keys().map(h::to_u32s).collect();
    drop(base_tree);
    src.set_initial(base_cores.iter().copied());
    let mut inventory = Inventory::default();
    let cycles = unresolved_cycles(&src.meta);
    for (names, reason) in &src.meta.skipped.units {
        let members: Vec<_> = names.iter().map(|n| src.meta.name_string(*n)).collect();
        inventory.excluded.push(Exclusion {
            unit: members[0].clone(),
            members,
            reason: cycles.get(&names[0]).map_or_else(
                || reason.clone(),
                |member| {
                    format!(
                        "cyclic declaration address at {:?}",
                        src.meta.name_string(*member)
                    )
                },
            ),
        });
    }
    let names: HashSet<_> = units
        .iter()
        .flat_map(|u| u.entries.iter().map(|e| &e.name))
        .collect();
    ensure!(
        selection.names.iter().all(|n| names.contains(n)),
        "unknown selected name"
    );
    ensure!(
        selection.first.is_none() || selection.names.is_empty(),
        "select names or first units"
    );
    let mut groups = ranges(&units, budget, selection);
    let mut packed = false;
    let mut partition_size = usize::MAX;
    let graph_dir = storage.map(|(run, _)| run);
    let wanted = candidates(&units, &base_cores, selection, mode);
    let graph = if let Some(path) = &selection.registry {
        Some(graph::Graph::open(path, selection.registry_checksum, &src)?)
    } else if wanted.is_empty() {
        None
    } else {
        let rows = selection.record_rows;
        Some(graph::Graph::record(&src, graph_dir, wanted, rows)?)
    };
    if let Some(mut graph) = graph {
        let registry = &mut graph.registry;
        partition_size = registry.partition_size();
        if partition_size < units.len() {
            groups = groups
                .iter()
                .flat_map(|group| {
                    group
                        .chunk_by(|a, b| a / partition_size == b / partition_size)
                        .map(<[_]>::to_vec)
                })
                .collect();
        }
        if selection.first.is_none()
            && selection.names.is_empty()
            && selection.record_rows.is_none()
        {
            if let Some(regrouped) =
                super::packing::groups(registry, selection, &units, &base_cores, budget, &groups)?
            {
                groups = regrouped;
                packed = true;
            }
        }
        // Keep the checked file open for assembly, even for selections
        // in export order.
        src.graph = Some(graph);
    }
    if let Some(run) = graph_dir {
        if !run.join("binding.json").try_exists()? {
            let pin = selection
                .registry
                .as_deref()
                .zip(src.graph.as_ref().map(|g| g.registry.checksum()));
            crate::workflow::pin_graph(run, pin)?;
        }
    }
    #[cfg(test)]
    if let Some(proposal) = &selection.proposal {
        groups = proposal.clone();
        packed = true;
    }
    let prune_rows = selection.prune_rows.unwrap_or(1 << 19);
    let strict = if mode == Mode::Strict {
        let assembly = Assembly::new(budget, base, Vec::new())?;
        let refinement = pieces::Refinement::new(&assembly.plan.manifest, prune_rows)?;
        let writer = storage
            .map(|(run, _)| {
                Ok::<_, eyre::Report>((
                    run,
                    pipeline::BatchWriter::new(run, &assembly.plan.manifest)?,
                ))
            })
            .transpose()?;
        Some(StrictOutput {
            assembly,
            refinement,
            writer,
        })
    } else {
        None
    };
    let provider_units: HashMap<_, _> = units
        .iter()
        .flat_map(|u| u.cores.iter().map(move |core| (*core, u.index)))
        .collect();
    let mut consumer = Consumer {
        units: &units,
        provider_units,
        postponed: BTreeSet::new(),
        may_postpone: packed,
        available: base_cores.clone(),
        base: base_cores,
        selection,
        mode,
        statuses: std::iter::repeat_with(|| None).take(units.len()).collect(),
        accepted: 0,
        published: false,
        chosen: Vec::new(),
        cuts: BTreeMap::new(),
        strict,
        held: None,
        unfit: HashSet::new(),
    };
    let mut recorder = Recorder {
        src,
        cache,
        run_dir: storage.filter(|_| mode == Mode::Strict).map(|(run, _)| run),
        graph_dir,
        units: &units,
        budget,
        selection,
        pool: rayon::ThreadPoolBuilder::new()
            .stack_size(super::PLANNER_STACK)
            .build()?,
    };
    let mut reported = Instant::now();
    let mut resolved = 0;
    for group in groups {
        resolved += group.len();
        consumer.resolve(&mut recorder, group, &mut stats)?;
        if reported.elapsed() >= Duration::from_secs(10) {
            reported = Instant::now();
            eprintln!(
                "Planned {resolved} of {} units in {:.0} s",
                units.len(),
                start.elapsed().as_secs_f64()
            );
        }
    }
    if !consumer.postponed.is_empty() {
        // Every other unit is resolved. Export order needs no further delay.
        let units: Vec<_> = std::mem::take(&mut consumer.postponed)
            .into_iter()
            .collect();
        eprintln!("Planning {} postponed units in export order", units.len());
        consumer.may_postpone = false;
        for part in units.chunk_by(|a, b| a / partition_size == b / partition_size) {
            consumer.resolve(&mut recorder, part.to_vec(), &mut stats)?;
        }
    }
    consumer.flush(&recorder)?;
    drop(recorder);
    let used: HashSet<_> = consumer
        .chosen
        .iter()
        .flat_map(|b| b.imports.iter().copied())
        .collect();
    let mut assumptions: Vec<(Entry, String)> = Vec::new();
    let mut excluded = Vec::new();
    for (unit, status) in units.iter().zip(consumer.statuses) {
        match status.ok_or_else(|| eyre!("unresolved unit {}", unit.index))? {
            UnitStatus::Covered => inventory.covered.push(unit.entries[0].name.clone()),
            UnitStatus::Skipped => inventory.skipped.push(unit.entries[0].name.clone()),
            UnitStatus::Refused(reason) => {
                inventory.excluded.push(Exclusion {
                    unit: unit.entries[0].name.clone(),
                    members: unit.entries.iter().map(|e| e.name.clone()).collect(),
                    reason: reason.clone(),
                });
                for (entry, core) in unit.entries.iter().zip(&unit.cores) {
                    if consumer.base.contains(core) {
                        continue;
                    }
                    if mode == Mode::Assume && used.contains(core) {
                        assumptions.push((entry.clone(), reason.clone()));
                    } else {
                        excluded.push(Refusal {
                            name: entry.name.clone(),
                            address: Some(entry.address),
                            reason: reason.clone(),
                        });
                    }
                }
            }
        }
    }
    let (mut plan, writer) = if let Some(strict) = consumer.strict {
        strict.finish(excluded)
    } else {
        let logical = assemble(budget, base, assumptions, excluded, consumer.chosen, vec![])?;
        (
            pieces::refine_checked(logical, consumer.cuts, prune_rows)?,
            None,
        )
    };
    plan.inventory = inventory;
    eprintln!(
        "Planned {} batches from {} units with {} splits, {} refills and {} cuts",
        plan.batches.len(),
        units.len(),
        stats.splits,
        stats.refills,
        stats.cuts
    );
    Ok((plan, stats, writer))
}

#[cfg(test)]
mod record_tests {
    use super::*;

    #[test]
    fn large_units_get_less_of_a_reuse_discount() {
        let price = |n| proposal_price(Work::new(n, n / 2), 80_000);
        assert_eq!(
            (price(10_000).rows, price(10_000).expressions),
            (2500, 1250)
        );
        assert_eq!(price(20_000).rows, 2500 + 5500);
        assert!(price(80_000).rows > price(10_000).rows * 8);
        assert!(price(u64::MAX).rows > 80_000);
    }

    #[test]
    fn only_units_that_the_plan_can_admit_are_recorded() -> Result<()> {
        let export =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/NestedAdmission.ndjson");
        let mut source = Source::recorded(&export)?;
        let units = units(&source, &Coverage::default())?;
        let at = |name: &str| {
            let unit = units.iter().position(|u| u.entries[0].name == name);
            unit.expect("fixture unit")
        };
        let (rose, user) = (at("Rose"), at("Rose.isLeaf"));
        assert!(units[user]
            .deps
            .iter()
            .any(|c| units[rose].cores.contains(c)));
        let selection = Selection::default();
        let none = HashSet::new();
        let all: Vec<_> = (0..units.len()).collect();
        assert_eq!(candidates(&units, &none, &selection, Mode::Strict), all);

        // A present unit is left out, but not one with a missing member.
        let mut base: HashSet<_> = units[rose].cores.iter().copied().collect();
        let without = |unit| {
            all.iter()
                .copied()
                .filter(|&i| i != unit)
                .collect::<Vec<_>>()
        };
        assert_eq!(
            candidates(&units, &base, &selection, Mode::Strict),
            without(rose)
        );
        let missing = *units[rose].cores.last().unwrap();
        base.remove(&missing);
        assert_eq!(candidates(&units, &base, &selection, Mode::Strict), all);
        source.set_initial(base.iter().copied());
        let checked = vlean_refcheck::check(&source.assemble(&[rose], None)?)?;
        assert!(checked.exports.iter().map(core).eq([missing]));

        // Dependents of an excluded unit are only recorded if it can be assumed.
        let mut coverage = Coverage::default();
        for unit in &units {
            let excluded = unit.index == rose;
            coverage.insert(crate::Record {
                index: Some(unit.index),
                name: unit.entries[0].name.clone(),
                members: unit.entries.iter().map(|e| e.name.clone()).collect(),
                class: if excluded { "uncovered" } else { "ok" }.into(),
                rule_rows: Some(1),
                store_rows: Some(crate::StoreRows { expressions: 1 }),
            });
        }
        let measured = super::super::units(&source, &coverage)?;
        let strict = candidates(&measured, &none, &selection, Mode::Strict);
        assert!(!strict.is_empty() && !strict.contains(&rose) && !strict.contains(&user));
        assert_eq!(
            candidates(&measured, &none, &selection, Mode::Assume),
            without(rose)
        );

        // Names and a prefix limit it further. A failed proof does not.
        let named = Selection {
            names: HashSet::from(["Rose".into()]),
            ..Default::default()
        };
        assert_eq!(candidates(&units, &none, &named, Mode::Assume), [rose]);
        let first = Selection {
            first: Some(2),
            failed: HashMap::from([(0, "K".into())]),
            ..Default::default()
        };
        assert_eq!(candidates(&units, &none, &first, Mode::Strict), [0, 1]);
        Ok(())
    }

    #[test]
    fn only_an_explicit_limit_refuses_a_unit_for_its_rows() -> Result<()> {
        let export = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let mut source = Source::recorded(&export)?;
        let units = units(&source, &Coverage::default())?;
        let budget = Budget {
            rows: 250_000,
            memory_mib: 10_240,
        };
        let mut attempt = |selection: &Selection| {
            record(&mut source, &[2], budget, selection, None, None, &units)
        };
        let Outcome::Recorded { rows, .. } = attempt(&Selection::default())? else {
            panic!("expected a whole certificate");
        };
        assert!(rows > 1);
        let explicit = Selection {
            record_rows: Some(1),
            ..Selection::default()
        };
        assert!(matches!(attempt(&explicit)?,
            Outcome::Refused(reason) if reason.contains("--record-rows limit of 1 live rule rows")
        ));
        Ok(())
    }

    /// Historical K shapes of `Lean.Compiler.LCNF.Alt` and `Lean.Meta.Grind.Arith.Cutsat.EqCnstr`
    /// before the checked shift shortcuts and separate single-variable group. These samples
    /// exercise both sides of the interaction bound, including the legacy plan format.
    const LCNF_ALT: cut::KernelShape = cut::KernelShape {
        padded_cells: 119_906_808,
        gkr_leaves: 1 << 29,
        interaction_slots: 317_523_440,
        max_air_height: 0,
    };
    const EQ_CNSTR: cut::KernelShape = cut::KernelShape {
        padded_cells: 1_643_206_314,
        gkr_leaves: 1 << 33,
        interaction_slots: 4_605_211_952,
        max_air_height: 0,
    };

    #[test]
    fn the_interaction_bound_is_refused_before_any_memory_comparison() {
        let budget = |memory_mib| Budget {
            rows: 1 << 24,
            memory_mib,
        };
        // No budget lifts the bound, measured or (before slots were recorded) from the leaves.
        let legacy = cut::KernelShape {
            interaction_slots: 0,
            ..EQ_CNSTR
        };
        for shape in [EQ_CNSTR, legacy] {
            let error = budget(u64::MAX).check_shape(shape).unwrap_err();
            assert!(error.is::<super::super::ProofLimit>(), "{error:#}");
        }
        let error = budget(1).check_shape(EQ_CNSTR).unwrap_err();
        assert!(error.is::<super::super::ProofLimit>(), "{error:#}");
        assert!(
            format!("{error:#}").contains("4605211952 LogUp interaction slots")
                && format!("{error:#}").contains("bound of 2013265921")
        );
        // Below the bound, memory decides: LCNF.Alt's GKR floor is 80,896 MiB.
        let error = budget(65_536).check_shape(LCNF_ALT).unwrap_err();
        assert!(error.is::<BudgetLimit>(), "{error:#}");
        assert!(budget(80_896).check_shape(LCNF_ALT).is_ok());
        let at_bound = cut::KernelShape {
            interaction_slots: Budget::INTERACTION_BOUND,
            ..LCNF_ALT
        };
        assert!(budget(u64::MAX)
            .check_shape(at_bound)
            .unwrap_err()
            .is::<super::super::ProofLimit>());
    }

    #[test]
    fn the_air_height_limit_is_refused_at_any_budget() {
        let budget = Budget {
            rows: 20_000_000,
            memory_mib: 196_608,
        };
        let highest = cut::KernelShape {
            padded_cells: Budget::MAX_AIR_HEIGHT,
            gkr_leaves: 1 << 25,
            interaction_slots: Budget::MAX_AIR_HEIGHT,
            max_air_height: Budget::MAX_AIR_HEIGHT,
        };
        assert!(budget.check_shape(highest).is_ok());
        let taller = cut::KernelShape {
            max_air_height: Budget::MAX_AIR_HEIGHT * 2,
            ..highest
        };
        let error = budget.check_shape(taller).unwrap_err();
        assert!(error.is::<super::super::ProofLimit>(), "{error:#}");
    }

    #[test]
    fn a_unit_that_cannot_be_cut_is_refused_with_what_it_needs() -> Result<()> {
        let export =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/NestedAdmission.ndjson");
        let mut source = Source::recorded(&export)?;
        let units = units(&source, &Coverage::default())?;
        let rose = units
            .iter()
            .position(|u| u.entries[0].name == "Rose")
            .expect("the Rose block");
        assert!(!cut_jobs::may_split(&units[rose], &source));
        let budget = Budget {
            rows: 250_000,
            memory_mib: 65_536,
        };
        let refusal = whole_unit_refusal(&units[rose], 253_306, LCNF_ALT, budget);
        assert_eq!(
            refusal,
            "Rose cannot be cut: it needs 253306 rule rows and an estimated 80896 MiB of K memory \
             (119906808 padded cells, 536870912 GKR leaves) within a budget of 250000 rows / 65536 \
             MiB; plan with --rows 253306 --memory-mib 80896 or more (the options apply to every \
             batch; there is no per-unit override)"
        );
        assert_eq!(
            whole_unit_refusal(&units[rose], 3_151_460, EQ_CNSTR, budget),
            "Rose cannot be cut, and its K trace has 4605211952 LogUp interaction slots, at or \
             above the proof system's bound of 2013265921: no --rows or --memory-mib can prove it"
        );
        let taller = cut::KernelShape {
            max_air_height: 1 << 25,
            ..LCNF_ALT
        };
        assert_eq!(
            whole_unit_refusal(&units[rose], 253_306, taller, budget),
            "Rose cannot be cut, and its K trace has an AIR of height 33554432, above the \
             verifier's limit of 16777216: no --rows or --memory-mib can prove it"
        );
        // The recorder refuses the whole block (no cut, no retry) when it is over the row
        // budget, with its measured shape.
        let small = Budget {
            rows: 100,
            memory_mib: 10_240,
        };
        let reply = record(
            &mut source,
            &[rose],
            small,
            &Selection::default(),
            None,
            None,
            &units,
        )?;
        let Outcome::Budget(reason) = reply else {
            panic!("an over-budget nested block must be refused");
        };
        assert!(
            reason.starts_with("Rose cannot be cut: it needs ")
                && reason.contains("within a budget of 100 rows / 10240 MiB; plan with --rows "),
            "{reason}"
        );
        Ok(())
    }

    #[test]
    fn a_unit_over_the_row_budget_is_cut_and_archived() -> Result<()> {
        let export = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let mut source = Source::recorded(&export)?;
        let units = units(&source, &Coverage::default())?;
        let dir = std::env::temp_dir().join(format!("vlean-archived-cut-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir(&dir)?;
        let budget = Budget {
            rows: 12,
            memory_mib: 10_240,
        };
        let selection = Selection::default();
        let reply = record(
            &mut source,
            &[2],
            budget,
            &selection,
            None,
            Some(&dir),
            &units,
        )?;
        let Outcome::Cut { pieces, .. } = reply else {
            panic!("a unit over the row budget must be cut");
        };
        assert!(pieces.len() > 1);
        for piece in &pieces {
            let archive = piece.archive.as_ref().expect("archived piece");
            assert!(piece.certificate.is_none() && dir.join("jobs").join(archive).is_file());
        }
        std::fs::remove_dir_all(&dir)?;
        Ok(())
    }

    #[test]
    fn an_assembly_failure_is_fatal() -> Result<()> {
        let export = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let mut source = Source::recorded(&export)?;
        let units = units(&source, &Coverage::default())?;
        // A duplicate index is an internal request error on an otherwise
        // valid declaration. It must not turn into a refusal.
        let result = record_with_replay(
            &mut source,
            &[0, 0],
            Budget {
                rows: 250_000,
                memory_mib: 10_240,
            },
            &Selection::default(),
            None,
            None,
            &units,
            |_| panic!("a failed assembly cannot be replayed"),
        );
        let error = result.err().expect("invalid request must abort planning");
        assert!(format!("{error:#}").starts_with("assembling the recorded graph: "));
        Ok(())
    }

    #[test]
    fn only_a_singleton_replay_rejection_is_a_refusal() -> Result<()> {
        let export = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let mut source = Source::recorded(&export)?;
        let units = units(&source, &Coverage::default())?;
        for selected in [&[0, 1][..], &[0][..]] {
            let mut attempts = 0;
            let result = record_with_replay(
                &mut source,
                selected,
                Budget {
                    rows: 250_000,
                    memory_mib: 10_240,
                },
                &Selection::default(),
                None,
                None,
                &units,
                |_| {
                    attempts += 1;
                    eyre::bail!("injected replay invariant failure")
                },
            );
            if selected.len() == 1 {
                assert!(matches!(
                    result?,
                    Outcome::Refused(reason)
                        if reason == "replay-reject: reference-check: injected replay invariant failure"
                ));
            } else {
                let error = result.err().expect("a failed batch must not be bisected");
                assert!(
                    format!("{error:#}").contains("reference-check failed for the recorded batch")
                );
            }
            assert_eq!(attempts, 1);
        }
        Ok(())
    }
}
