use super::*;

impl Consumer<'_> {
    /// Commit completed recordings while the ordered request is still in flight.
    /// A retry queued here goes through the normal recorder lease and split window.
    pub(super) fn consume_ready(
        &mut self,
        recorder: &mut Recorder<'_>,
        waiting: usize,
        waiting_units: &[usize],
        group: usize,
        timings: &mut PlanTimings,
        lookahead: usize,
    ) -> Result<()> {
        let extending = recorder.extending();
        let deferred = dependent_closure(&extending, &self.dependents);
        loop {
            let mut completed = None;
            let mut repack = Vec::new();
            let spare = (lookahead / 2)
                .max(2)
                .saturating_sub(recorder.splits.scheduled.len());
            for (&job, reply) in &recorder.buffered {
                if job == waiting || !usable_reply(&reply.outcome) {
                    continue;
                }
                let candidates = self.speculate(&reply.indices);
                let ready = ready_members(
                    &candidates,
                    self.units,
                    &self.statuses,
                    &self.available,
                    waiting_units,
                );
                if ready == reply.indices {
                    if self.recording_ready(&reply.outcome, recorder.budget)? {
                        completed = Some(job);
                        break;
                    }
                } else if repack.len() < spare
                    && !ready.is_empty()
                    && !deferred.is_empty()
                    && matches!(reply.outcome, Outcome::Recorded { .. })
                    // Wait for unrelated providers so each repacked range can
                    // carry all the members independent of the extension.
                    && candidates.iter().any(|unit| deferred.contains(unit))
                    && candidates
                        .iter()
                        .filter(|unit| !deferred.contains(unit))
                        .eq(&ready)
                    && !recorder.splits.scheduled.contains_key(&ready)
                    && !repack.contains(&ready)
                {
                    repack.push(ready);
                }
            }

            // Prefer a completed result. Its exports may make a larger
            // subset ready, or let us use a buffered recording unchanged.
            if let Some(job) = completed {
                let reply = recorder.buffered.remove(&job).unwrap();
                let units = reply.indices.clone();
                if recorder.splits.scheduled.get(&units) == Some(&job) {
                    recorder.splits.scheduled.remove(&units);
                }
                if job < recorder.groups.len() {
                    recorder.buffered.insert(
                        job,
                        Reply {
                            index: job,
                            indices: Vec::new(),
                            cached: false,
                            outcome: Outcome::Empty,
                            timings: RecordingTimings::default(),
                        },
                    );
                }
                self.flush(recorder, timings)?;
                self.resolve(recorder, group, units, reply, timings)?;
                timings.ready_batches += 1;
            } else {
                for units in repack {
                    let job = recorder.next_retry;
                    recorder.next_retry += 1;
                    recorder.splits.scheduled.insert(units.clone(), job);
                    recorder.pending.push_back(Request::new(job, units));
                }
                return Ok(());
            }
        }
    }

    fn recording_ready(&self, outcome: &Outcome, budget: Budget) -> Result<bool> {
        let imports = match outcome {
            Outcome::Recorded {
                imports,
                rows,
                shape,
                ..
            } if *rows <= budget.rows && budget.check_shape(*shape).is_ok() => imports,
            Outcome::Cut {
                imports, pieces, ..
            } if !pieces.is_empty() => imports,
            _ => return Ok(false),
        };
        Ok(self.missing_import(imports)?.is_none())
    }
}

fn usable_reply(outcome: &Outcome) -> bool {
    matches!(outcome, Outcome::Recorded { .. } | Outcome::Cut { .. })
}

fn dependent_closure(blockers: &[usize], dependents: &[Vec<usize>]) -> HashSet<usize> {
    let mut pending = blockers.to_vec();
    let mut closure = HashSet::new();
    while let Some(unit) = pending.pop() {
        if closure.insert(unit) {
            pending.extend(&dependents[unit]);
        }
    }
    closure
}

fn ready_members(
    candidates: &[usize],
    units: &[Unit],
    statuses: &[Option<UnitStatus>],
    available: &HashSet<Words>,
    waiting: &[usize],
) -> Vec<usize> {
    let mut local = HashSet::new();
    candidates
        .iter()
        .copied()
        .filter(|&i| {
            let unit = &units[i];
            if statuses[i].is_some()
                || waiting.binary_search(&i).is_ok()
                || !unit
                    .deps
                    .iter()
                    .all(|dep| available.contains(dep) || local.contains(dep))
            {
                return false;
            }
            local.extend(unit.cores.iter().copied());
            true
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unit(index: usize, cores: &[Words], deps: &[Words]) -> Unit {
        Unit {
            index,
            entries: Vec::new(),
            cores: cores.to_vec(),
            deps: deps.to_vec(),
            work: Work::default(),
            reason: None,
        }
    }

    #[test]
    fn deferral_preserves_ready_dependencies_within_the_group() {
        let blocker = [1; 8];
        let deferred = [2; 8];
        let provider = [3; 8];
        let grouped_provider = [4; 8];
        let consumer = [5; 8];
        let transitively_deferred = [6; 8];
        let units = [
            unit(0, &[blocker], &[]),
            unit(1, &[deferred], &[blocker]),
            unit(2, &[provider, grouped_provider], &[]),
            unit(3, &[consumer], &[grouped_provider]),
            unit(4, &[transitively_deferred], &[deferred]),
        ];
        let statuses = [None, None, None, None, None];
        let candidates = [1, 2, 3, 4];

        assert_eq!(
            ready_members(&candidates, &units, &statuses, &HashSet::new(), &[0]),
            [2, 3]
        );
        assert_eq!(
            ready_members(
                &candidates,
                &units,
                &statuses,
                &HashSet::from([blocker]),
                &[]
            ),
            candidates
        );
    }

    #[test]
    fn repacking_leaves_covered_units_and_the_ordered_request_alone() {
        let covered = [1; 8];
        let waiting = [2; 8];
        let blocked = [3; 8];
        let ready = [4; 8];
        let units = [
            unit(0, &[covered], &[]),
            unit(1, &[waiting], &[]),
            unit(2, &[blocked], &[waiting]),
            unit(3, &[ready], &[covered]),
        ];
        let statuses = [Some(UnitStatus::Covered), None, None, None];

        assert_eq!(
            ready_members(
                &[0, 1, 2, 3],
                &units,
                &statuses,
                &HashSet::from([covered]),
                &[1]
            ),
            [3]
        );
    }

    #[test]
    fn extended_dependencies_include_only_the_affected_units() {
        let dependents = vec![vec![1], vec![3], vec![3], vec![4], vec![], vec![]];

        assert_eq!(
            dependent_closure(&[0], &dependents),
            HashSet::from([0, 1, 3, 4])
        );
        assert!(dependent_closure(&[], &dependents).is_empty());
    }
}
