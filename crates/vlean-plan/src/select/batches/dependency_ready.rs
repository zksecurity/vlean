use super::*;

mod proactive;

const SPECULATIVE_LOOKAHEAD: usize = 1024;
const MAX_SPECULATIVE_GROUPS: usize = 2;

/// Every edge counts one distinct dependency core. Several edges from the
/// same unit can become available together when a whole block is placed.
struct Ready {
    missing: Vec<usize>,
    claimed: Vec<bool>,
    ordinary: BTreeSet<usize>,
    large: BTreeSet<usize>,
    expensive: proactive::Priority,
}

impl Ready {
    fn new(consumer: &mut Consumer<'_>, recorder: &Recorder<'_>) -> Self {
        let budget = recorder.budget;
        for unit in consumer.units {
            if consumer.missing_provider[unit.index] || consumer.coverage_refusal(unit).is_some() {
                consumer.eligible(&[unit.index]);
            }
        }
        let mut ready = Self {
            missing: consumer
                .units
                .iter()
                .map(|unit| {
                    unit.deps
                        .iter()
                        .filter(|c| !consumer.available.contains(*c))
                        .count()
                })
                .collect(),
            claimed: vec![false; consumer.units.len()],
            ordinary: BTreeSet::new(),
            large: BTreeSet::new(),
            expensive: if recorder.selection.layout.is_some() {
                proactive::Priority::new(consumer, budget, recorder.run_dir)
            } else {
                proactive::Priority::default()
            },
        };
        for unit in consumer.units {
            if ready.missing[unit.index] == 0 {
                ready.insert(unit.index, consumer, budget);
            }
        }
        ready
    }

    fn insert(&mut self, i: usize, consumer: &Consumer<'_>, budget: Budget) {
        if self.claimed[i] || consumer.statuses[i].is_some() || consumer.blocked[i] {
            return;
        }
        if large_proposal(&consumer.units[i], budget) {
            self.large.insert(i);
        } else {
            self.ordinary.insert(i);
        }
    }

    fn remove(&mut self, i: usize) {
        self.ordinary.remove(&i);
        self.large.remove(&i);
        self.expensive.remove(i);
    }

    fn placed(&mut self, provider: usize, consumer: &Consumer<'_>, budget: Budget) {
        for &i in &consumer.dependents[provider] {
            // Previously replayed units were accounted for at initialization.
            if consumer.statuses[i].is_none() {
                self.missing[i] -= 1;
                if self.missing[i] == 0 {
                    self.insert(i, consumer, budget);
                }
            }
        }
    }

    fn group(&self, consumer: &Consumer<'_>, budget: Budget) -> (Vec<usize>, Work) {
        // Start with the oldest ready unit, then preserve locality among
        // both published dependencies and those satisfied in this batch.
        let Some(mut i) = self.ordinary.first().copied() else {
            return (Vec::new(), Work::default());
        };
        let mut group = Vec::new();
        let mut work = Work::default();
        let mut local = BTreeSet::new();
        let mut local_edges = HashMap::<usize, usize>::new();
        let target = proposal_budget(budget);
        loop {
            local.remove(&i);
            group.push(i);
            work = work.plus(proposal_price(consumer.units[i].work, budget.rows));
            for &child in &consumer.dependents[i] {
                if child <= i
                    || self.claimed[child]
                    || consumer.statuses[child].is_some()
                    || consumer.blocked[child]
                    || self.missing[child] == 0
                    || large_proposal(&consumer.units[child], budget)
                {
                    continue;
                }
                let edges = local_edges.entry(child).or_default();
                *edges += 1;
                if *edges == self.missing[child] {
                    local.insert(child);
                }
            }
            let Some(next) = self
                .ordinary
                .range((std::ops::Bound::Excluded(i), std::ops::Bound::Unbounded))
                .next()
                .into_iter()
                .chain(local.first())
                .copied()
                .min()
            else {
                break;
            };
            let price = proposal_price(consumer.units[next].work, budget.rows);
            if !work.plus(price).fits(target) {
                break;
            }
            i = next;
        }
        (group, work)
    }

    fn claim(&mut self, group: &[usize]) {
        for &i in group {
            self.remove(i);
            self.claimed[i] = true;
        }
    }

    fn claim_extension(&mut self, i: usize, next_retry: &mut usize) -> Request {
        debug_assert!(!self.claimed[i]);
        self.claim(&[i]);
        let mut request = Request::new(*next_retry, vec![i]);
        *next_retry += 1;
        request.extended = true;
        request
    }

    fn last_worker_extension(&self) -> Option<usize> {
        self.ordinary
            .is_empty()
            .then(|| self.expensive.first_ready(&self.large))
            .flatten()
    }

    fn speculative_group(
        &self,
        consumer: &Consumer<'_>,
        providers: &HashMap<Words, usize>,
        active: &BTreeMap<usize, Request>,
        budget: Budget,
        ready_work: Work,
    ) -> Option<Vec<usize>> {
        let recording: HashSet<_> = active
            .values()
            .filter(|request| !request.extended && request.units.len() > 1)
            .flat_map(|request| request.units.iter().copied())
            .filter(|&i| !consumer.blocked[i])
            .collect();
        let target = proposal_budget(budget);
        for request in active.values() {
            let start = request.units[0];
            let end = start
                .saturating_add(SPECULATIVE_LOOKAHEAD)
                .min(consumer.units.len());
            let mut group = Vec::new();
            let mut local = HashSet::new();
            let mut work = Work::default();
            for i in start..end {
                // Every member must depend on a recording provider, either
                // directly or through an earlier member of this group.
                // Leave ready roots and their local children to group().
                if self.missing[i] == 0
                    || self.claimed[i]
                    || consumer.statuses[i].is_some()
                    || consumer.blocked[i]
                {
                    continue;
                }
                let unit = &consumer.units[i];
                let price = proposal_price(unit.work, budget.rows);
                if large_proposal(unit, budget)
                    || !work.plus(price).fits(target)
                    || !unit.deps.iter().all(|core| {
                        if consumer.available.contains(core) {
                            return true;
                        }
                        providers.get(core).is_some_and(|&provider| {
                            local.contains(&provider)
                                || (provider < i && recording.contains(&provider))
                        })
                    })
                {
                    if group.is_empty() {
                        continue;
                    }
                    break;
                }
                work = work.plus(price);
                group.push(i);
                local.insert(i);
            }
            if group.len() > 1 && work.rows >= target.rows / 4 && work.rows > ready_work.rows {
                return Some(group);
            }
        }
        None
    }
}

#[derive(PartialEq, Eq)]
enum Dispatch {
    Gated,
    SpeculativeGroup,
    ProactiveExtension,
}

enum Wait {
    Static(usize),
    Import(usize),
}

struct Parked {
    request: Request,
    reply: Option<Reply>,
    charge: u64,
    static_group: Option<usize>,
    isolated_oom: Option<bool>,
}

#[derive(Default)]
struct Queue {
    pending: VecDeque<Request>,
    // A soft stop asks for one bounded retry. It gives no evidence yet
    // that the singleton will require an extended recorder or a cut.
    bounded: HashSet<usize>,
    extensions: VecDeque<Request>,
    isolated: VecDeque<(Request, bool)>,
    active: BTreeMap<usize, Request>,
    parked: BTreeMap<usize, Vec<Parked>>,
    parked_bytes: u64,
    completed: VecDeque<(Request, Reply)>,
    // Keep an admission charged until all its units finish, including
    // children of splits and requests awaiting a transport retry.
    speculative: Vec<Vec<usize>>,
}

fn static_wait(
    request: &Request,
    consumer: &Consumer<'_>,
    providers: &HashMap<Words, usize>,
) -> Result<Option<usize>> {
    let mut local = HashSet::new();
    for &i in &request.units {
        if consumer.blocked[i] {
            continue;
        }
        for core in &consumer.units[i].deps {
            if consumer.available.contains(core) || local.contains(core) {
                continue;
            }
            let provider = *providers
                .get(core)
                .ok_or_else(|| eyre!("missing provider for ready unit {i}"))?;
            if !consumer.blocked[provider] {
                return Ok(Some(provider));
            }
        }
        local.extend(consumer.units[i].cores.iter().copied());
    }
    Ok(None)
}

impl Queue {
    fn wait_to_isolate(&mut self, provider: usize, request: Request, oom: bool) {
        self.parked.entry(provider).or_default().push(Parked {
            request,
            reply: None,
            charge: 0,
            static_group: None,
            isolated_oom: Some(oom),
        });
    }

    fn park_blocked_retries(
        &mut self,
        consumer: &Consumer<'_>,
        providers: &HashMap<Words, usize>,
    ) -> Result<()> {
        // A failed early singleton can have several outstanding providers.
        // Drain the pool only when the isolated retry can actually run.
        for _ in 0..self.isolated.len() {
            let (request, oom) = self.isolated.pop_front().unwrap();
            if request.whole_only {
                if let Some(provider) = static_wait(&request, consumer, providers)? {
                    self.wait_to_isolate(provider, request, oom);
                    continue;
                }
            }
            self.isolated.push_back((request, oom));
        }
        Ok(())
    }

    fn required_extensions(&self) -> usize {
        self.extensions.len()
            + self
                .active
                .values()
                .filter(|r| r.extended && (!r.whole_only || !self.extensions.is_empty()))
                .count()
    }

    // The earliest unresolved unit has all its own providers available.
    // Once the ready queues drain, it must be in a parked job that waits
    // for a later unit. That unit itself might still be unclaimed.
    fn cycle_split(&self) -> Option<(usize, usize, usize)> {
        self.parked
            .iter()
            .flat_map(|(&provider, jobs)| {
                jobs.iter().enumerate().filter_map(move |(at, job)| {
                    let units = &job.request.units;
                    let split = units.partition_point(|&i| i < provider);
                    (split > 0 && split < units.len()).then_some((units[0], provider, at, split))
                })
            })
            .min_by_key(|&(first, ..)| first)
            .map(|(_, provider, at, split)| (provider, at, split))
    }

    fn is_empty(&self) -> bool {
        self.pending.is_empty()
            && self.extensions.is_empty()
            && self.isolated.is_empty()
            && self.active.is_empty()
            && self.parked.is_empty()
            && self.completed.is_empty()
    }

    fn retry(&mut self, recorder: &mut Recorder<'_>, units: Vec<usize>, extended: bool) {
        let index = recorder.next_retry;
        recorder.next_retry += 1;
        let mut request = Request::new(index, units);
        request.extended = extended;
        if extended {
            self.extensions.push_back(request);
        } else {
            self.pending.push_front(request);
        }
    }

    fn wake(&mut self, unit: usize) {
        self.wake_all([unit]);
    }

    fn wake_all(&mut self, units: impl IntoIterator<Item = usize>) {
        let mut static_retries = BTreeMap::<usize, Request>::new();
        for unit in units {
            for parked in self.parked.remove(&unit).into_iter().flatten() {
                self.parked_bytes -= parked.charge;
                let request = parked.request;
                if let Some(oom) = parked.isolated_oom {
                    self.isolated.push_back((request, oom));
                    continue;
                }
                match parked.reply {
                    Some(reply) => self.completed.push_back((request, reply)),
                    None if request.extended => self.extensions.push_back(request),
                    None => {
                        if let Some(group) = parked.static_group {
                            static_retries
                                .entry(group)
                                .or_insert_with(|| Request {
                                    units: Vec::new(),
                                    ..request
                                })
                                .units
                                .extend(request.units);
                        } else {
                            self.pending.push_front(request);
                        }
                    }
                }
            }
        }
        // Providers placed together can release multiple parts of the same
        // split request. Rejoin those parts before checking their remaining waits.
        for mut request in static_retries.into_values() {
            request.units.sort_unstable();
            self.pending.push_front(request);
        }
    }

    // Keep split children owned and pack members that can wake together.
    fn check_static(
        &mut self,
        mut request: Request,
        consumer: &mut Consumer<'_>,
        providers: &HashMap<Words, usize>,
        next_retry: &mut usize,
    ) -> Result<Option<Request>> {
        if static_wait(&request, consumer, providers)?.is_some() {
            let mut local = HashMap::new();
            let mut groups = BTreeMap::<Option<usize>, Vec<usize>>::new();
            for &i in &request.units {
                if consumer.blocked[i] {
                    continue;
                }
                let unit = &consumer.units[i];
                let mut wait = None;
                for core in &unit.deps {
                    if consumer.available.contains(core) {
                        continue;
                    }
                    wait = match local.get(core) {
                        // Missing edges into this request inherit their
                        // provider's wake, keeping local chains packed.
                        Some(&wait) => wait,
                        None => {
                            let provider = *providers
                                .get(core)
                                .ok_or_else(|| eyre!("missing provider for ready unit {i}"))?;
                            // Strict rejection transitively blocks every dependent.
                            debug_assert!(!consumer.blocked[provider]);
                            Some(provider)
                        }
                    };
                    if wait.is_some() {
                        break;
                    }
                }
                local.extend(unit.cores.iter().map(|&core| (core, wait)));
                groups.entry(wait).or_default().push(i);
            }
            let runnable = groups.remove(&None);
            let static_group = (groups.len() > 1).then_some(request.index);
            let mut original_index = Some(request.index);
            for (provider, units) in groups {
                // A wake rechecks every dependency, including across groups
                // when a member needs more than one outstanding provider.
                let index = original_index.take().unwrap_or_else(|| {
                    let index = *next_retry;
                    *next_retry += 1;
                    index
                });
                self.parked
                    .entry(provider.unwrap())
                    .or_default()
                    .push(Parked {
                        request: Request {
                            index,
                            units,
                            ..request
                        },
                        reply: None,
                        charge: 0,
                        static_group,
                        isolated_oom: None,
                    });
            }
            let Some(runnable) = runnable else {
                return Ok(None);
            };
            request = Request {
                index: *next_retry,
                units: runnable,
                ..request
            };
            *next_retry += 1;
        }
        request.units = consumer.eligible(&request.units);
        Ok((!request.units.is_empty()).then_some(request))
    }

    // Single-budget runs keep their original, independent parking cap.
    fn ordinary_charge(&self, recorder: &Recorder<'_>, reply: &Reply) -> Option<u64> {
        let bytes_per_job = recorder.budget.recording_limit().saturating_mul(768).max(1);
        let charge = match &reply.outcome {
            Outcome::Recorded { rows, .. } => rows.saturating_mul(768),
            Outcome::Cut { pieces, .. } => {
                let jobs = recorder.run_dir.unwrap().join("jobs");
                pieces.iter().fold(0u64, |bytes, piece| {
                    let archive = std::fs::metadata(jobs.join(&piece.source))
                        .map_or(bytes_per_job, |meta| meta.len());
                    bytes.saturating_add(archive)
                })
            }
            // Refusals and budget probes hold no witness scratch.
            _ => 0,
        };
        let cap = bytes_per_job.saturating_mul(2).min(
            recorder
                .run_dir
                .and_then(super::super::fork_workers::storage_headroom)
                .unwrap_or(u64::MAX)
                / 4,
        );
        (self.parked_bytes.saturating_add(charge) <= cap).then_some(charge)
    }

    fn park(
        &mut self,
        recorder: &Recorder<'_>,
        wait: Wait,
        request: Request,
        reply: Reply,
        timings: &mut PlanTimings,
    ) {
        let cap = recording_cap(&reply.indices, recorder.budget, recorder.selection);
        let retained = (|| -> Result<Option<u64>> {
            if recorder.selection.layout.is_none() {
                return Ok(self.ordinary_charge(recorder, &reply));
            }
            match &reply.outcome {
                Outcome::Recorded {
                    imports,
                    exports,
                    rows,
                    ..
                } => {
                    let key = pipeline::certificate_key(
                        imports.iter().copied(),
                        exports.iter().copied(),
                    )?;
                    recorder.cache.map_or(Ok(None), |cache| {
                        cache.retain_recording(&reply.indices, cap, key, *rows)
                    })
                }
                Outcome::Cut { pieces, .. } => recorder.cache.map_or(Ok(None), |cache| {
                    cache.retain_cut(
                        &reply.indices,
                        cap,
                        pieces.iter().map(|p| p.source.clone()).collect(),
                    )
                }),
                // Refusals and budget probes hold no witness scratch.
                _ => Ok(Some(0)),
            }
        })();
        if let Err(error) = &retained {
            eprintln!("cannot retain recording while waiting for a provider: {error:#}");
        }
        let accounting_failed = retained.is_err();
        let (reply, charge) = if let Ok(Some(charge)) = retained {
            // Replay already checked this witness and its exact exports.
            // Only placement needs the missing providers. The scheduler
            // deduplicates offers if the batch waits on a second provider.
            if let (
                Some(cache),
                Outcome::Recorded {
                    imports,
                    exports,
                    rows,
                    shape,
                    verifier: Some(verifier),
                    ..
                },
            ) = (recorder.cache, &reply.outcome)
            {
                if recorder.layout(&reply.indices, *rows, *shape).is_ok() {
                    cache.offer_kernel(
                        &reply.indices,
                        cap,
                        recorder.ceiling,
                        recorder.selection.layout,
                        imports,
                        exports,
                        *rows,
                        *shape,
                        *verifier,
                    );
                }
            }
            (Some(reply), charge)
        } else {
            match reply.outcome {
                Outcome::Recorded { .. } if !accounting_failed => recorder.discard_result(&reply),
                Outcome::Cut { .. } => {
                    if let Some(cache) = recorder.cache {
                        cache.release_speculation(&reply.indices, cap);
                    }
                }
                _ => {}
            }
            account_discard(reply, timings);
            // Without a retained recording, partition static waits by their
            // providers on the next dispatch. Replay-only imports must stay
            // parked, or the same recording would repeat indefinitely.
            if !accounting_failed && matches!(wait, Wait::Static(_)) && request.units.len() > 1 {
                self.pending.push_front(request);
                return;
            }
            (None, 0)
        };
        self.parked_bytes += charge;
        let (Wait::Static(provider) | Wait::Import(provider)) = wait;
        self.parked.entry(provider).or_default().push(Parked {
            request,
            reply,
            charge,
            static_group: None,
            isolated_oom: None,
        });
    }
}

fn restore_completed(
    consumer: &Consumer<'_>,
    recorder: &mut Recorder<'_>,
    ready: &mut Ready,
    queue: &mut Queue,
) -> Result<()> {
    let Some(cache) = recorder.cache else {
        return Ok(());
    };
    let mut restored = cache.take_restored_recordings();
    // An interrupted run can leave a completed checkpoint after placement
    // has released its marker. Reuse it even without a replay prefix.
    for i in ready.expensive.ranked() {
        let cap = recording_cap(&[i], recorder.budget, recorder.selection);
        if cache.recording(&[i], cap).join("result").is_file() {
            restored.push((vec![i], cap));
        }
    }
    restored.sort_unstable();
    restored.dedup();
    for (units, cap) in restored {
        if units.is_empty()
            || !units.windows(2).all(|pair| pair[0] < pair[1])
            || units.iter().any(|&i| {
                i >= consumer.units.len()
                    || ready.claimed[i]
                    || consumer.statuses[i].is_some()
                    || consumer.blocked[i]
            })
            || cap != recording_cap(&units, recorder.budget, recorder.selection)
        {
            cache.release_speculation(&units, cap);
            continue;
        }
        let outcome = cache.read_recording::<Outcome>(&units, cap, recorder.ceiling.rows)?;
        let valid = match &outcome {
            Some(Outcome::Recorded {
                exports,
                rows,
                shape,
                ..
            }) => {
                recorder.layout(&units, *rows, *shape).is_ok()
                    && *exports == consumer.outputs(&units)
            }
            Some(Outcome::Cut { pieces, .. }) => {
                units.len() == 1
                    && !pieces.is_empty()
                    && recorder.run_dir.is_some_and(|run| {
                        pieces
                            .iter()
                            .all(|piece| pipeline::check_cut_archive(run, &piece.source).is_ok())
                    })
            }
            _ => false,
        };
        if !valid {
            cache.release_speculation(&units, cap);
            continue;
        }
        ready.claim(&units);
        let index = recorder.next_retry;
        recorder.next_retry += 1;
        let request = Request::new(index, units.clone());
        queue.completed.push_back((
            request,
            Reply {
                index,
                indices: units,
                cached: true,
                outcome: outcome.unwrap(),
                timings: RecordingTimings::default(),
            },
        ));
    }
    Ok(())
}

#[test]
fn blocked_early_oom_keeps_its_retry_without_demanding_memory() {
    let mut queue = Queue::default();
    let mut request = Request::new(0, vec![2]);
    request.extended = true;
    request.whole_only = true;
    queue.active.insert(0, request);
    assert_eq!(queue.required_extensions(), 0);
    let request = queue.active.remove(&0).unwrap();
    queue.wait_to_isolate(1, request, true);
    assert!(queue.isolated.is_empty());
    assert_eq!(queue.required_extensions(), 0);
    queue.wake(1);
    let (retry, oom) = queue.isolated.pop_front().unwrap();
    assert_eq!(retry.units, [2]);
    assert!(retry.extended && oom);
    assert!(queue.is_empty());
}

#[test]
fn retry_parts_rejoin_when_their_providers_are_placed_together() {
    let mut queue = Queue::default();
    for (provider, index, units) in [(0, 7, vec![4, 6]), (1, 8, vec![3, 5]), (2, 9, vec![7])] {
        queue.parked.entry(provider).or_default().push(Parked {
            request: Request::new(index, units),
            reply: None,
            charge: 0,
            static_group: Some(7),
            isolated_oom: None,
        });
    }

    queue.wake_all([0, 1]);
    assert_eq!(queue.pending.pop_front().unwrap().units, [3, 4, 5, 6]);
    assert!(queue.pending.is_empty());
    queue.wake(2);
    assert_eq!(queue.pending.pop_front().unwrap().units, [7]);
    assert!(queue.is_empty());
}

// Accepted recordings are accounted for by Consumer::resolve. Count
// the cost of an abandoned recording, too, exactly once across wakes.
fn account_discard(reply: Reply, timings: &mut PlanTimings) {
    if reply.cached {
        timings.cache_hits += 1;
    } else {
        timings.attempts += 1;
    }
    timings.worker.add(reply.timings);
}

fn split_probe(outcome: &Outcome) -> bool {
    matches!(
        outcome,
        Outcome::Budget(_) | Outcome::Retry(_) | Outcome::Refused(_) | Outcome::Outlier { .. }
    )
}

#[allow(clippy::too_many_arguments)]
fn process(
    consumer: &mut Consumer<'_>,
    recorder: &mut Recorder<'_>,
    queue: &mut Queue,
    ready: &mut Ready,
    providers: &HashMap<Words, usize>,
    request: Request,
    mut reply: Reply,
    timings: &mut PlanTimings,
) -> Result<()> {
    ensure!(
        request.units == reply.indices,
        "ready recorder changed its admission units"
    );
    // A worker panic or failed reference check is an operational failure,
    // even if the request has since lost a provider.
    if let Outcome::Fatal(reason) = &reply.outcome {
        eyre::bail!("recording batch starting at {}: {reason}", reply.indices[0]);
    }
    if !matches!(
        reply.outcome,
        Outcome::Recorded { .. } | Outcome::Cut { .. }
    ) {
        if let Some(cache) = recorder.cache {
            cache.release_speculation(
                &reply.indices,
                recording_cap(&reply.indices, recorder.budget, recorder.selection),
            );
        }
    }

    if request.units.iter().any(|&i| consumer.blocked[i]) {
        // A provider can fail while recording is in flight. Retry surviving
        // units through the static gate, without classifying their imports.
        recorder.discard_result(&reply);
        account_discard(reply, timings);
        timings.filtered += 1;
        let remaining: Vec<_> = request
            .units
            .into_iter()
            .filter(|&i| !consumer.blocked[i])
            .collect();
        if !remaining.is_empty() {
            queue.retry(recorder, remaining, request.extended);
        }
        return Ok(());
    }
    if request.units.len() > 1 && split_probe(&reply.outcome) {
        // These results only bisect a request or isolate an outlier.
        // Each resulting request still checks its static providers.
        return split_or_resolve(consumer, recorder, queue, request, reply, timings);
    }
    let imports = match &reply.outcome {
        Outcome::Recorded {
            imports,
            exports,
            rows,
            shape,
            ..
        } => {
            ensure!(
                *exports == consumer.outputs(&reply.indices),
                "batch recorder returned wrong exports"
            );
            recorder
                .layout(&reply.indices, *rows, *shape)
                .is_ok()
                .then_some(imports)
        }
        Outcome::Cut { imports, .. } => Some(imports),
        _ => None,
    };
    if let Some(provider) = static_wait(&request, consumer, providers)? {
        timings.parked_recordings += 1;
        queue.park(recorder, Wait::Static(provider), request, reply, timings);
        return Ok(());
    }
    if request.whole_only
        && (matches!(reply.outcome, Outcome::Escalate)
            || (matches!(reply.outcome, Outcome::Recorded { .. }) && imports.is_none()))
    {
        // The provider is ready. Cut as required work, reusing the checked
        // checkpoint when the early witness fit the private file limit.
        if let Some(cache) = recorder.cache {
            cache.release_speculation(
                &request.units,
                recording_cap(&request.units, recorder.budget, recorder.selection),
            );
        }
        timings.worker.add(reply.timings);
        timings.attempts += 1;
        queue.retry(recorder, request.units, true);
        return Ok(());
    }
    if let Some(core) = imports.and_then(|imports| {
        imports
            .iter()
            .find(|core| !consumer.available.contains(*core))
    }) {
        let provider = *providers
            .get(core)
            .ok_or_else(|| eyre!("recorded import differs from importer"))?;
        ensure!(
            !request.units.contains(&provider),
            "recorded batch imports one of its own exports"
        );
        if consumer.statuses[provider].is_none() && !consumer.blocked[provider] {
            timings.parked_recordings += 1;
            queue.park(recorder, Wait::Import(provider), request, reply, timings);
            return Ok(());
        }
        // A failed actual provider can affect just one member of a batch.
        split_or_resolve(consumer, recorder, queue, request, reply, timings)?;
        return Ok(());
    } else if matches!(reply.outcome, Outcome::Escalate) {
        ensure!(
            request.units.len() == 1 && !request.extended,
            "invalid extended recording probe"
        );
        timings.worker.add(std::mem::take(&mut reply.timings));
        timings.attempts += 1;
        queue.retry(recorder, request.units, true);
        return Ok(());
    } else {
        let indices = request.units.clone();
        split_or_resolve(consumer, recorder, queue, request, reply, timings)?;
        let placed = indices
            .into_iter()
            .filter(|&i| matches!(consumer.statuses[i], Some(UnitStatus::Covered)))
            .inspect(|&i| ready.placed(i, consumer, recorder.budget));
        queue.wake_all(placed);
    }
    Ok(())
}

fn split_or_resolve(
    consumer: &mut Consumer<'_>,
    recorder: &mut Recorder<'_>,
    queue: &mut Queue,
    request: Request,
    reply: Reply,
    timings: &mut PlanTimings,
) -> Result<()> {
    let split = request.units.len() > 1
        && (split_probe(&reply.outcome)
            || match &reply.outcome {
                Outcome::Recorded {
                    imports,
                    rows,
                    shape,
                    ..
                } => {
                    recorder.layout(&reply.indices, *rows, *shape).is_err()
                        || consumer.missing_import(imports)?.is_some()
                }
                _ => false,
            });
    if !split {
        if let [i] = request.units.as_slice() {
            queue.bounded.remove(i);
        }
        let accepted = consumer.accepted;
        let cut = matches!(reply.outcome, Outcome::Cut { .. }).then(|| reply.indices.clone());
        consumer.resolve(recorder, request.index, request.units, reply, timings)?;
        if let (Some(indices), Some(cache)) = (cut, recorder.cache) {
            cache.release_speculation(
                &indices,
                recording_cap(&indices, recorder.budget, recorder.selection),
            );
        }
        timings.ready_batches += usize::from(consumer.accepted != accepted);
        return Ok(());
    }
    if let Outcome::Outlier { unit, rows, soft } = reply.outcome {
        ensure!(
            request.units.contains(&unit),
            "outlier outside its admission group"
        );
        if soft {
            queue.bounded.insert(unit);
        }
        for part in discovery::partition(&request.units, unit).rev() {
            queue.retry(recorder, part.to_vec(), !soft && part == [unit]);
        }
        timings.outliers += 1;
        eprintln!(
            "{}",
            serde_json::json!({"event": "plan_outlier", "unit": unit, "rows": rows, "soft": soft, "range_units": request.units.len()})
        );
    } else {
        let (left, right) = request.units.split_at(request.units.len() / 2);
        queue.retry(recorder, right.to_vec(), false);
        queue.retry(recorder, left.to_vec(), false);
        timings.splits += 1;
    }
    recorder.discard_result(&reply);
    account_discard(reply, timings);
    Ok(())
}

pub(super) fn run(
    consumer: &mut Consumer<'_>,
    recorder: &mut Recorder<'_>,
    providers: &HashMap<Words, usize>,
    progress: &mut crate::timing::Progress,
    timings: &mut PlanTimings,
) -> Result<()> {
    let mut ready = Ready::new(consumer, recorder);
    consumer.newly_blocked.as_mut().unwrap().clear();
    let mut queue = Queue::default();
    restore_completed(consumer, recorder, &mut ready, &mut queue)?;
    let bytes_per_job = recorder.budget.recording_limit().saturating_mul(768).max(1);
    let extended_mib = FIRST_EXTENDED_GRANT_MIB.max(recording_reservation(
        recorder.ordinary_mib,
        recorder.budget,
        0,
        true,
    ));

    // A kill can arrive while a different reply is being placed. Keep
    // unaccounted scope events until we see the dead worker or drain.
    let scope = recorder
        .memory
        .as_ref()
        .and_then(|_| pipeline::scope_directory().ok());
    let mut before = None;
    let mut memory_skips = 0;
    let mut extension_skips = 0;
    loop {
        loop {
            for i in consumer.newly_blocked.as_mut().unwrap().drain(..) {
                ready.remove(i);
                queue.wake(i);
            }
            let Some((request, reply)) = queue.completed.pop_front() else {
                break;
            };
            process(
                consumer, recorder, &mut queue, &mut ready, providers, request, reply, timings,
            )?;
            progress.update(
                consumer.resolved,
                consumer.units.len(),
                consumer.singleton_estimate,
            );
        }
        queue.park_blocked_retries(consumer, providers)?;
        if ready.ordinary.is_empty() && ready.large.is_empty() && queue.is_empty() {
            break;
        }
        queue.speculative.retain(|group| {
            group
                .iter()
                .any(|&i| consumer.statuses[i].is_none() && !consumer.blocked[i])
                || queue
                    .active
                    .values()
                    .any(|request| group.binary_search(&request.units[0]).is_ok())
        });
        if recorder.pool.is_none() && recorder.count != 0 {
            ensure!(
                super::super::fork_workers::wait_for_coordinator_threads(),
                "cannot restart ready recorders with an active coordinator thread"
            );
            recorder.start(recorder.count, "batch")?;
        }
        let active = recorder
            .pool
            .iter()
            .flat_map(|pool| &pool.workers)
            .filter_map(|worker| worker.job.as_ref());
        let mut reserved: u64 = active.clone().map(|job| job.reserved_mib).sum();
        let mut extending = active.filter(|job| job.extended_unit.is_some()).count();
        let may_dispatch = recorder.refresh_memory(reserved)?;
        let ceiling = match &recorder.memory {
            Some(memory) if memory.lease.state != pipeline::LeaseState::Fixed => {
                memory.lease.mib.max(memory.max_mib / 2).min(memory.max_mib)
            }
            _ => recorder
                .available_mib
                .saturating_add(pipeline::COORDINATOR_MIB),
        };
        let width = recorder
            .run_dir
            .and_then(super::super::fork_workers::storage_headroom)
            .map_or(recorder.count, |bytes| {
                (bytes / bytes_per_job).max(1) as usize
            });
        let live_workers = recorder
            .pool
            .iter()
            .flat_map(|pool| &pool.workers)
            .filter(|worker| worker.pid.is_some())
            .count();
        let proactive_slots = proactive::slots(
            live_workers.min(width),
            recorder.available_mib,
            recorder.ordinary_mib,
            extended_mib,
        );
        // A backlog of optional recordings must never ask the supervisor
        // to drain proofs or hold a lease enlarged by an earlier OOM.
        let required = queue.required_extensions();
        let (slots, grant) = extension_window(
            recorder.count,
            required,
            recorder.ordinary_mib,
            extended_mib,
            ceiling,
        );
        if let Some(memory) = recorder.memory.as_mut() {
            if grant > 0 {
                memory.request(grant);
            } else {
                memory.release();
            }
        }
        if queue.active.is_empty() {
            before = scope_oom_counters(scope.as_deref());
        }
        let pool = recorder.pool.as_mut();
        let idle = pool
            .into_iter()
            .flat_map(|pool| &mut pool.workers)
            .filter(|worker| worker.job.is_none() && worker.pid.is_some());
        for worker in idle {
            // An isolated retry needs the pool to drain. Keep receiving
            // live work, but don't postpone the retry behind new jobs.
            if !may_dispatch || !queue.isolated.is_empty() || queue.active.len() >= width {
                break;
            }
            let pinned = extending as u64 * extended_mib;
            let can_pool = extending < slots
                && pinned + extended_mib + recorder.ordinary_mib <= recorder.available_mib;
            let extend =
                can_pool && reserved.saturating_add(extended_mib) <= recorder.available_mib;
            let reservation = |indices: &[usize], bounded: &HashSet<usize>| match indices {
                [i] if bounded.contains(i) => recorder.ordinary_mib.max(ordinary_reserve_mib(
                    recorder.budget.batch_recording_limit(1),
                )),
                [i] => recording_reservation(
                    recorder.ordinary_mib,
                    recorder.budget,
                    recorder.units[*i].work.rows,
                    cut_jobs::may_split(&recorder.units[*i], &recorder.src),
                ),
                _ => recorder.ordinary_mib,
            };
            let (request, mut reserve, dispatch) =
                if let Some(request) = extend.then(|| queue.extensions.pop_front()).flatten() {
                    extension_skips = 0;
                    (request, extended_mib, Dispatch::Gated)
                } else {
                    // Allow backfill while a grant is in flight. Once an
                    // extension has missed two pool widths, free only enough
                    // memory to start it. A zero-slot lease needs isolation.
                    if queue.extensions.is_empty() || (!can_pool && (slots > 0 || extending > 0)) {
                        extension_skips = 0;
                    } else {
                        extension_skips += 1;
                        if extension_skips > 2 * recorder.count {
                            break;
                        }
                    }
                    if !recording_fits(reserved, recorder.ordinary_mib, recorder.available_mib) {
                        break;
                    }
                    let prefer_large = timings.proposed.is_multiple_of(3) || memory_skips != 0;
                    // Draining ordinary recorders cannot reclaim memory held
                    // by an extension. Backfill until that extension finishes.
                    let needs_drain = |units: &[usize]| {
                        let needed = reservation(units, &queue.bounded);
                        !recording_fits(reserved, needed, recorder.available_mib)
                            && recording_fits(pinned, needed, recorder.available_mib)
                    };
                    let large = ready.large.first().copied();
                    let large_fits = large.is_some_and(|i| {
                        recording_fits(
                            reserved,
                            reservation(&[i], &queue.bounded),
                            recorder.available_mib,
                        )
                    });
                    if queue
                        .pending
                        .iter()
                        .any(|request| needs_drain(&request.units))
                        || (prefer_large && large.is_some_and(|i| needs_drain(&[i])))
                    {
                        memory_skips += 1;
                        if memory_skips > 2 * recorder.count {
                            // Release only enough ordinary reservations to fit
                            // the job that has repeatedly missed dispatch.
                            break;
                        }
                    } else {
                        memory_skips = 0;
                    }
                    if let Some(request) = queue
                        .pending
                        .iter()
                        .position(|request| {
                            recording_fits(
                                reserved,
                                reservation(&request.units, &queue.bounded),
                                recorder.available_mib,
                            )
                        })
                        .and_then(|pos| queue.pending.remove(pos))
                    {
                        let reserve = reservation(&request.units, &queue.bounded);
                        (request, reserve, Dispatch::Gated)
                    } else if let Some(i) = (extending < proactive_slots
                        && reserved.saturating_add(extended_mib) <= recorder.available_mib
                        && queue.extensions.is_empty()
                        && memory_skips == 0)
                        .then(|| {
                            ready.expensive.candidate(&ready.missing, |i| {
                                recorder.cache.is_some_and(|cache| {
                                    cache.reserve_speculation(
                                        &[i],
                                        recording_cap(&[i], recorder.budget, recorder.selection),
                                    )
                                })
                            })
                        })
                        .flatten()
                    {
                        let mut request = ready.claim_extension(i, &mut recorder.next_retry);
                        request.whole_only = ready.missing[i] != 0;
                        timings.proposed += 1;
                        (request, extended_mib, Dispatch::ProactiveExtension)
                    } else {
                        if live_workers.min(width) <= 1
                            && queue.active.is_empty()
                            && queue.pending.is_empty()
                            && queue.extensions.is_empty()
                            && ready.last_worker_extension().is_some()
                        {
                            // With no ordinary work, the last slot can record a ready
                            // expensive unit through the isolated extension path.
                            break;
                        }
                        let mut dispatch = Dispatch::Gated;
                        let units = if large_fits && (prefer_large || ready.ordinary.is_empty()) {
                            vec![*ready.large.first().unwrap()]
                        } else {
                            let (units, work) = ready.group(consumer, recorder.budget);
                            if work.rows < proposal_budget(recorder.budget).rows / 2
                                && queue.speculative.len() < MAX_SPECULATIVE_GROUPS
                            {
                                if let Some(group) = ready
                                    .speculative_group(
                                        consumer,
                                        providers,
                                        &queue.active,
                                        recorder.budget,
                                        work,
                                    )
                                    .filter(|group| {
                                        recorder.selection.layout.is_none()
                                            || recorder.cache.is_some_and(|cache| {
                                                cache.reserve_speculation(
                                                    group,
                                                    recording_cap(
                                                        group,
                                                        recorder.budget,
                                                        recorder.selection,
                                                    ),
                                                )
                                            })
                                    })
                                {
                                    dispatch = Dispatch::SpeculativeGroup;
                                    queue.speculative.push(group.clone());
                                    group
                                } else {
                                    units
                                }
                            } else {
                                units
                            }
                        };
                        if units.is_empty() {
                            break;
                        }
                        ready.claim(&units);
                        let index = recorder.next_retry;
                        recorder.next_retry += 1;
                        timings.proposed += 1;
                        let reserve = reservation(&units, &queue.bounded);
                        let request = Request::new(index, units);
                        if !recording_fits(reserved, reserve, recorder.available_mib) {
                            queue.pending.push_back(request);
                            continue;
                        }
                        (request, reserve, dispatch)
                    }
                };
            let original_index = request.index;
            // A speculative admission can record from the input interfaces.
            // Only initial dispatch bypasses the static gate. Replies and
            // retries still go through their normal dependency checks.
            let mut request = if dispatch == Dispatch::Gated {
                let Some(request) =
                    queue.check_static(request, consumer, providers, &mut recorder.next_retry)?
                else {
                    continue;
                };
                request
            } else {
                request
            };
            if request.index != original_index && !request.extended {
                reserve = reservation(&request.units, &queue.bounded);
                if !recording_fits(reserved, reserve, recorder.available_mib) {
                    queue.pending.push_front(request);
                    continue;
                }
            }
            request.isolate_outliers = !request.extended && request.units.len() > 1;
            let index = request.index;
            if let Err(error) = worker.dispatch.as_ref().unwrap().send(Request {
                units: request.units.clone(),
                ..request
            }) {
                eprintln!("batch recorder transport failed: {error:#}; retrying alone");
                worker.terminate();
                worker.reap();
                if let Some(cache) = recorder.cache {
                    cache.recover_speculation(
                        &request.units,
                        recording_cap(&request.units, recorder.budget, recorder.selection),
                    );
                }
                queue.isolated.push_back((request, false));
                queue.park_blocked_retries(consumer, providers)?;
                timings.retries += 1;
                continue;
            }
            reserved += reserve;
            if request.extended {
                extending += 1;
                timings.pooled_extensions += 1;
                timings.speculative_extensions += 1;
                eprintln!(
                    "{}",
                    serde_json::json!({"event": "plan_extension", "unit": request.units[0],
                        "speculative": true, "active": queue.active.len() + 1,
                        "proactive": dispatch == Dispatch::ProactiveExtension,
                        "missing_static_cores": ready.missing[request.units[0]],
                        "reserved_mib": reserved, "available_mib": recorder.available_mib})
                );
            }
            timings.speculative_groups += usize::from(dispatch == Dispatch::SpeculativeGroup);
            worker.job = Some(Job {
                index,
                reserved_mib: reserve,
                extended_unit: request.extended.then(|| request.units[0]),
            });
            queue.active.insert(index, request);
        }
        if !consumer.newly_blocked.as_ref().unwrap().is_empty() {
            continue;
        }
        let active_width = queue.active.len();
        if recorder.memory.is_some() && recorder.active_width != active_width {
            recorder.active_width = active_width;
            eprintln!(
                "{}",
                serde_json::json!({"event": "plan_recorders",
                    "active": active_width, "pool": recorder.count, "reserved_mib": reserved,
                    "ready_units": ready.ordinary.len() + ready.large.len(),
                    "pending_jobs": queue.pending.len() + queue.extensions.len() + queue.isolated.len(),
                    "parked_jobs": queue.parked.values().map(Vec::len).sum::<usize>(),
                    "waiting_on_providers": queue.parked.len(), "parked_bytes": queue.parked_bytes,
                    "available_mib": recorder.available_mib,
                })
            );
        }
        if active_width != 0 {
            let pool = recorder.pool.as_mut().unwrap();
            let start = Instant::now();
            let mut fault_status = None;
            let result = Recorder::receive_with_status(pool, &mut fault_status);
            timings.wait += start.elapsed();
            match result {
                Ok(Some(reply)) => {
                    timings.out_of_order += usize::from(
                        queue
                            .active
                            .first_key_value()
                            .is_some_and(|(&first, _)| first != reply.index),
                    );
                    let request = queue.active.remove(&reply.index).unwrap();
                    timings.completions_during_extension +=
                        usize::from(pool.workers.iter().any(|worker| {
                            worker
                                .job
                                .as_ref()
                                .is_some_and(|job| job.extended_unit.is_some())
                        }));
                    queue.completed.push_back((request, reply));
                }
                Ok(None) => {}
                Err(error) => {
                    let failed = queue
                        .active
                        .keys()
                        .copied()
                        .find(|&index| {
                            !pool.workers.iter().any(|worker| {
                                worker.job.as_ref().is_some_and(|job| job.index == index)
                            })
                        })
                        .ok_or(error)?;
                    let request = queue.active.remove(&failed).unwrap();
                    if let Some(cache) = recorder.cache {
                        cache.recover_speculation(
                            &request.units,
                            recording_cap(&request.units, recorder.budget, recorder.selection),
                        );
                    }
                    eprintln!("batch recorder transport failed for job {failed}; retrying alone");
                    let oom = confirmed_recorder_oom(
                        fault_status,
                        before,
                        scope_oom_counters(scope.as_deref()),
                    );
                    if oom {
                        // Consume one event pair. A second worker may have
                        // been killed before this reply reached us.
                        before = before.map(|(events, kills)| (events + 1, kills + 1));
                    }
                    queue.isolated.push_back((request, oom));
                    timings.retries += 1;
                }
            }
            continue;
        }
        if !may_dispatch {
            let start = Instant::now();
            std::thread::sleep(Duration::from_millis(100));
            timings.memory_wait += start.elapsed();
            continue;
        }
        // Isolation uses the existing checked retry and hard memory limits.
        // Wait for live jobs to finish before forking, and use ordinary work
        // whenever an extension cannot run concurrently.
        let fallback = queue
            .isolated
            .pop_front()
            .or_else(|| queue.extensions.pop_front().map(|request| (request, false)))
            .or_else(|| queue.pending.pop_front().map(|request| (request, false)))
            .or_else(|| {
                let i = ready.last_worker_extension()?;
                timings.proposed += 1;
                Some((ready.claim_extension(i, &mut recorder.next_retry), false))
            });
        if let Some((request, oom)) = fallback {
            if request.extended {
                extension_skips = 0;
            }
            if let Some(request) =
                queue.check_static(request, consumer, providers, &mut recorder.next_retry)?
            {
                drop(recorder.pool.take());
                if oom {
                    recorder.grow_after_recorder_kill(request.extended, timings)?;
                }
                let reply = recorder.exclusive_attempt(
                    request.index,
                    request.units.clone(),
                    request.extended,
                    !request.extended && request.units.len() > 1,
                    timings,
                )?;
                if let Some(memory) = recorder.memory.as_mut() {
                    memory.release();
                }
                queue.completed.push_back((request, reply));
            }
            continue;
        }
        if !ready.ordinary.is_empty() || !ready.large.is_empty() {
            // A transport fault can retire the last worker. A live idle
            // pool can be reused after a split request parked itself.
            if recorder
                .pool
                .as_ref()
                .is_some_and(|pool| pool.workers.iter().all(|w| w.pid.is_none()))
            {
                drop(recorder.pool.take());
            }
            continue;
        }
        if let Some((_, parked)) = queue.parked.first_key_value() {
            if let Some(&terminal) = queue
                .parked
                .keys()
                .find(|&&i| consumer.statuses[i].is_some() || consumer.blocked[i])
            {
                queue.wake(terminal);
                continue;
            }
            let (provider, at, split) = queue.cycle_split().ok_or_else(|| {
                eyre!(
                    "unresolved recording dependencies at unit {}",
                    parked[0].request.units[0]
                )
            })?;
            let jobs = queue.parked.get_mut(&provider).unwrap();
            let parked = jobs.swap_remove(at);
            if jobs.is_empty() {
                queue.parked.remove(&provider);
            }
            queue.parked_bytes -= parked.charge;
            if let Some(reply) = parked.reply {
                recorder.discard_result(&reply);
                account_discard(reply, timings);
            }
            let (left, right) = parked.request.units.split_at(split);
            timings.cycle_splits += 1;
            queue.retry(recorder, right.to_vec(), false);
            queue.retry(recorder, left.to_vec(), false);
            timings.splits += 1;
            continue;
        }
        break;
    }
    if let Some(memory) = recorder.memory.as_mut() {
        memory.release();
    }
    let resolved = consumer.resolved;
    for i in 0..consumer.units.len() {
        if consumer.statuses[i].is_none() {
            ensure!(
                consumer.blocked[i],
                "unresolved dependency cycle at unit {i}"
            );
            ensure!(
                consumer.eligible(&[i]).is_empty(),
                "blocked unit {i} has no failed dependency"
            );
        }
    }
    if resolved != consumer.resolved || consumer.accepted == 0 {
        progress.update(
            consumer.resolved,
            consumer.units.len(),
            consumer.singleton_estimate,
        );
    }
    Ok(())
}

#[test]
fn break_a_wait_cycle_at_the_provider_instead_of_fragmenting_its_consumers() {
    let mut queue = Queue::default();
    for (index, (provider, units)) in [
        (2, vec![8, 9, 10, 11, 12]),
        (2, vec![3, 5]),
        (5, vec![1, 2, 4, 6, 7]),
    ]
    .into_iter()
    .enumerate()
    {
        queue.parked.entry(provider).or_default().push(Parked {
            request: Request::new(index, units),
            reply: None,
            charge: 0,
            static_group: None,
            isolated_oom: None,
        });
    }
    assert_eq!(queue.cycle_split(), Some((5, 0, 3)));

    // Unit 3 has no job yet, because it needs unit 1. Only replay
    // discovers that unit 5 in the same job imports unit 3.
    queue.parked.clear();
    queue.parked.entry(3).or_default().push(Parked {
        request: Request::new(0, vec![1, 5]),
        reply: None,
        charge: 0,
        static_group: None,
        isolated_oom: None,
    });
    assert_eq!(queue.cycle_split(), Some((3, 0, 1)));
}
