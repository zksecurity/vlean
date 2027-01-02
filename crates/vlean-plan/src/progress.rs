//! Progress on stderr and the elapsed times of a proof run.
use eyre::Result;
use serde::Serialize;
use std::{collections::BTreeMap, time::Instant};

/// Run one job and report it on stderr. The job returns whether it had to do its work, or could use
/// an earlier result.
pub(crate) fn run_job(job: &str, run: impl FnOnce() -> Result<bool>) -> Result<bool> {
    eprintln!("Started {job}");
    #[cfg(test)]
    if let Some(result) = simulation::result(job) {
        return result;
    }
    let start = Instant::now();
    let result = run();
    let outcome = match result {
        Ok(true) => "Finished",
        Ok(false) => "Reused",
        Err(_) => "Failed",
    };
    eprintln!("{outcome} {job} in {:.1} s", start.elapsed().as_secs_f64());
    // Return the memory of a finished job before the next one starts.
    crate::cut::trim_heap();
    result
}

/// Elapsed times of a proof run.
#[derive(Debug, Default, Serialize)]
pub struct RunTimings {
    pub seconds: f64,
    /// Total time of the jobs of each kind.
    pub stage_seconds: BTreeMap<&'static str, f64>,
}

impl RunTimings {
    pub(crate) fn job(
        &mut self,
        stage: &'static str,
        index: Option<usize>,
        run: impl FnOnce() -> Result<bool>,
    ) -> Result<()> {
        let start = Instant::now();
        let job = index.map_or_else(|| stage.to_owned(), |i| format!("{stage} {i}"));
        let result = run_job(&job, run);
        *self.stage_seconds.entry(stage).or_default() += start.elapsed().as_secs_f64();
        result.map(|_| ())
    }
}

/// Simulated job results, so that tests can reach failures that no valid plan produces.
#[cfg(test)]
pub(crate) mod simulation {
    use eyre::Result;
    use std::{cell::RefCell, rc::Rc};

    type Results = Box<dyn FnMut(&str) -> Option<Result<bool>>>;
    thread_local! {
        static RESULTS: RefCell<Option<Results>> = const { RefCell::new(None) };
    }

    pub(super) fn result(job: &str) -> Option<Result<bool>> {
        RESULTS.with_borrow_mut(|results| results.as_mut()?(job))
    }

    /// Run `test` and return its result with the jobs it started. A job does not run when
    /// `results` has a result for it. `results` gets the stage, the index and the number of earlier starts of that job.
    pub(crate) fn with_results<T>(
        mut results: impl FnMut(&str, usize, usize) -> Option<Result<bool>> + 'static,
        test: impl FnOnce() -> T,
    ) -> (T, Vec<String>) {
        let started = Rc::new(RefCell::new(Vec::new()));
        let log = started.clone();
        RESULTS.set(Some(Box::new(move |job| {
            let earlier = log.borrow().iter().filter(|other| *other == job).count();
            log.borrow_mut().push(job.to_owned());
            let (stage, index) = job.split_once(' ').unwrap_or((job, "0"));
            results(stage, index.parse().unwrap(), earlier)
        })));
        let value = test();
        RESULTS.set(None);
        let started = started.take();
        (value, started)
    }
}
