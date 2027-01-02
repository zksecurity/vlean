//! Record the units that a caller asks for, in a graph of the whole export.
//! The other units keep their place and names but have no rows, and so does a
//! requested unit without a derivation, which is reported instead.
use crate::{
    registry::{check_units, parallel, DEFAULT_PARTITION_SIZE},
    Recorder,
};
use eyre::Result;
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    path::Path,
    sync::{atomic::AtomicUsize, Mutex},
    time::{Duration, Instant},
};
use vlean_cert::{Certificate, Store, Stores};
use vlean_refcheck::dependencies::{observe_piece, RowDependencies};
use vlean_trace::certificate::BatchEmissionFailure;

/// Why a requested unit has no derivation in the graph.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Unrecorded {
    /// The native check, the recorded rules or the replay refuse the unit.
    /// The class of the refusal comes first.
    Refused(String),
    /// The unit has more live rows than the caller allows.
    RowLimit,
    /// Recording failed on a unit that the native check accepts. This is not a
    /// refusal: a caller that needs the unit has to stop.
    Failed(String),
}

pub(super) struct Requested<'a> {
    units: &'a [usize],
    max_rows: Option<usize>,
    unrecorded: Mutex<BTreeMap<usize, Unrecorded>>,
}

/// One unit before it is encoded.
pub(super) struct Derived {
    pub cert: Certificate,
    pub premises: Vec<RowDependencies>,
    /// For the recording and the replay.
    pub elapsed: [Duration; 2],
}

pub(super) enum Failure {
    Recording(BatchEmissionFailure),
    Replay(vlean_refcheck::Error),
}

impl From<Failure> for eyre::Report {
    fn from(failure: Failure) -> Self {
        match failure {
            Failure::Recording(failure) => failure.error.into(),
            Failure::Replay(error) => error.into(),
        }
    }
}

impl Derived {
    fn empty() -> Self {
        fn store<T>() -> Store<T> {
            Store {
                providers: 1,
                rows: Vec::new(),
            }
        }
        Self {
            cert: Certificate {
                stores: Stores {
                    expressions: store(),
                    levels: store(),
                    expression_arrays: store(),
                    level_arrays: store(),
                    axiom_sets: Vec::new(),
                },
                slots: store(),
                imports: Vec::new(),
                exports: Vec::new(),
                rules: Vec::new(),
                boundary: None,
            },
            premises: Vec::new(),
            elapsed: [Duration::ZERO; 2],
        }
    }
}

impl Requested<'_> {
    /// The derivation of unit `i`, or an empty one if it has to do without.
    pub fn derive(&self, recorder: &mut Recorder, i: usize, live: &AtomicUsize) -> Derived {
        if self.units.binary_search(&i).is_err() {
            return Derived::empty();
        }
        recorder
            .derive(i, self.max_rows, live)
            .unwrap_or_else(|failure| {
                let reason = recorder.classify(i, failure);
                self.unrecorded.lock().unwrap().insert(i, reason);
                Derived::empty()
            })
    }
}

impl Recorder {
    /// Record `units`, strictly increasing indices of [`Self::declarations`],
    /// in a graph with one root for every unit of the export. Its units and
    /// partitions are those of [`Self::export`], and so is the whole file if
    /// every unit is requested and has a derivation. A unit that is left out
    /// has no rows. The result tells why for the requested ones. `max_rows`
    /// limits the live rows of each unit.
    ///
    /// Errors of the output and of the encoding end the recording.
    pub fn export_requested(
        &self,
        path: &Path,
        units: &[usize],
        max_rows: Option<usize>,
        workers: usize,
    ) -> Result<BTreeMap<usize, Unrecorded>> {
        check_units(units, self.declarations().len())?;
        let requested = Requested {
            units,
            max_rows,
            unrecorded: Mutex::default(),
        };
        self.export_units(
            super::Output::New(path),
            super::Scope::Requested(&requested),
            workers,
            DEFAULT_PARTITION_SIZE,
            u64::MAX,
            parallel::jobs()?,
        )?;
        Ok(requested.unrecorded.into_inner().unwrap())
    }

    pub(super) fn derive(
        &mut self,
        i: usize,
        max_rows: Option<usize>,
        live: &AtomicUsize,
    ) -> Result<Derived, Failure> {
        let start = Instant::now();
        let cert = self
            .try_plan(&[i], max_rows, Some(live))
            .map_err(Failure::Recording)?;
        let recorded = Instant::now();
        let premises = observe_piece(&cert).map_err(Failure::Replay)?;
        Ok(Derived {
            cert,
            premises,
            elapsed: [recorded - start, recorded.elapsed()],
        })
    }

    fn classify(&mut self, i: usize, failure: Failure) -> Unrecorded {
        let error = match failure {
            Failure::Replay(error) => {
                return Unrecorded::Refused(format!("replay-reject: reference-check: {error:#}"))
            }
            Failure::Recording(failure) if failure.row_limit_hit => return Unrecorded::RowLimit,
            Failure::Recording(failure) => failure.error,
        };
        if let Err(native) = self.native(i, false) {
            let class = if self.native(i, true).is_ok() {
                "uncovered: theorem-unfolding"
            } else {
                "kernel-reject: native-rejection"
            };
            return Unrecorded::Refused(format!("{class}: {native}"));
        }
        if error.refusal().uncovered() {
            return Unrecorded::Refused(format!("uncovered: theorem-unfolding: {error}"));
        }
        Unrecorded::Failed(error.to_string())
    }
}
