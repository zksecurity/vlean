use eyre::Result;
use serde::{Deserialize, Serialize};
use std::{
    fs,
    path::{Path, PathBuf},
};

pub(super) const LEASE_ENV: &str = "VLEAN_PLANNING_LEASE";
pub(super) const MAX_ENV: &str = "VLEAN_PLANNING_MAX_MIB";
pub(crate) const COORDINATOR_MIB: u64 = 1536;

#[derive(Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) enum LeaseState {
    Granted,
    Shrinking,
    Fixed,
}

#[derive(Clone, Copy, Serialize, Deserialize)]
pub(crate) struct Lease {
    pub(crate) generation: u64,
    pub(crate) mib: u64,
    pub(crate) state: LeaseState,
}

pub(crate) struct RecorderMemory {
    file: PathBuf,
    pub(crate) max_mib: u64,
    pub(crate) lease: Lease,
    acknowledged: Option<(u64, bool)>,
    requested: Option<u64>,
}

impl Lease {
    pub(super) fn write(self, file: &Path) -> Result<()> {
        super::publish(file, |w| Ok(serde_json::to_writer(w, &self)?))
    }

    fn ready(self, reserved_mib: u64, acknowledged: Option<(u64, bool)>) -> Option<(u64, bool)> {
        let quiescent = reserved_mib == 0;
        let state = (self.generation, quiescent);
        // New recorders stay parked until the scheduler reads back the new
        // hard cap. Allow the handoff while bounded work keeps running.
        let protected = reserved_mib + reserved_mib.div_ceil(4) + COORDINATOR_MIB;
        (self.state == LeaseState::Shrinking
            && (quiescent || protected <= self.mib)
            && acknowledged != Some(state))
        .then_some(state)
    }
}

impl RecorderMemory {
    pub(crate) fn open() -> Result<Option<Self>> {
        let Some(file) = std::env::var_os(LEASE_ENV).map(PathBuf::from) else {
            return Ok(None);
        };
        let max_mib = std::env::var(MAX_ENV)?.parse()?;
        let lease = serde_json::from_slice(&fs::read(&file)?)?;
        println!(
            "{}",
            serde_json::json!({"event": "plan_scope", "directory": super::scope_directory()?})
        );
        Ok(Some(Self {
            file,
            max_mib,
            lease,
            acknowledged: None,
            requested: None,
        }))
    }

    pub(crate) fn update(&mut self, reserved_mib: u64) -> Result<()> {
        let lease: Lease = serde_json::from_slice(&fs::read(&self.file)?)?;
        eyre::ensure!(
            lease.generation >= self.lease.generation,
            "planning lease went backwards"
        );
        let changed = lease.generation != self.lease.generation;
        self.lease = lease;
        if let Some((generation, quiescent)) = lease.ready(reserved_mib, self.acknowledged) {
            self.acknowledged = Some((generation, quiescent));
            println!(
                "{}",
                serde_json::json!({"event": "plan_lease_ready", "generation": generation, "quiescent": quiescent})
            );
        }
        if changed && lease.state == LeaseState::Granted {
            if let Some(mib) = self.requested.filter(|&mib| mib > lease.mib) {
                Self::announce_need(mib);
            }
        }
        Ok(())
    }

    pub(crate) fn request(&mut self, mib: u64) {
        if self.requested.is_none_or(|prior| prior < mib) {
            self.requested = Some(mib);
            Self::announce_need(mib);
        }
    }

    fn announce_need(mib: u64) {
        println!(
            "{}",
            serde_json::json!({"event": "plan_lease_need", "mib": mib})
        );
    }

    pub(crate) fn release(&mut self) {
        if let Some(mib) = self.requested.take() {
            println!(
                "{}",
                serde_json::json!({"event": "plan_lease_release", "mib": mib})
            );
        }
    }

    pub(crate) fn wait_for_grant(&mut self, mib: u64, reserved_mib: u64) -> Result<bool> {
        self.request(mib);
        loop {
            self.update(reserved_mib)?;
            match self.lease.state {
                LeaseState::Fixed => return Ok(self.lease.mib >= mib),
                LeaseState::Granted if self.lease.mib >= mib => return Ok(true),
                _ => std::thread::sleep(std::time::Duration::from_millis(100)),
            }
        }
    }
}

pub(super) fn group_memory(path: &Path, idle: bool) -> Result<(u64, u64)> {
    let bytes = |name| -> Result<u64> { Ok(fs::read_to_string(path.join(name))?.trim().parse()?) };
    let stat = fs::read_to_string(path.join("memory.stat"))?;
    let field = |key| -> u64 {
        stat.lines()
            .filter_map(|line| line.split_once(' '))
            .find_map(|(name, value)| (name == key).then(|| value.parse().ok()).flatten())
            .unwrap_or(0)
    };
    let inactive = field("inactive_file");
    // When returning an exclusive grant after all recorders stop, clean
    // file pages can be reclaimed even if the kernel still lists them active.
    let reclaimable = if idle {
        field("file")
            .saturating_sub(field("shmem"))
            .saturating_sub(field("file_dirty"))
            .saturating_sub(field("file_writeback"))
            .max(inactive)
    } else {
        inactive
    };
    Ok((
        bytes("memory.max")? >> 20,
        bytes("memory.current")?
            .saturating_sub(reclaimable)
            .div_ceil(1 << 20),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_shrink_accepts_bounded_recording_and_reports_when_idle() {
        let lease = Lease {
            generation: 3,
            mib: 8192,
            state: LeaseState::Shrinking,
        };
        assert_eq!(lease.ready(6000, None), None);
        assert_eq!(lease.ready(4000, None), Some((3, false)));
        assert_eq!(lease.ready(3000, Some((3, false))), None);
        assert_eq!(lease.ready(0, Some((3, false))), Some((3, true)));
        assert_eq!(lease.ready(0, Some((3, true))), None);
        let granted = Lease {
            state: LeaseState::Granted,
            ..lease
        };
        assert_eq!(granted.ready(0, None), None);
    }
}
