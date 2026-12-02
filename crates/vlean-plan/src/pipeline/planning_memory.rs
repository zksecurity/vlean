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
    acknowledged: Option<u64>,
    requested: Option<u64>,
}

impl Lease {
    pub(super) fn write(self, file: &Path) -> Result<()> {
        super::publish(file, |w| Ok(serde_json::to_writer(w, &self)?))
    }

    fn idle_generation(self, in_flight: usize, acknowledged: Option<u64>) -> Option<u64> {
        (self.state == LeaseState::Shrinking
            && in_flight == 0
            && acknowledged != Some(self.generation))
        .then_some(self.generation)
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

    pub(crate) fn update(&mut self, in_flight: usize) -> Result<()> {
        let lease: Lease = serde_json::from_slice(&fs::read(&self.file)?)?;
        eyre::ensure!(
            lease.generation >= self.lease.generation,
            "planning lease went backwards"
        );
        let changed = lease.generation != self.lease.generation;
        self.lease = lease;
        if let Some(generation) = lease.idle_generation(in_flight, self.acknowledged) {
            self.acknowledged = Some(generation);
            println!(
                "{}",
                serde_json::json!({"event": "plan_lease_idle", "generation": generation})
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

    pub(crate) fn wait_for_grant(&mut self, mib: u64, in_flight: usize) -> Result<bool> {
        self.request(mib);
        loop {
            self.update(in_flight)?;
            match self.lease.state {
                LeaseState::Fixed => return Ok(self.lease.mib >= mib),
                LeaseState::Granted if self.lease.mib >= mib => return Ok(true),
                _ => std::thread::sleep(std::time::Duration::from_millis(100)),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_shrink_is_acknowledged_once_after_its_recorders_drain() {
        let lease = Lease {
            generation: 3,
            mib: 8192,
            state: LeaseState::Shrinking,
        };
        assert_eq!(lease.idle_generation(2, Some(1)), None);
        assert_eq!(lease.idle_generation(0, Some(1)), Some(3));
        assert_eq!(lease.idle_generation(0, Some(3)), None);
        let granted = Lease {
            state: LeaseState::Granted,
            ..lease
        };
        assert_eq!(granted.idle_generation(0, Some(1)), None);
    }
}

pub(super) fn group_memory(path: &Path) -> Result<(u64, u64)> {
    let bytes = |name| -> Result<u64> { Ok(fs::read_to_string(path.join(name))?.trim().parse()?) };
    let inactive = fs::read_to_string(path.join("memory.stat"))?
        .lines()
        .find_map(|line| line.strip_prefix("inactive_file "))
        .and_then(|n| n.parse().ok())
        .unwrap_or(0);
    Ok((
        bytes("memory.max")? >> 20,
        bytes("memory.current")?
            .saturating_sub(inactive)
            .div_ceil(1 << 20),
    ))
}
