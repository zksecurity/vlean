use eyre::{eyre, Result};
use std::{fs, path::Path};

/// Memory available to this process on Linux, in MiB. Account for the
/// working set and memory limit of each enclosing cgroup v2 scope.
/// This is a snapshot for scheduling, not a reservation.
pub fn memory_headroom_mib() -> Result<u64> {
    let meminfo = fs::read_to_string("/proc/meminfo")?;
    let available = meminfo
        .lines()
        .find_map(|line| line.strip_prefix("MemAvailable:"))
        .and_then(|value| value.trim().strip_suffix(" kB"))
        .ok_or_else(|| eyre!("missing host MemAvailable"))?
        .parse::<u64>()?;
    let mut available_mib = available / 1024;
    // A systemd scope can impose a smaller limit than the host's memory.
    if let Ok(cgroups) = fs::read_to_string("/proc/self/cgroup") {
        if let Some(group) = cgroups.lines().find_map(|line| line.strip_prefix("0::/")) {
            let group = Path::new("/sys/fs/cgroup").join(group);
            for ancestor in group
                .ancestors()
                .take_while(|p| p.starts_with("/sys/fs/cgroup"))
            {
                let read = |name| {
                    fs::read_to_string(ancestor.join(name))
                        .ok()?
                        .trim()
                        .parse::<u64>()
                        .ok()
                };
                if let (Some(max), Some(current)) = (read("memory.max"), read("memory.current")) {
                    // The cgroup includes cached file pages it can reclaim as
                    // workers fault in anonymous pages.
                    let inactive_file = fs::read_to_string(ancestor.join("memory.stat"))
                        .ok()
                        .and_then(|stats| {
                            stats.lines().find_map(|line| {
                                line.strip_prefix("inactive_file ")?.parse::<u64>().ok()
                            })
                        })
                        .unwrap_or(0);
                    let working_set = current.saturating_sub(inactive_file);
                    available_mib = available_mib.min(max.saturating_sub(working_set) >> 20);
                }
            }
        }
    }
    Ok(available_mib)
}
