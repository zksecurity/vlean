"""Time one fresh process from spawn through exit under its caller's cgroup."""
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

exe, cert, cells, output, unit, repetition = sys.argv[1:]
env = os.environ.copy()
# Record input identity before timing. Each run has a warm certificate file.
with open(cert, "rb") as f:
    digest = hashlib.file_digest(f, "sha256").hexdigest()
if unit in ("3679", "3949"):
    historical = json.loads(Path("docs/reports/init-row-census/g7/proofs.json").read_bytes())
    assert digest == historical[unit]["cert_sha256"]
def cpu_ticks():
    # user, nice, system, idle, iowait, irq, softirq and steal.
    ticks = list(map(int, Path("/proc/stat").read_text().splitlines()[0].split()[1:9]))
    return sum(ticks), ticks[3]

for _ in range(30):
    total, idle = cpu_ticks()
    time.sleep(1)
    total_after, idle_after = cpu_ticks()
    idle_fraction = (idle_after - idle) / (total_after - total)
    if idle_fraction >= 0.95:
        break
else:
    sys.exit("host did not become idle")
start = time.monotonic()
env["VLEAN_K_LAUNCH_NS"] = str(time.time_ns())
job = subprocess.run([exe, cert, cells], env=env, stdout=subprocess.PIPE, check=True)
elapsed = time.monotonic() - start
data = json.loads(job.stdout)
assert data["verified"] and data["padded_cells"] == int(cells)
data.update(unit=int(unit), repetition=int(repetition), cert_sha256=digest, wall_seconds=elapsed,
            idle_fraction_before=idle_fraction, peak_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
Path(output).write_text(json.dumps(data, separators=(",", ":")) + "\n")
print(f"unit {unit} repetition {repetition}: {elapsed:.3f}s wall, {data['prove_seconds']:.3f}s prover", flush=True)
