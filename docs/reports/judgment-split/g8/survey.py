"""Plan the post-G7 over-budget recordings, in descending recorded row count."""
import argparse
import gzip
import json
import math
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
SCRATCH = ROOT / "target/g8/survey"
BINARY = ROOT / "target/g8/build/release/vlean-plan"
CENSUS = ROOT / "target/g7/census-final"
HERE = Path(__file__).resolve().parent


def population():
    with gzip.open(ROOT / "docs/reports/init-row-census/g7/units.ndjson.gz", "rt") as rows:
        units = [json.loads(line) for line in rows]
    return sorted((u for u in units if u["index"] not in (4411, 48690)
                   and u["recorder_class"] == "ok"
                   and (u["rule_rows"] > 250000 or u["estimated_k_mib"] > 10240)),
                  key=lambda u: (-u["rule_rows"], -u["padded_cells"], u["index"]))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--resume-dir", type=Path)
    parser.add_argument("--prior-seconds", type=int, default=0)
    parser.add_argument("--interrupted-unit", type=int)
    parser.add_argument("--prior-unit-seconds", type=int, default=0)
    args = parser.parse_args()
    if not (0 <= args.prior_seconds <= 2700 and 0 <= args.prior_unit_seconds <= 300):
        parser.error("prior times must be within the survey and unit caps")
    if not args.resume_dir and (args.prior_seconds or args.interrupted_unit or args.prior_unit_seconds):
        parser.error("prior work requires a fresh resume directory")
    start = time.monotonic() - args.prior_seconds
    scratch = args.resume_dir or SCRATCH
    scratch.mkdir(parents=True, exist_ok=False)
    results = [dict(index=u["index"], name=u["name"], kind=u["kind"], rows=u["rule_rows"],
                    cells=u["padded_cells"], status="not attempted") for u in population()]
    if args.resume_dir:
        saved = json.loads((HERE / "survey.json").read_bytes())
        assert [r["index"] for r in saved] == [r["index"] for r in results]
        results = saved
    def checkpoint():
        path = HERE / "survey.json"
        tmp = scratch / "survey-current.json"
        tmp.write_text(json.dumps(results, indent=2) + "\n")
        tmp.replace(path)
    checkpoint()
    for row in results:
        if row["status"] != "not attempted":
            continue
        i = row["index"]
        duration = min(300, math.floor(2700 - (time.monotonic() - start)))
        if i == args.interrupted_unit:
            duration = min(duration, 300 - args.prior_unit_seconds)
        if duration < 1:
            break
        certs = sorted(CENSUS.glob(f"pass*/certs/{i}.bin.zst"))
        if not certs:
            row.update(status="missing recording")
            checkpoint()
            continue
        tick = time.monotonic()
        # Pipe the decompressed certificate into the cutter. The same scope
        # bounds both programs and charges decompression to the unit deadline.
        command = ["systemd-run", "--scope", "-q", "-p", "MemoryMax=22G", "-p",
                   "MemorySwapMax=0", "-p", f"RuntimeMaxSec={duration}",
                   "env", "RAYON_NUM_THREADS=8", "bash", "-o", "pipefail", "-c",
                   'zstd -dc "$1" | "$2" cut-recorded - 150000 10240',
                   "survey", certs[-1], BINARY]
        log = scratch / f"{i}.log"
        with log.open("w") as err:
            job = subprocess.run(command, stderr=err, stdout=subprocess.PIPE)
        row["seconds"] = time.monotonic() - tick
        if i == args.interrupted_unit:
            row["previous_attempt_seconds_charged"] = args.prior_unit_seconds
        if job.returncode:
            row.update(status="no plan found", reason="deadline" if row["seconds"] >= duration
                       else log.read_text()[-1200:])
        else:
            data = json.loads(job.stdout)
            costs = [p["cost"] for p in data["pieces"]]
            cells = max(p["padded_cells"] for p in costs)
            row.update(status="plan found", pieces=len(costs), largest_rows=max(p["rows"] for p in costs),
                       largest_cells=cells, modeled_upper_mib=1700 + math.ceil(112*cells / 2**20))
        checkpoint()
        print(json.dumps(row), flush=True)


if __name__ == "__main__":
    main()
