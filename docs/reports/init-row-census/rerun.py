#!/usr/bin/env python3
"""Record all Init units, retry capped workers, then size their compressed certificates.

Build vlean-coverage with --features census-metrics and the census_cost example
in release mode. Give this script a new output directory on disk. All subprocess
scopes share one three-hour wall deadline. The two recording passes finish
before any trace generation starts.
"""
import argparse
import concurrent.futures
import json
import os
from pathlib import Path
import subprocess
import time

ROOT = Path(__file__).resolve().parents[3]
EXPORT = ROOT / "target/c3-native-init.ndjson"
UNITS = set(range(58547))


def records(path):
    if path.exists():
        with path.open() as f:
            for line in f:
                if line.endswith("\n"):
                    yield json.loads(line)


def scope(command, memory, deadline, log, *, delegated=False, env=None):
    seconds = int(deadline - time.monotonic())
    if seconds <= 0:
        return None
    args = ["systemd-run", "--scope", "-q", "-p", f"MemoryMax={memory}M",
            "-p", "MemorySwapMax=0", "-p", f"RuntimeMaxSec={seconds}"]
    if delegated:
        args.extend(["-p", "Delegate=memory"])
    with log.open("xb") as out, log.with_suffix(".err").open("xb") as err:
        return subprocess.run(args + command, cwd=ROOT, stdout=out, stderr=err,
                              env={**os.environ, **(env or {})}).returncode


def record(out, indices, second, deadline):
    out.mkdir()
    (out / "indices.json").write_text(json.dumps(sorted(indices)))
    mib, seconds, cap, jobs = (12288, 900, 1 << 28, 1) if second else (3072, 240, 1 << 21, 5)
    code = scope(["python3", "scripts/coverage.py", EXPORT, out / "scan",
                  "--indices", out / "indices.json", "--keep", out / "certs",
                  "--private-mib", str(mib), "--max-rows", str(cap),
                  "--seconds", str(seconds), "--jobs", str(jobs),
                  "--working-set-mib", "18432", "--delegated-memory", "--unit-peak"],
                 18432, deadline, out / "coverage.log", delegated=True,
                 env={"VLEAN_CENSUS_COMPRESS": "1"})
    results = {}
    for r in records(out / "scan/units.ndjson"):
        i = r["index"]
        if r["class"] == "ok":
            assert r["rule_counts"] and "port_counts" in r and "replayed_dependencies" in r
        results[i] = dict(folder=out.name, rule_rows=r["rule_rows"], classification=r["class"])
    return results, code


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--until", type=int, help="original Unix wall deadline if restarting a census")
    args = parser.parse_args()
    subprocess.run([os.environ.get("VLEAN_COVERAGE_BINARY", ROOT / "target/release/vlean-coverage"),
                    "--census-metrics"], check=True)
    seconds = 10800 if args.until is None else max(0, min(10800, args.until - time.time()))
    deadline = time.monotonic() + seconds
    out = args.output.resolve()
    out.mkdir(parents=True)
    first, code = record(out / "pass1", UNITS, False, deadline)
    if code and time.monotonic() < deadline and (missing := UNITS - first.keys()):
        recovered, _ = record(out / "pass1-resume", missing, False, deadline)
        first.update(recovered)
    retries = (UNITS - first.keys()) | {i for i, r in first.items()
                                        if r["classification"] in {"resource-limit", "not-attempted"}}
    second = {}
    if retries and time.monotonic() < deadline:
        second, _ = record(out / "pass2", retries, True, deadline)
    rows = first | second
    certs = {i: out / r["folder"] / "certs" / f"{i}.bin.zst"
             for i, r in rows.items() if r["classification"] == "ok"}
    measured = set()
    failures = {}
    cost_dir = out / "cost"
    cost_dir.mkdir()

    def size(indices, mib, threads):
        # Preserve every complete output line if the process hits a cap.
        pending = indices
        done = set()
        while pending and time.monotonic() < deadline:
            group = cost_dir / f"{mib}-{pending[0]}"
            group.with_suffix(".list").write_text("".join(f"{certs[i]}\n" for i in pending))
            code = scope([ROOT / "target/release/examples/census_cost", group.with_suffix(".list")],
                         mib, deadline, group.with_suffix(".ndjson"),
                         env={"RAYON_NUM_THREADS": str(threads)})
            completed = {int(Path(r["cert"]).name.split(".")[0])
                         for r in records(group.with_suffix(".ndjson")) if "cert" in r}
            done.update(completed)
            if code == 0:
                assert completed == set(pending)
                break
            # A sequential cost worker failed at the first unfinished certificate.
            pending = [i for i in pending if i not in completed]
            if pending and time.monotonic() < deadline - 2:
                failures[pending[0]] = {"log": group.with_suffix(".err").name, "exit": code, "mib": mib}
            pending = pending[1:]
        return done

    largest = sorted(certs, key=lambda i: -rows[i]["rule_rows"])
    def size_tier(indices, jobs, limit, threads, batch_size):
        with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
            groups = [indices[i:i+batch_size] for i in range(0,len(indices),batch_size)]
            for result in pool.map(lambda group: size(group, limit, threads), groups):
                measured.update(result)

    giants = [i for i in largest if rows[i]["rule_rows"] > 500000]
    medium = [i for i in largest if 100000 < rows[i]["rule_rows"] <= 500000]
    small = [i for i in largest if rows[i]["rule_rows"] <= 100000]
    # Each tier joins all cost workers before starting the next one. The
    # sum of simultaneous worker limits never exceeds 18 GiB.
    size_tier(giants, 1, 18432, 12, 32)
    size_tier(medium, 3, 6100, 4, 64)
    size_tier(small, 6, 3000, 2, 256)
    size_tier([i for i in medium+small if i not in measured], 1, 18432, 12, 32)
    (out / "trace-failures.json").write_text(json.dumps(
        {i: failures[i] for i in sorted(failures.keys() - measured)}, indent=2))
    remaining = dict(pass1=sorted(UNITS - first.keys()), pass2=sorted(retries - second.keys()),
                     trace_cost=sorted(certs.keys() - measured))
    (out / "remaining.json").write_text(json.dumps(remaining))
    print(json.dumps({k: len(v) for k, v in remaining.items()}))


if __name__ == "__main__":
    main()
