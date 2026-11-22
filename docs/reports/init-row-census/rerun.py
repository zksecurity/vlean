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
    return {r["index"]: r for r in records(out / "scan/units.ndjson")}, code


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    deadline = time.monotonic() + 10800
    out = args.output.resolve()
    out.mkdir(parents=True)
    first, code = record(out / "pass1", UNITS, False, deadline)
    retries = {i for i, r in first.items() if r["class"] in {"resource-limit", "not-attempted"}}
    second = {}
    if retries and code == 0:
        second, _ = record(out / "pass2", retries, True, deadline)
    rows = first | second
    certs = {i: out / ("pass2" if i in second else "pass1") / "certs" / f"{i}.bin.zst"
             for i, r in rows.items() if r["class"] == "ok"}
    measured = set()
    cost_dir = out / "cost"
    cost_dir.mkdir()

    def size(indices, mib, threads):
        # Preserve every complete output line if the process hits a cap.
        pending = indices
        done = set()
        while pending and time.monotonic() < deadline:
            group = cost_dir / f"{pending[0]}"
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
            pending = [i for i in pending if i not in completed][1:]
        return done

    largest = sorted(certs, key=lambda i: -rows[i]["rule_rows"])
    big = [i for i in largest if rows[i]["rule_rows"] > 100000]
    small = [i for i in largest if rows[i]["rule_rows"] <= 100000]
    # Bound the sum of cost-worker scopes, including on worker failure.
    for start in range(0, len(big), 64):
        if time.monotonic() >= deadline:
            break
        measured.update(size(big[start:start+64], 18432, 12))
    with concurrent.futures.ThreadPoolExecutor(6) as pool:
        groups = [small[i:i+256] for i in range(0, len(small), 256)]
        for result in pool.map(lambda group: size(group, 3000, 2), groups):
            measured.update(result)
    remaining = dict(pass1=sorted(UNITS - first.keys()), pass2=sorted(retries - second.keys()),
                     trace_cost=sorted(certs.keys() - measured))
    (out / "remaining.json").write_text(json.dumps(remaining))
    print(json.dumps({k: len(v) for k, v in remaining.items()}))


if __name__ == "__main__":
    main()
