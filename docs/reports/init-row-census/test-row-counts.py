#!/usr/bin/env python3
"""Record the G7 regression cases, or check an existing coverage.py scan.

The coverage worker performs reference replay and compares the certificate's
public boundary with the pinned importer before returning the 'ok' class.
"""
import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]

EXPECTED = dict(tuple(map(int, line.split())) for line in
                Path(__file__).with_name("g7").joinpath("row-pins.tsv").read_text().splitlines())
EXPORT = "93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba"


def check(scan):
    summary = json.loads((scan / "summary.json").read_text())
    assert summary["input_sha256"] == EXPORT
    measured = {}
    with (scan / "units.ndjson").open() as src:
        for row in map(json.loads, src):
            i = row["index"]
            if i in EXPECTED:
                assert row["class"] == "ok", (i, row)
                assert i not in measured
                measured[i] = row["rule_rows"]
    assert measured == EXPECTED, (measured, EXPECTED)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="an existing scan, or a new directory with --record")
    parser.add_argument("--record", action="store_true", help="re-record and replay all pinned cases")
    args = parser.parse_args()
    scan = args.directory.resolve()
    if args.record:
        scan.mkdir(parents=True)
        indices = scan / "indices.json"
        indices.write_text(json.dumps(sorted(EXPECTED)))
        scan = scan / "scan"
        subprocess.run(["systemd-run", "--scope", "-q", "-p", "MemoryMax=4100M",
                        "-p", "MemorySwapMax=0", "-p", "RuntimeMaxSec=900", "-p", "Delegate=memory",
                        "python3", "scripts/coverage.py", "target/c3-native-init.ndjson", str(scan),
                        "--indices", str(indices), "--jobs", "1", "--seconds", "240",
                        "--max-rows", "2097152", "--private-mib", "3072", "--delegated-memory"],
                       cwd=ROOT, check=True)
    check(scan)
