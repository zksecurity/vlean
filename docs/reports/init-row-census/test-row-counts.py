#!/usr/bin/env python3
"""Check a fresh coverage.py scan containing the G7 projection regression cases.

The coverage worker performs reference replay and compares the certificate's
public boundary with the pinned importer before returning the 'ok' class.
"""
import json
from pathlib import Path
import sys

EXPECTED = {210: 4196, 2715: 11458, 3657: 55702, 3679: 76950, 4055: 2399, 22756: 204256}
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
    check(Path(sys.argv[1]))
