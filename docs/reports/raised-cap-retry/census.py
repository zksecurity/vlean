#!/usr/bin/env python3
"""Run certstat over kept certificates. usage: census.py SELECTION.json OUT.ndjson
SELECTION: {"dir": DIR, "units": [index...], "groups": {name: [index...]}} with certificates in DIR (default target/s3/certs)."""
import json, subprocess, sys
sel = json.load(open(sys.argv[1]))
C = lambda i: f"{sel.get("dir", "target/s3/certs")}/{i}.bin"
args = [C(i) for i in sel.get("units", [])]
for name, g in sel.get("groups", {}).items():
    args += ["--group", ",".join(C(i) for i in g)]
out = subprocess.run(["target/s3/certstat-build/release/certstat", *args], capture_output=True, text=True, check=True).stdout
open(sys.argv[2], "w").write(out)
