#!/usr/bin/env python3
"""Check that the CPU prover, verifier and SDK all resolve to the pinned release."""

import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
RELEASE = (
    "git+https://github.com/openvm-org/stark-backend.git?tag=v2.1.0"
    "#a6b4761ad9a098f3a166740d22ad60b96400cd65"
)


def main():
    host = next(
        line.split()[1]
        for line in subprocess.check_output(["rustc", "-vV"], text=True).splitlines()
        if line.startswith("host:")
    )
    packages = json.loads(subprocess.check_output(
        ["cargo", "metadata", "--locked", "--format-version", "1", "--filter-platform", host],
        cwd=ROOT,
    ))["packages"]

    for name in ("openvm-stark-backend", "openvm-stark-sdk", "openvm-cpu-backend"):
        sources = [p["source"] for p in packages if p["name"] == name]
        if sources != [RELEASE]:
            raise SystemExit(f"unexpected Cargo resolution for {name}: {sources}")


if __name__ == "__main__":
    main()
