#!/usr/bin/env python3
"""Check the verifier source and shared CPU key-generation code against the release."""

import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
RELEASE = (
    "git+https://github.com/openvm-org/stark-backend.git?tag=v2.1.0"
    "#a6b4761ad9a098f3a166740d22ad60b96400cd65"
)
LOCAL = ROOT / "third_party" / "openvm-cpu-backend"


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

    def package(name, source):
        matches = [p for p in packages if p["name"] == name]
        if len(matches) != 1 or matches[0]["source"] != source:
            raise SystemExit(f"unexpected Cargo resolution for {name}")
        return Path(matches[0]["manifest_path"]).parent

    package("openvm-stark-sdk", RELEASE)
    backend = package("openvm-stark-backend", RELEASE)
    if package("openvm-cpu-backend", None) != LOCAL:
        raise SystemExit("expected the workspace CPU prover")

    # The Git checkout containing the verifier also has the CPU release.
    upstream = backend.parent / "cpu-backend"
    for name in ("backend", "device", "merkle", "pcs_data", "stacked_reduction", "two_adic"):
        path = Path("src") / f"{name}.rs"
        if (LOCAL / path).read_bytes() != (upstream / path).read_bytes():
            raise SystemExit(f"{path} differs from the CPU release")


if __name__ == "__main__":
    main()
