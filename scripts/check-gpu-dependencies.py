#!/usr/bin/env python3
"""Check the production dependency boundary without compiling CUDA."""

import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
CPU = {"vlean-plan", "vlean-prove", "vlean-cli"}
GPU = {"vlean-gpu-plan", "vlean-gpu-witness", "vlean-cuda-worker"}
CUDA = {"openvm-cuda-backend", "openvm-cuda-common"}


def check_cuda_features():
    workspace = json.loads(subprocess.check_output(
        ["cargo", "metadata", "--locked", "--format-version", "1", "--no-deps"], cwd=ROOT,
    ))
    for package in workspace["packages"]:
        for dep in package["dependencies"]:
            if not dep["name"].startswith("openvm-cuda-"):
                continue
            feature = "dep:" + (dep["rename"] or dep["name"])
            if (package["name"] != "vlean-cuda-worker" or not dep["optional"]
                    or feature not in package["features"].get("cuda", [])):
                raise SystemExit(f"{package['name']}: {dep['name']} must be gated by the worker's cuda feature")


def check(package, forbidden, *options):
    # Resolve each entry point separately. The planner tests deliberately depend
    # on the CPU witness, and CUDA features unify across a shared cargo invocation.
    tree = subprocess.check_output(
        ["cargo", "tree", "--locked", "--edges", "normal,build", "--prefix", "none",
         "--format", "{p}", "-p", package, *options],
        cwd=ROOT, text=True,
    )
    dependencies = {line.split()[0] for line in tree.splitlines() if line.strip()}
    if unexpected := sorted(dependencies & forbidden):
        raise SystemExit(f"{package} pulls in {', '.join(unexpected)}")


if __name__ == "__main__":
    check_cuda_features()
    check("vlean-cli", GPU | CUDA)
    check("vlean-gpu-plan", CPU | CUDA)
    check("vlean-cuda-worker", CPU | CUDA)
    check("vlean-cuda-worker", CPU, "--features", "cuda")
    check("vlean-cuda-worker", CPU, "--features", "cuda-recursion")
