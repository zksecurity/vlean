"""Check CUDA proofs through an independent CPU publication and strict verification."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RELEASE = ROOT / "target/release"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def proof_hashes(work, batches):
    hashes = {}
    for batch in batches:
        path = work / "kernel" / (batch["key"] + ".proof")
        require(path.is_file() and not path.is_symlink(), f"Missing proof {path}")
        with path.open("rb") as stream:
            hashes[path.name] = hashlib.file_digest(stream, "sha256").hexdigest()
    return hashes


def check(args, directory):
    # The worker may also be a launcher that sends the frozen inputs to a GPU host
    # and returns just the proof files. Keep the CLI and the export local.
    work = directory / "work"
    registry = directory / "input.vreg"
    publication = directory / "result.vlean"
    claim = directory / "result.vclaim"
    subprocess.run([args.recorder, args.export, registry, "4",
                    "--partition-size", args.partition_size], check=True)
    inputs = [args.export, "--registry", registry, "--work-dir", work, "--json",
              "--rows", str(args.rows), "--memory-mib", str(args.memory_mib)]
    with (directory / "plan.log").open("w") as log:
        plan = json.loads(subprocess.check_output([args.cli, "plan", *inputs], stderr=log))
    require(plan["covered"] and not plan["skipped"] and not plan["excluded"],
            "Expected complete coverage")
    batches = json.loads((work / "plan.json").read_text())["batches"]
    require(batches and not list((work / "kernel").glob("*.proof")),
            "Expected a new plan without proofs")
    subprocess.run([args.worker, work], check=True)
    before = proof_hashes(work, batches)

    log = directory / "prove.log"
    with log.open("w") as stream:
        result = json.loads(subprocess.check_output(
            [args.cli, "prove", *inputs, "-o", publication], stderr=stream,
        ))
    for key in ("before", "after", "covered", "skipped", "excluded", "batches"):
        require(result[key] == plan[key], f"Publication differs from the plan in {key}")
    require(proof_hashes(work, batches) == before, "CPU resume replaced a CUDA proof")
    reused = set()
    for line in log.read_text().splitlines():
        require("rebuilding " not in line, f"Unexpected proof rebuild: {line}")
        if line.startswith("{"):
            event = json.loads(line)
            if event.get("event") == "job" and event.get("stage") == "kernel":
                require(event["success"] and event["created"] is False,
                        f"Expected a reused kernel proof: {event}")
                reused.add(event["index"])
    require(reused == set(range(len(batches))), "Missing kernel verification events")

    address = subprocess.check_output(
        [args.cli, "hash", args.name, "--export", args.export], text=True,
    ).strip()
    subprocess.run([args.cli, "open", publication, args.name, "-o", claim], check=True)
    verify = [args.cli, "verify", claim, "--strict-publication", publication,
              "--export", args.export, "--no-axioms", "--json", "--address"]
    verdict = json.loads(subprocess.check_output([*verify, address]))
    require(verdict["result"] == "accepted" and not verdict["conditional"]
            and verdict["after"] == plan["after"], "Unexpected verification result")
    wrong = subprocess.run([*verify, "0" * 64], capture_output=True)
    require(wrong.returncode == 1 and json.loads(wrong.stdout)["result"] == "rejected",
            "Wrong address was not rejected by the verifier")
    print(f'Verified {len(reused)} reused kernel proofs, {len(plan["covered"])} units, '
          f'root {plan["after"]}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, default=RELEASE / "vlean",
                        help="CPU-only CLI used for planning, publication and verification")
    parser.add_argument("--recorder", type=Path, default=RELEASE / "vlean-record")
    parser.add_argument("--worker", type=Path, default=RELEASE / "vlean-cuda-worker")
    parser.add_argument("--export", type=Path, default=ROOT / "tests/lean/PhaseA.ndjson")
    parser.add_argument("--name", default="polyId", help="An axiom-free declaration to open")
    parser.add_argument("--partition-size", default="all",
                        help="Registry partition size, default all for the small fixture")
    parser.add_argument("--rows", type=int, default=1 << 24,
                        help="K row ceiling, default to the live recording ceiling so memory governs packing")
    parser.add_argument("--memory-mib", type=int, default=10240,
                        help="Host memory budget per K for both planning and publication")
    parser.add_argument("--output", type=Path, help="Keep results in this new directory")
    args = parser.parse_args()
    if args.output:
        args.output.mkdir()
        check(args, args.output.resolve())
    else:
        with tempfile.TemporaryDirectory() as temp:
            check(args, Path(temp))


if __name__ == "__main__":
    main()
