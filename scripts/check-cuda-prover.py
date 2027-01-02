"""Prove a DAG on CUDA, check reuse and verify the publication with a CPU-only CLI."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RELEASE = ROOT / "target/release"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def proof_hashes(work, expected):
    hashes = {}
    for path in expected.values():
        require(path.is_file() and not path.is_symlink(), f"Missing proof {path}")
        with path.open("rb") as stream:
            hashes[path] = hashlib.file_digest(stream, "sha256").hexdigest()
    return hashes


def check(args, directory):
    work = directory / "work"
    registry = directory / "input.vreg"
    publication = directory / "result.vlean"
    streamed = directory / "streamed.vlean"
    claim = directory / "result.vclaim"
    subprocess.run([args.recorder, args.export, registry, "4",
                    "--partition-size", args.partition_size], check=True)
    env = os.environ.copy()
    if args.early_publication:
        env["VLEAN_GPU_EARLY_PUBLICATION"] = "1"
    if args.stream_links:
        env["VLEAN_GPU_STREAM_LINKS"] = "1"
    if args.devices:
        env.update(VLEAN_GPU_DIRECT="1", VLEAN_GPU_FAST_PLAN="1", VLEAN_GPU_DEVICES=str(args.devices))
    team = "VLEAN_GPU_DEVICES" in env
    if args.check_traces:
        env["VLEAN_GPU_EXPAND"] = "1"
        env["VLEAN_CHECK_DEVICE_TRACE"] = "1"
    if args.stream:
        with (directory / "prove.log").open("w") as log:
            subprocess.run([args.worker, work, "--stream", registry, args.export,
                            str(args.device_mib), str(args.host_mib),
                            *(["--no-certificates"] if args.no_certificates else []),
                            "--publish", streamed],
                           check=True, stdout=log, env=env)
    else:
        subprocess.run([args.planner, "plan", "--registry", registry, "--export", args.export,
                        "--output", work, "--device-mib", str(args.device_mib),
                        "--host-mib", str(args.host_mib)], check=True)
    if args.no_certificates:
        require(not any((work / "certificates").iterdir()), "Unexpected saved certificate")
    plan = json.loads((work / "plan.json").read_text())
    expected = {("kernel", i): work / "kernel" / (b["key"] + ".proof")
                for i, b in enumerate(plan["batches"])}
    for i, node in enumerate(plan["nodes"]):
        batch = node["batch"]
        if batch is None:
            expected["join", i] = work / "joins" / f"{i}.proof"
        else:
            expected["link", batch] = work / "links" / f"{batch}.proof"
    if not args.stream:
        require(expected and not any(p.exists() for p in expected.values()),
                "Expected an unproved GPU plan")

    openings = []
    for fresh, name in [(True, "prove"), (False, "resume")]:
        log = directory / f"{name}.log"
        if not (args.stream and fresh):
            with log.open("w") as stream:
                subprocess.run([args.worker, work, "--recursive"], check=True, stdout=stream, env=env)
        seen = set()
        created = set()
        checked = []
        proved = []
        waits = []
        early_links = []
        dispatched = {}
        teams = []
        for line in log.read_text().splitlines():
            if not line.startswith("{"):
                continue
            event = json.loads(line)
            if event.get("event") == "stream_proofs":
                waits.append(event)
            if event.get("event") == "early_publication":
                openings.append(event["declarations"])
            if event.get("event") == "device_witness" and event["checked"]:
                checked.append(event["index"])
            if event.get("event") == "device_team":
                teams.append(event)
            if event.get("event") == "device_job":
                index = event["index"]
                require(team and fresh and index not in dispatched and ("kernel", index) in seen,
                        f"Unexpected device job {event}")
                dispatched[index] = event["device"]
            if event.get("event") == "stream_link":
                index = event["index"]
                require(args.stream and fresh and env.get("VLEAN_GPU_STREAM_LINKS") == "1"
                        and event["success"] and event["created"] and ("kernel", index) in seen
                        and (team or index == len(early_links)) and index not in early_links
                        and ("link", index) not in seen,
                        f"Unexpected early Link {event}")
                early_links.append(index)
                created.add(expected["link", index])
            if event.get("event") != "job":
                continue
            key = event["stage"], event["index"]
            require(key in expected and key not in seen and event["success"],
                    f"Unexpected proof event {event}")
            path = expected[key]
            require(event["created"] == (fresh and path not in created),
                    f"Unexpected proof reuse or replacement {event}")
            if key[0] == "kernel" and event["created"]:
                proved.append(key[1])
            seen.add(key)
            created.add(path)
        if fresh and args.stream and team:
            require(len(teams) == 1 and len(teams[0]["devices"]) == int(env["VLEAN_GPU_DEVICES"])
                    and teams[0]["batches"] == len(plan["batches"])
                    and set(dispatched) == set(range(len(plan["batches"])))
                    and set(dispatched.values()) <= set(teams[0]["devices"]),
                    "Expected one device assignment per batch")
            if env.get("VLEAN_GPU_STREAM_LINKS") == "1":
                require(set(early_links) == set(dispatched), "Missing device Links")
        elif fresh and args.stream:
            require(len(waits) == 1, "Missing or duplicate stream timing")
            timings = waits[0]
            require(timings["proved"] == len(proved)
                    and timings.get("early_links", 0) == len(early_links)
                    and timings.get("early_link_seconds", 0) >= 0
                    and timings["proved"] + timings["reused"] == len(plan["batches"])
                    and timings["first_batch_seconds"] >= 0
                    and timings["seal_wait_seconds"] >= 0
                    and 0 <= timings["longest_gap_seconds"] <= timings["between_batches_seconds"],
                    f"Inconsistent stream timing {timings}")
        if args.check_traces:
            require(sorted(checked) == sorted(proved),
                    f"Checked device witnesses {checked} differ from new kernel proofs {proved}")
        require(seen == expected.keys(), f"Missing jobs in {log}")
        if fresh:
            before = proof_hashes(work, expected)
        else:
            require(proof_hashes(work, expected) == before, "Resume replaced a proof")

    if args.check_repair:
        damaged = expected["kernel", 0]
        damaged.write_bytes(b"damaged")
        log = directory / "repair.log"
        with log.open("w") as stream:
            subprocess.run([args.worker, work, "--recursive"], check=True, stdout=stream, env=env)
        events = [json.loads(line) for line in log.read_text().splitlines() if line.startswith("{")]
        rejected = [e for e in events if e["event"] == "invalid_proof"]
        require(len(rejected) == 1 and Path(rejected[0]["preserved"]).read_bytes() == b"damaged",
                "Rejected proof was not preserved")
        rebuilt = [(e["stage"], e["index"]) for e in events if e["event"] == "job" and e["created"]]
        require(rebuilt == [("kernel", 0)], f"Unexpected repair jobs {rebuilt}")
        require(all(p == damaged or digest == before[p]
                    for p, digest in proof_hashes(work, expected).items()), "Another proof changed")

    output = subprocess.check_output([args.planner, "publish", "--plan", work, "--export",
                                      args.export, "--output", publication], text=True)
    published = json.loads(output.splitlines()[-1])
    if args.stream:
        if env.get("VLEAN_GPU_EARLY_PUBLICATION") == "1":
            require(openings == [published["declarations"]],
                    "Expected one early publication covering every declaration")
        require(streamed.read_bytes() == publication.read_bytes(),
                "The streamed and standalone publications differ")
    address = subprocess.check_output(
        [args.cli, "hash", args.name, "--export", args.export], text=True,
    ).strip()
    subprocess.run([args.cli, "open", publication, args.name, "-o", claim], check=True)
    verify = [args.cli, "verify", claim, "--strict-publication", publication,
              "--export", args.export, "--no-axioms", "--json", "--address"]
    verdict = json.loads(subprocess.check_output([*verify, address]))
    require(verdict["result"] == "accepted" and not verdict["conditional"]
            and verdict["after"] == published["root"], "Unexpected verification result")
    wrong = subprocess.run([*verify, address[:-64] + "0" * 64], capture_output=True)
    require(wrong.returncode == 1 and json.loads(wrong.stdout)["result"] == "rejected",
            "Wrong address was not rejected by the verifier")
    print(f'Verified {len(before)} reused GPU proofs, {published["declarations"]} declarations, '
          f'root {published["root"]}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, default=RELEASE / "vlean",
                        help="Independent CPU-only CLI used for strict verification")
    parser.add_argument("--recorder", type=Path, default=RELEASE / "vlean-record")
    parser.add_argument("--planner", type=Path, default=RELEASE / "vlean-gpu-plan")
    parser.add_argument("--worker", type=Path, default=RELEASE / "vlean-cuda-worker")
    parser.add_argument("--export", type=Path, default=ROOT / "tests/lean/PhaseA.ndjson")
    parser.add_argument("--name", default="polyId", help="An axiom-free declaration to open")
    parser.add_argument("--partition-size", default="3",
                        help="Default exercises recursive joins on PhaseA. Use all for one partition.")
    parser.add_argument("--device-mib", type=int, default=29696)
    parser.add_argument("--host-mib", type=int, default=46080)
    parser.add_argument("--stream", action="store_true",
                        help="Pass certificates to the prover while planning, then resume offline")
    parser.add_argument("--early-publication", action="store_true",
                        help="Resolve openings during kernel proving and compare to offline publication")
    parser.add_argument("--devices", type=int,
                        help="Dispatch direct witnesses to this many GPUs (requires --stream)")
    parser.add_argument("--stream-links", action="store_true",
                        help="Use idle kernel time for Links and check their reuse after sealing")
    parser.add_argument("--no-certificates", action="store_true",
                        help="Stream without storing certificates and test proof-only resume")
    parser.add_argument("--check-traces", action="store_true",
                        help="Compare every device K table to the host cell by cell")
    parser.add_argument("--check-repair", action="store_true",
                        help="Damage one proof in the fresh test directory and check recovery")
    parser.add_argument("--output", type=Path, help="Keep results in this new directory")
    args = parser.parse_args()
    if args.devices is not None:
        if not args.stream or args.devices < 1 or args.check_traces:
            parser.error("--devices needs a positive count and --stream without --check-traces")
        args.no_certificates = True
    if args.early_publication and not args.stream:
        parser.error("--early-publication requires --stream")
    if args.stream_links and not args.stream:
        parser.error("--stream-links requires --stream")
    if args.no_certificates and (not args.stream or args.check_repair):
        parser.error("--no-certificates requires --stream and is incompatible with --check-repair")
    if args.output:
        args.output.mkdir()
        check(args, args.output.resolve())
    else:
        with tempfile.TemporaryDirectory() as temp:
            check(args, Path(temp))


if __name__ == "__main__":
    main()
