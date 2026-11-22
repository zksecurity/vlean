#!/usr/bin/env python3
"""Collect G7 diagnostic outputs. Run through reproduce.sh or see generators.md."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess


def read(path):
    data = path.read_bytes()
    return json.loads(gzip.decompress(data) if path.suffix == ".gz" else data)


def lines(path):
    with path.open() as src:
        return list(map(json.loads, src))


def sha(path):
    with path.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def projection(args):
    steps = {r["index"]: set(r["unfolded_constants"]) for r in lines(args.port_steps)}
    result = {}
    for i in (3657, 3679, 4055):
        h = read(args.histograms / f"{i}.json")
        constants = dict(h["delta_rows_by_const"])
        assert sum(constants.values()) == h["by_rule"]["red-delta"]
        result[i] = dict(certificate_constants=len(constants), port_constants=len(steps[i]),
                         outside_port=sorted(constants.keys() - steps[i]),
                         nat_sub_delta=constants.get("Nat.sub", 0),
                         iota_by_recursor=h["iota_rows_by_recursor"])
    return result


def limits(args):
    [port] = [r for r in lines(args.port_steps) if r["index"] == 48690]
    profiles = {}
    for cap in (500000, 4000000):
        log = (args.work / f"{cap}.err").read_text().splitlines()
        [snapshot] = [json.loads(s) for s in log if s.startswith("{") and '"live_rows"' in s]
        assert snapshot["live_rows"] == cap
        stack = [s.strip() for s in log if re.match(r"^\s*\d+: ", s)]
        [record] = lines(args.work / str(cap) / "units.ndjson")
        assert record["index"] == 48690 and record["sub_class"] == "live-rows" and stack
        profiles[cap] = dict(snapshot=snapshot, stack=stack, worker_record=record,
                             delta_names_match_decision_port=(
                                 set(snapshot["delta_constants"]) == set(port["unfolded_constants"])))
    return dict(source="b4f87b8", index=48690, profiles=profiles)


def proofs(args):
    result = {}
    for index, stem, cap, cert in [(3679, "proof-3679", 10240, args.cert3679),
                                   (3949, "calibration", 20480, args.cert3949)]:
        row = read(args.work / f"{stem}.json")
        log = (args.work / f"{stem}.time").read_text()
        assert re.search(r"Exit status: 0$", log, re.M)
        peak = int(re.search(r"Maximum resident set size \(kbytes\): (\d+)", log)[1])
        elapsed = re.search(r"Elapsed \(wall clock\) time .*?: ([\d:.]+)$", log, re.M)[1]
        seconds = 0.0
        for part in elapsed.split(":"):
            seconds = 60 * seconds + float(part)
        result[index] = dict(row, peak_rss_kib=peak, cert_sha256=sha(cert),
                             wall_seconds=seconds, memory_max_mib=cap, swap_max_bytes=0)
    return result


def openings(args):
    root = Path(__file__).resolve().parents[4]
    report = root / "docs/reports/judgment-split"
    result = []
    for index in (22756, 26605):
        outcome = read(report / f"unit-{index}.json")
        pub = read(report / outcome["publication_file"]) if "publication_file" in outcome else outcome["publication"]
        job = (root / pub["plan"]["log"]).parent
        proof = job / "proof/final.proof"
        digest = sha(proof)
        assert digest == pub["proof_sha256"]
        for n, (name, expected) in enumerate(pub["target_checks"].items()):
            old = pub.get("verification_jobs", {}).get(name, pub["verify"])
            suffix = Path(old["log"]).stem.removeprefix("verify")
            output = args.work / f"{index}-{n}.json"
            if args.verify:
                command = [root / "target/release/vlean-verify", "--strict-publication",
                           job / "proof/manifest.json", root / "target/c3-native-init.ndjson",
                           job / f"policy{suffix}.json", job / f"opening{suffix}.json", proof]
                with output.open("wb") as out:
                    subprocess.run(command, stdout=out, check=True)
            status = read(output)
            assert status == expected and status["before_basis"] == "empty" and not status["conditional"]
            result.append(dict(name=name, proof_sha256=digest, strict_output_sha256=sha(output),
                               before_basis=status["before_basis"], conditional=status["conditional"]))
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    commands = p.add_subparsers(required=True)
    for name, fn, files in [
        ("projection", projection, ["port_steps", "histograms"]),
        ("limits", limits, ["port_steps", "work"]),
        ("proofs", proofs, ["work", "cert3679", "cert3949"]),
        ("openings", openings, ["work"]),
    ]:
        command = commands.add_parser(name)
        command.set_defaults(run=fn)
        for field in files:
            command.add_argument(field, type=Path)
        if name == "openings":
            command.add_argument("--verify", action="store_true", help="verify the retained proof files again")
    args = p.parse_args()
    print(json.dumps(args.run(args), indent=2))


if __name__ == "__main__":
    main()
