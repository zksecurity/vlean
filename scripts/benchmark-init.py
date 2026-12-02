#!/usr/bin/env python3
"""Compare fresh Init proofs with one frozen executable per invocation."""

import argparse
from array import array
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
GIB = 1 << 30
DECLARATIONS = ("axiom", "def", "inductive", "opaque", "quot", "thm")
PREFIX_COUNT = 3450
# Earliest successful Init census units in the [225,000, 280,000) row band.
HEAVY = {
    5747: "_private.Init.Data.Int.DivMod.Lemmas.0.Int.bmod_eq_iff._proof_1_2",
    5825: "_private.Init.Data.Range.Polymorphic.Internal.SignedBitVec.0.BitVec.Signed.intMaxSealed_eq_intMinSealed_add._proof_1_6",
    9987: "_private.Init.Data.BitVec.Bootstrap.0.BitVec.setWidth_neg_of_le._proof_1_4",
}


def prepare(source, directory):
    """Keep the original intern table indices and declaration order."""
    positions = []
    units = []
    quotients = []
    providers = {}
    names = {0: ""}
    # Two child fields cover most expressions. letE has a third child.
    children = [array("i") for _ in range(3)]
    references = array("i")

    def expression(row):
        if "const" in row:
            return (), row["const"]["name"]
        if "app" in row:
            app = row["app"]
            return (app["fn"], app["arg"]), -1
        for key in ("lam", "forallE", "letE"):
            if key in row:
                binder = row[key]
                return (binder["type"], binder["body"]) + (
                    (binder["value"],) if key == "letE" else ()
                ), -1
        if "proj" in row:
            return (row["proj"]["struct"],), row["proj"]["typeName"]
        return (), -1

    with source.open("rb") as stream:
        while line := stream.readline():
            row = json.loads(line)
            if "ie" in row:
                assert row["ie"] == len(references), "nonsequential expressions"
                args, ref = expression(row)
                for i, column in enumerate(children):
                    column.append(args[i] if i < len(args) else -1)
                references.append(ref)
            elif "in" in row:
                part = row.get("str") or row["num"]
                prefix = names[part["pre"]]
                names[row["in"]] = ".".join(filter(None, (prefix, str(part.get("str", part.get("i"))))))
            else:
                kind = next((key for key in DECLARATIONS if key in row), None)
                if kind is None:
                    continue
                entry = row[kind]
                members = (
                    entry["types"] + entry["ctors"] + entry["recs"]
                    if kind == "inductive" else [entry]
                )
                roots = []
                mentions = []
                index = len(units)
                if kind == "quot":
                    quotients.append(index)
                for member in members:
                    providers[member["name"]] = index
                    roots.append(member["type"])
                    if "value" in member:
                        roots.append(member["value"])
                    roots.extend(rule["rhs"] for rule in member.get("rules", []))
                    mentions.extend(member.get("all", []))
                units.append((roots, mentions))
                positions.append(stream.tell())
                if index in HEAVY and names[members[0]["name"]] != HEAVY[index]:
                    raise SystemExit(f"Init export differs at unit {index}")
                if index == max(HEAVY):
                    break
        if len(units) <= max(HEAVY):
            raise SystemExit("Init export ends before the heavy bucket")

    # Keep the literal bootstrap and all four quotient entries. Lean needs the
    # whole quotient family even when no selected term explicitly names Quot.ind.
    selected = set()
    seen = bytearray(len(references))
    pending = [*range(100), *quotients, *HEAVY]
    while pending:
        unit = pending.pop()
        if unit in selected:
            continue
        selected.add(unit)
        roots, mentions = units[unit]
        pending.extend(providers[name] for name in mentions if name in providers)
        stack = list(roots)
        while stack:
            i = stack.pop()
            if seen[i]:
                continue
            seen[i] = 1
            if references[i] in providers:
                pending.append(providers[references[i]])
            stack.extend(column[i] for column in children if column[i] >= 0)

    prefix_end = positions[PREFIX_COUNT - 1]
    heavy_end = positions[-1]
    prefix = directory / "prefix.ndjson"
    heavy = directory / "heavy.ndjson"
    with source.open("rb") as stream, prefix.open("wb") as left, heavy.open("wb") as right:
        index = 0
        while stream.tell() < heavy_end:
            line = stream.readline()
            position = stream.tell()
            if position <= prefix_end:
                left.write(line)
            if position == positions[index]:
                if index in selected:
                    right.write(line)
                index += 1
            else:
                right.write(line)
    print(f"Heavy export contains {len(selected)} units including dependencies", flush=True)
    return {"prefix": prefix, "heavy": heavy}


def check_host(load_limit):
    for attempt in range(11):
        uptime = subprocess.check_output(["uptime"], text=True, env={**os.environ, "LC_ALL": "C"})
        print(uptime.strip(), flush=True)
        load = float(uptime.rsplit("load average: ", 1)[1].split(",")[0])
        if load <= load_limit:
            break
        if attempt == 10:
            raise SystemExit(f"One-minute load {load:.2f} exceeds {load_limit:.2f}")
        time.sleep(30)
    check_disk()


def check_disk():
    subprocess.run(["df", "-h", "/"], check=True)
    if shutil.disk_usage("/").free < 9 * GIB:
        raise SystemExit("Need 9 GiB free before starting a fresh run")


def summarize(results):
    def stats(values):
        return f"{statistics.median(values):,.2f} [{min(values):,.2f}, {max(values):,.2f}]"

    for workload, reports in results.items():
        print(f"\n{workload} ({len(reports)} runs). Median [min, max]")
        print(f"  end to end (s) | {stats([r['seconds'] for r in reports])}")
        stages = reports[0]["stage_seconds"]
        for stage in stages:
            print(f"  {stage} (s) | {stats([r['stage_seconds'].get(stage, 0) for r in reports])}")
        for kind in reports[0].get("jobs", {}):
            for metric in ("busy_seconds", "core_seconds"):
                values = [r["jobs"][kind][metric] for r in reports]
                print(f"  {kind} {metric} | {stats(values)}")
        if "proving_busy_cores" in reports[0]:
            print(f"  proving busy cores | {stats([r['proving_busy_cores'] for r in reports])}")
        metric = "singleton_rows_per_second"
        print(f"  singleton rows/s | {stats([r[metric] for r in reports])}")
        print(f"  units/batches | {reports[0]['units']}/{reports[0]['batches']}")
        print(f"  singleton/packed rows | {reports[0]['singleton_rows']}/{reports[0]['packed_rows']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, help="copy an existing binary instead of building")
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--workload", choices=("prefix", "heavy", "both"), default="both")
    parser.add_argument("--load-limit", type=float, default=2.0)
    parser.add_argument("--rows", type=int, default=750000)
    parser.add_argument("--memory-mib", type=int, default=24576)
    parser.add_argument("--prepared-dir", type=Path, help="reuse exports from --prepare-only")
    parser.add_argument("--prepare-only", action="store_true")
    args = parser.parse_args()
    if min(args.runs, args.rows, args.memory_mib) < 1:
        parser.error("--runs, --rows and --memory-mib must be positive")
    if args.prepare_only and args.prepared_dir:
        parser.error("--prepare-only cannot reuse prepared exports")
    source = Path(os.environ.get("VLEAN_INIT_EXPORT", "/root/vlean-ext/exports/init.ndjson"))
    scratch = ROOT / "target" / "init-benchmarks"
    scratch.mkdir(parents=True, exist_ok=True)
    directory = Path(tempfile.mkdtemp(dir=scratch))
    print(directory, flush=True)
    exports = (prepare(source, directory) if args.prepared_dir is None else
               {label: args.prepared_dir.resolve() / f"{label}.ndjson" for label in ("prefix", "heavy")})
    if args.prepare_only:
        return

    source_binary = args.binary
    if source_binary is None:
        check_disk()
        build_env = {
            **os.environ,
            "CARGO_TARGET_DIR": str(ROOT / "target"),
            "CARGO_INCREMENTAL": "0",
            "CARGO_PROFILE_RELEASE_DEBUG": "0",
            "CARGO_PROFILE_DEV_DEBUG": "0",
            "CARGO_PROFILE_TEST_DEBUG": "0",
        }
        subprocess.run(["cargo", "build", "--release", "--locked", "--bin", "vlean"],
                       cwd=ROOT, env=build_env, check=True)
        source_binary = ROOT / "target/release/vlean"
    binary = directory / "vlean"
    shutil.copy2(source_binary, binary)
    with binary.open("rb") as file:
        print(f"Binary SHA-256 {hashlib.file_digest(file, 'sha256').hexdigest()}", flush=True)
    env = {"RAYON_NUM_THREADS": "16", **os.environ}
    # Keep the launcher and its proof scopes in the same externally capped slice
    # when the benchmark is run with one.
    slice_arg = [f"--slice={env['VLEAN_WORKER_SLICE']}"] if "VLEAN_WORKER_SLICE" in env else []
    scope = ["systemd-run", "--scope", "-q", *slice_arg,
             "-p", f"MemoryMax={args.memory_mib}M", "-p", "MemorySwapMax=0"]
    census = ROOT / "docs" / "reports" / "init-row-census" / "g7" / "units.ndjson.gz"
    with gzip.open(census, "rt") as stream:
        rows_by_unit = {}
        for unit in map(json.loads, stream):
            name = unit["name"]
            if name in rows_by_unit:
                raise SystemExit(f"Duplicate unit in benchmark census: {name}")
            rows_by_unit[name] = unit["rule_rows"]
    results = {}
    for label, export in exports.items():
        if args.workload not in ("both", label):
            continue
        reports = results[label] = []
        address = subprocess.check_output(
            [*scope, binary, "hash", "Subtype", "--export", export], text=True, env=env,
        ).strip()
        for i in range(1, args.runs + 1):
            check_host(args.load_limit)
            run = directory / f"{label}-{i}"
            run.mkdir()
            publication = run / "proof.vlean"
            print(f"Running {run}", flush=True)
            with (run / "stdout.json").open("w") as out, (run / "stderr.log").open("w") as err:
                subprocess.run([
                    *scope,
                    "/usr/bin/time", "-v", "-o", run / "time.txt", "timeout", "-k", "10s", "29m",
                    binary, "prove", export,
                    "--rows", str(args.rows), "--memory-mib", str(args.memory_mib), "--work-dir", run / "work",
                    "-o", publication, "--json",
                ], stdout=out, stderr=err, env=env, check=True)
            result = json.loads((run / "stdout.json").read_text())
            if label == "heavy" and (missing := set(HEAVY.values()) - set(result["covered"])):
                raise SystemExit(f"Heavy proof omitted target units: {sorted(missing)}")
            report = result["timing"]
            # Use the same frozen denominator for every binary and layout.
            missing = set(result["covered"]) - rows_by_unit.keys()
            if missing:
                raise SystemExit(f"Covered units missing from benchmark census: {sorted(missing)}")
            singleton_rows = sum(rows_by_unit[name] for name in result["covered"])
            report["singleton_rows"] = singleton_rows
            report["singleton_rows_per_second"] = singleton_rows / report["seconds"]
            reports.append(report)
            claim = run / "proof.vclaim"
            subprocess.run([*scope, binary, "open", publication, "Subtype", "-o", claim],
                           stdout=subprocess.DEVNULL, env=env, check=True)
            with (run / "verify.json").open("w") as out:
                subprocess.run([
                    *scope, binary, "verify", claim, "--address", address,
                    "--strict-publication", publication, "--export", export,
                    "--allow-any-axioms", "--json",
                ], stdout=out, env=env, check=True)
            print(f"Verified after {report['seconds']:.2f} s", flush=True)
    summarize(results)


if __name__ == "__main__":
    main()
