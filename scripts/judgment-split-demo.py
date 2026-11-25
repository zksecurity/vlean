#!/usr/bin/env python3
"""Bounded judgment-split measurements. Run from the checkout containing the Init export."""
import argparse
import datetime
import gzip
import hashlib
import fcntl
import io
import json
import os
import platform
from functools import lru_cache
from pathlib import Path
from contextlib import contextmanager
import shutil
import subprocess
from concurrent.futures import ThreadPoolExecutor
import time

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / "target/g-run/g4"
REPORT = ROOT / "docs/reports/judgment-split"
RECORDER_REPORT = ROOT / "docs/reports/recorder-search"
BIN = ROOT / "target/release"
INIT = ROOT / "target/c3-native-init.ndjson"
UNITS = ROOT / "docs/reports/certificate-reuse/init-units.ndjson.gz"
GRAPH = REPORT / "syntactic-dependencies.json.gz"
MEMORY = 10240
RECORD_ROWS = 2097152


@contextmanager
def machine_slot():
    WORK.mkdir(parents=True,exist_ok=True)
    shared = Path("/run/lock")/f"vlean-g4-{os.getuid()}.lock"
    with shared.open("a") as host, (WORK/"proof.lock").open("a") as checkout:
        fcntl.flock(host,fcntl.LOCK_EX)
        # The package regression commands also use the checkout lock.
        fcntl.flock(checkout,fcntl.LOCK_EX)
        yield


def expected_key_record():
    digest = hashlib.sha256((ROOT/"crates/vlean-join/src/tests/production_key_pins.json").read_bytes()).hexdigest()
    if digest != "efe00b749bc372652e320617df4de483c1c4904e26682cef062210895598a627":
        raise ValueError("key record differs from the current production keys")
    return digest


def read(path):
    if path.suffix==".gz":
        with gzip.open(path,"rt") as stream:
            return json.load(stream)
    return json.loads(path.read_bytes())


def save(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    if path.suffix==".gz":
        tmp.write_bytes(gzip.compress(json.dumps(obj,separators=(",",":")).encode(),mtime=0))
    else:
        tmp.write_text(json.dumps(obj, indent=2) + "\n")
    tmp.replace(path)


@lru_cache(maxsize=64)
def executable_hash(path, size, modified_ns):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()


def binary_identity(path):
    stat = path.stat()
    return executable_hash(path,stat.st_size,stat.st_mtime_ns)


def build_tools():
    """Associate hashes with a checkout explicitly built by Cargo."""
    sources = ["Cargo.toml","Cargo.lock",".cargo","rust-toolchain.toml","crates"]
    commands = [["--bins","-p","vlean-coverage","-p","vlean-plan","-p","vlean-import","-p","vlean-verify"],
                ["-p","vlean-circuit","--example","replay"],["-p","vlean-plan","--example","judgment_cut"]]
    with machine_slot():
        commit = subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip()
        def changes():
            tracked = subprocess.check_output(["git","diff","--binary",commit,"--",*sources],cwd=ROOT)
            untracked = subprocess.check_output(["git","ls-files","--others","--exclude-standard","-z","--",*sources],cwd=ROOT)
            digest = hashlib.sha256(tracked)
            for name in untracked.split(b"\0"):
                if name:
                    digest.update(name+b"\0"+binary_identity(ROOT/os.fsdecode(name)).encode())
            return digest.hexdigest() if tracked or untracked else None
        dirty = changes()
        for args in commands:
            subprocess.run(["systemd-run","--scope","-q","-p","MemoryMax=10G","-p","MemorySwapMax=0",
                            "-p","RuntimeMaxSec=1200","env","CARGO_BUILD_JOBS=2",f"CARGO_TARGET_DIR={ROOT/'target'}",
                            "cargo","build","--locked","--release",*args],cwd=ROOT,check=True)
        if changes()!=dirty:
            raise ValueError("Cargo sources changed during the build")
        paths = ["vlean-coverage","vlean-plan","vlean-import","vlean-verify","examples/replay","examples/judgment_cut"]
        save(WORK/"build-identity.json",dict(build_commit=commit,source_changes_sha256=dirty,commands=commands,
             binaries={str((BIN/name).relative_to(ROOT)):binary_identity(BIN/name) for name in paths}))


def scope_binaries(command):
    paths = {Path(arg) for arg in map(str,command) if arg.startswith(str(BIN)+"/")}
    if ROOT/"scripts/coverage.py" in command:
        paths.add(Path(os.environ.get("VLEAN_COVERAGE_BINARY",BIN/"vlean-coverage")).resolve())
    receipt = WORK/"build-identity.json"
    build = read(receipt) if receipt.exists() else {}
    result = {}
    for path in sorted(paths):
        label = str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else str(path)
        digest = binary_identity(path)
        matched = build.get("binaries",{}).get(label)==digest
        result[label] = dict(sha256=digest,build_commit=build.get("build_commit") if matched else None,
                             source_changes_sha256=build.get("source_changes_sha256") if matched else None)
    return result

def archive_manifest(job, indices, publication):
    source = job/"proof/manifest.json"
    if source.exists():
        raw = source.read_bytes()
        path = REPORT/("manifest-"+"-".join(map(str,indices))+".json.gz")
        path.write_bytes(gzip.compress(raw,mtime=0))
        publication["manifest"] = str(path.relative_to(ROOT))
        publication["manifest_sha256"] = hashlib.sha256(raw).hexdigest()


def scope(folder, label, command, seconds, mib, extra=()):
    folder.mkdir(parents=True, exist_ok=True)
    binaries = scope_binaries(command)
    start = time.monotonic()
    load_average = os.getloadavg()
    active = subprocess.run(["systemctl","list-units","--type=scope","--state=running",
                             "--no-legend","--plain","--no-pager","run-*.scope"],
                            capture_output=True,text=True)
    scopes = [line.split()[0] for line in active.stdout.splitlines() if line.strip()]
    log = folder / (label + ".log")
    stats = folder / (label + ".time")
    args = ["/usr/bin/time", "-o", stats, "-f", "%M", "/usr/bin/systemd-run",
            "--scope", "-q", "-p", f"RuntimeMaxSec={seconds}", "-p", f"MemoryMax={mib}M",
            "-p", "MemorySwapMax=0", *extra, *command]
    with log.open("w") as output:
        p = subprocess.run(args, stdout=output, stderr=subprocess.STDOUT, cwd=ROOT)
    lines = log.read_text(errors="replace").splitlines()
    elapsed = time.monotonic()-start
    return dict(exit=p.returncode, seconds=elapsed, deadline_seconds=seconds, scope_limit_mib=mib,load_average=load_average,
                binaries=binaries,
                active_transient_scopes_at_start=scopes if active.returncode==0 else None,
                deadline_reached=p.returncode!=0 and elapsed>=seconds,
                peak_rss_kib=int(stats.read_text().splitlines()[-1]), log=str(log.relative_to(ROOT)),
                tail=[line[-1500:] for line in lines[-3:]])


def publication(folder, export, coverage, names, target, rows, plan_seconds, expand=None):
    plan = BIN / "vlean-plan"
    run = folder / "proof"
    rec = dict(name=target, record_rows=RECORD_ROWS, proof_rows=rows, memory_mib=MEMORY)
    args = [plan, "plan", export, run, "--coverage", coverage, "--strict",
            "--rows", str(rows), "--record-rows", str(RECORD_ROWS), "--memory-mib", str(MEMORY),
            "--report", folder/"measurements.json"]
    for name in names:
        args.extend(["--name", name])
    folder.mkdir(parents=True,exist_ok=True)
    queued = time.monotonic()
    with machine_slot():
        rec["plan_lock_wait_seconds"] = time.monotonic()-queued
        deadline = time.monotonic()+plan_seconds
        names = set(names)
        rec["closure_rounds"] = []
        while True:
            left = max(1,int(deadline-time.monotonic()))
            rec["plan"] = scope(folder, "plan-"+str(len(rec["closure_rounds"])), args,left,14336)
            if rec["plan"]["exit"] or expand is None:
                break
            missing = set()
            prefix = "missing selected prerequisites "
            for line in (ROOT/rec["plan"]["log"]).read_text().splitlines():
                if line.startswith(prefix):
                    missing.update(json.loads(line[len(prefix):]))
            additional = expand(missing)-names
            if not additional:
                break
            rec["closure_rounds"].append(dict(plan=rec["plan"],added=sorted(additional)))
            names.update(additional)
            for name in sorted(additional):
                args.extend(["--name",name])
    if rec["plan"]["exit"]:
        rec["limiting_operation"] = "strict planning"
        return rec
    rec["plan_statistics"] = json.loads((ROOT/rec["plan"]["log"]).read_text().splitlines()[-1])
    save(folder/"plan-outcome.json",rec)
    return publish_planned(folder,export,names,rec)


def publish_planned(folder, export, names, rec):
    plan = BIN/"vlean-plan"
    run = folder/"proof"
    rec["expected_key_record_sha256"] = expected_key_record()
    target = rec["name"]
    p = read(folder/"measurements.json")
    manifest = read(run/"manifest.json")
    assert manifest["before"] == ["empty"]
    rec["planned_names_from_empty"] = [e["name"] for batch in manifest["batches"] for e in batch]
    rec["planned_interfaces"] = json.loads(subprocess.check_output(
        [plan,"manifest-cores",run/"manifest.json"]))
    target_names = [target] if isinstance(target,str) else target
    candidates = [(i,j,e) for i,b in enumerate(manifest["batches"])
                  for j,e in enumerate(b) if e["name"] in target_names]
    present = {e["name"] for _,_,e in candidates}
    if len(present) != len(candidates):
        raise ValueError("ambiguous theorem selection")
    if present != set(target_names):
        rec["unavailable_targets"] = sorted(set(target_names)-present)
        rec["exclusions"] = [x for x in p["excluded"] if x["name"] in names]
    if not present:
        rec["limiting_operation"] = "strict dependency selection"
        return rec
    rec["pieces"] = [dict(batch=int(i), **piece["cost"]) for i,piece in p.get("pieces", {}).items()]
    rec["mixed_import_batches"] = [int(i) for i,piece in p.get("pieces",{}).items()
                                  if {next(iter(o)) for o in piece["imports"]} == {"declaration","judgment"}]
    rec["prunes"] = [dict(node=i, items=len(pr["items"]), path_rows=pr["path_rows"],
                          padded_cells=pr["padded_item_and_path_cells"])
                     for i,pr in p.get("prunes", {}).items()]
    del p
    # The pipeline starts a fresh systemd scope per worker. Bound its lifetime
    # independently of both the Python caller and the parent pipeline scope.
    wrapper = folder / "bin" / "systemd-run"
    wrapper.parent.mkdir(exist_ok=True)
    wrapper.write_text('''#!/bin/sh
remaining=$((G4_PROOF_DEADLINE - $(date +%s)))
[ "$remaining" -gt 0 ] || exit 124
[ "$remaining" -lt 600 ] || remaining=600
exec /usr/bin/systemd-run -p "RuntimeMaxSec=$remaining" "$@"
''')
    wrapper.chmod(0o755)
    with machine_slot():
        rec["run"] = scope(folder, "run", ["env","G4_PROOF_DEADLINE="+str(int(time.time())+3595),
                            "PATH="+str(wrapper.parent)+":"+os.environ["PATH"],
                            plan, "run", export, run],3600,14336)
    rec["jobs"] = [json.loads(line) for line in (folder/"run.log").read_text().splitlines()
                   if line.startswith("{") and "stage" in json.loads(line)]
    if rec["run"]["exit"]:
        stages = [("certificate",rec["plan_statistics"]["batches"]),
                  ("kernel",rec["plan_statistics"]["batches"]),
                  ("link",rec["plan_statistics"]["batches"])]
        operation = "recursive composition or final publication"
        for stage,required in stages:
            completed = sum(j["stage"]==stage for j in rec["jobs"])
            if completed<required:
                operation = f"{stage} batch {completed}"
                break
        rec["limiting_operation"] = operation
        log_lines = (folder/"run.log").read_text(errors="replace").splitlines()
        rec["worker_errors"] = [line[-1200:] for line in log_lines if
            any(word in line.lower() for word in ("failed","error","killed","memory limit"))][-10:]
        return rec
    for i,j,entry in candidates:
        stem = f"{i}-{j}"
        opening = folder/f"opening-{stem}.json"
        with opening.open("w") as out:
            subprocess.run([plan,"opening",run/"manifest.json",str(i),str(j)],stdout=out,check=True)
        allowed = {tuple(a) for a in entry["axioms"]}
        ax_names = {e["name"] for batch in manifest["batches"] for e in batch if tuple(e["address"]) in allowed}
        policy = folder/f"policy-{stem}.json"
        save(policy,dict(root=manifest["after_root"], theorem=components(export,entry["name"]),
                         allowed_axioms=[components(export,n) for n in sorted(ax_names)],before=[]))
        label = "verify-"+stem
        result = scope(folder,label,[BIN/"vlean-verify","--strict-publication",
                       run/"manifest.json",export,policy,opening,run/"final.proof"],180,10240)
        rec.setdefault("verification_jobs",{})[entry["name"]] = result
        rec["verify"] = result
        if result["exit"]:
            rec["limiting_operation"] = "strict verification"
            return rec
        status = read(folder/(label+".log"))
        assert status["conditional"] is False and status["before_basis"]=="empty"
        assert status["address"]==entry["address"] and status["root"]==manifest["after_root"]
        rec.setdefault("target_checks",{})[entry["name"]] = status
        rec["verifier_result"] = status
        if "verified_members" not in rec:
            rec["proof_sha256"] = hashlib.sha256((run/"final.proof").read_bytes()).hexdigest()
            rec["verified_names"] = [e["name"] for batch in manifest["batches"] for e in batch]
            rec["verified_members"] = [e["address"] for batch in manifest["batches"] for e in batch]
    return rec


def components(export, target):
    names = {0: ("", [])}
    with export.open() as f:
        for line in f:
            if '"in"' not in line:
                continue
            row = json.loads(line)
            if "in" in row:
                part = row.get("str") or row["num"]
                prefix, path = names[part["pre"]]
                key = "str" if "str" in part else "num"
                value = part["str"] if key == "str" else part["i"]
                spelling = (prefix+"." if prefix else "")+str(value)
                names[row["in"]] = spelling, path+[{key:str(value)}]
                if spelling == target:
                    return names[row["in"]][1]
    raise ValueError(f"missing {target}")


def native(folder, indices, seconds=240, jobs=3, cut_seconds=120, cutters=1, recorded=None):
    folder.mkdir(parents=True, exist_ok=True)
    save(folder/"indices.json", indices)
    caps = dict(live_rows=RECORD_ROWS, private_mib=3072, wall_seconds=seconds)
    key_record = expected_key_record()
    source = recorded or folder
    if recorded:
        summary = read(recorded/"scan/summary.json")
        assert summary["caps"] == caps and summary["input_sha256"] == "93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba"
        recording = dict(reused=str(recorded.relative_to(ROOT)),summary=summary)
    else:
        working_set = max(12288,3072*jobs+2048)
        recording = scope(folder, "record", ["python3",ROOT/"scripts/coverage.py", INIT,
                          folder/"scan", "--indices",folder/"indices.json","--keep",folder/"certs",
                          "--max-rows",str(RECORD_ROWS),"--private-mib","3072","--seconds",str(seconds),
                          "--jobs",str(jobs),"--working-set-mib",str(working_set),"--delegated-memory"],
                          180+seconds*((len(indices)+jobs-1)//jobs), working_set+2048, ["-p","Delegate=memory"])
        summary_path = source/"scan/summary.json"
        if summary_path.exists():
            summary = read(summary_path)
            recording["scan"] = {k:summary[k] for k in (
                "command","commit","dirty","input_sha256","caps","workers",
                "wall_seconds","peak_memory_bytes","unit_classes","load_start","load_end")}
    scan = source/"scan/units.ndjson"
    by_index = {r["index"]:r for r in map(json.loads,scan.read_text().splitlines())} if scan.exists() else {}
    def analyze(index):
        record = by_index.get(index)
        unit = dict(index=index, recorder_caps=caps, recorder=record,expected_key_record_sha256=key_record)
        if not record:
            unit.update(classification="other failure",limiting_operation=recording)
        elif record["class"] != "ok":
            unit.update(classification="recorder failure" if record["class"]=="resource-limit" else "other failure",
                        limiting_operation=record["sub_class"])
        else:
            sub = folder/str(index)
            run = scope(sub,"cut",["env","VLEAN_CUT_PROGRESS=1","RAYON_NUM_THREADS=4",BIN/"examples/judgment_cut",source/"certs"/f"{index}.bin",
                                  "250000","--memory-mib",str(MEMORY),"--native"],cut_seconds,8192)
            unit["costing"] = run
            if run["exit"]:
                trace = (sub/"cut.log").read_text().splitlines()
                stage = "cut search deadline" if run["deadline_reached"] and any(l.startswith("cut iteration") for l in trace) else "cut or sizing"
                unit["progress"] = [l for l in trace if l.startswith("cut iteration") or l.startswith("replayed source:")] + [l for l in trace if l.startswith("candidate ")][-1:]
                unit.update(classification="other failure",limiting_operation=stage)
                limiting = next((line for line in trace if "no feasible cut" in line or
                                 "indivisible" in line),None)
                if limiting:
                    unit.update(classification="does not split",limiting_operation=limiting)
                if record["kind"] == "inductive-block" and any("expected one plain admission" in s for s in trace):
                    size = next((s for s in trace if s.startswith("replayed source:")),"")
                    unit.update(classification="inductive block over budget",
                                limiting_operation="indivisible admission block "+size)
            else:
                measurement = json.loads((sub/"cut.log").read_text().splitlines()[-1])
                assert measurement["export_root"] == record["export_root"]
                unit["native"] = measurement
                if len(measurement["pieces"])>1:
                    unit["prune_model"] = prune_estimate(len(measurement["pieces"]))
                unit["classification"] = "splits and fits K" if len(measurement["pieces"])>1 else "fits one proof"
        save(folder/str(index)/"outcome.json",unit)
        return index, unit
    with ThreadPoolExecutor(max_workers=cutters) as pool:
        return dict(pool.map(analyze,indices)), recording


def graph_inputs():
    with gzip.open(UNITS,"rt") as src:
        units = {r["index"]:r for r in map(json.loads,src)}
    with gzip.open(GRAPH,"rt") as f:
        graph = dict(json.load(f)["units"])
    assert set(units) == set(graph) and len(units) == 58547
    assert len({name for r in units.values() for name in r["members"]}) == 59979
    assert all(d<i for i,deps in graph.items() for d in deps)
    return units, graph


def closure(graph,index):
    selected = set()
    stack = [index]
    while stack:
        i = stack.pop()
        if i not in selected:
            selected.add(i)
            stack.extend(graph[i])
    return selected


def add_replayed_dependencies(folder, graph, units, outcomes):
    addresses = folder/"addresses.tsv"
    imp = scope(folder,"address-index",[BIN/"vlean-import",INIT,"--axioms",addresses],180,4096)
    if imp["exit"]:
        raise RuntimeError(imp)
    owner = {name:i for i,r in units.items() for name in r["members"]}
    by_address = {parts[2]:owner[parts[0]] for line in addresses.read_text().splitlines()
                  if (parts:=line.split("\t"))[0] in owner}
    for i,u in outcomes.items():
        if "native" in u:
            extra = {by_address["".join(f"{w:08x}" for w in addr)]
                     for addr in u["native"]["imports"]}
            u["replayed_dependencies"] = sorted(extra)
            u["outside_syntactic_closure"] = sorted(extra-closure(graph,i))
            graph[i] = sorted(set(graph[i])|extra)


def hard_cases(folder, indices, recorded=None, resume=False):
    units, graph = graph_inputs()
    if resume:
        outcomes = {i:read(folder/"targets"/str(i)/"outcome.json") for i in indices}
        recorder = read(folder/"recording.json")
        label = expected_key_record()
        for outcome in outcomes.values():
            if outcome.setdefault("expected_key_record_sha256",label)!=label:
                raise ValueError("resumed measurement carries a different expected key record")
    else:
        with machine_slot():
            outcomes, recorder = native(folder/"targets",indices,cut_seconds=360,recorded=recorded)
        save(folder/"recording.json",recorder)
    add_replayed_dependencies(folder,graph,units,outcomes)
    coverage = folder/"coverage.ndjson"
    with gzip.open(UNITS,"rb") as src, coverage.open("wb") as out:
        shutil.copyfileobj(src,out)
    owner = {n:i for i,r in units.items() for n in r["members"]}
    def expand(names):
        return {units[j]["name"] for n in names for j in closure(graph,owner[n])}
    groups = [[i] for i in indices if i not in (13263,26605)]
    groups.append([i for i in indices if i in (13263,26605)])
    for group in groups:
        passing = [i for i in group if "native" in outcomes[i]]
        if passing:
            deps = set.union(*(closure(graph,i) for i in passing))
            job = folder/("-".join(map(str,passing)))
            names = [units[j]["name"] for j in sorted(deps)]
            targets = [units[i]["name"] for i in passing]
            if resume:
                rec = read(job/"plan-outcome.json")
                if rec["name"]!=targets or rec["plan"]["exit"]!=0:
                    raise ValueError("saved plan does not match the successful target selection")
                publication_result = publish_planned(job,INIT,names,rec)
            else:
                publication_result = publication(job,INIT,coverage,names,targets,250000,1200,expand)
            archive_manifest(job,passing,publication_result)
            shared = "publication-"+job.name+".json.gz" if len(passing)>1 else None
            if shared:
                save(REPORT/shared,publication_result)
            for i in passing:
                if shared:
                    outcomes[i]["publication_file"] = shared
                else:
                    outcomes[i]["publication"] = publication_result
                name = units[i]["name"]
                if name in publication_result.get("target_checks",{}):
                    outcomes[i]["publication_status"] = "strictly verified from empty"
                else:
                    outcomes[i]["publication_status"] = "unverified"
                    outcomes[i]["limiting_operation"] = (
                        "strict dependency selection" if name in publication_result.get("unavailable_targets",[])
                        else publication_result.get("limiting_operation","target verification"))
        for i in group:
            u = outcomes[i]
            save(REPORT/f"unit-{i}.json",u)
            fields = [i,u["classification"],u.get("publication_status","unverified")]
            if u.get("limiting_operation"):
                fields.append(u["limiting_operation"])
            print(*fields,flush=True)
    save(REPORT/"hard-recording.json",recorder)


def choose_sample():
    import csv
    import random
    import tarfile
    rng = random.Random(2026112104)
    with gzip.open(ROOT/"docs/reports/certificate-reuse/first-scan-blockers.ndjson.gz","rt") as f:
        ranked = list(map(json.loads,f))
    frames = ROOT/"docs/reports"
    prior = {}
    for archive in [frames/"raised-cap-retry/units.tar.gz",frames/"certificate-reuse/scan-passes.tar.gz"]:
        with tarfile.open(archive) as t:
            for member in t:
                if not member.name.endswith("/units.ndjson"):
                    continue
                for r in map(json.loads,t.extractfile(member)):
                    i = r["index"]
                    if r["class"]=="ok":
                        prior[i] = ("large" if r["rule_rows"]>250000 else "whole",r["wall_seconds"])
                    elif i not in prior or prior[i][0]=="failure":
                        prior[i] = ("failure",max(r["wall_seconds"],prior.get(i,("",0))[1]))
    targets = {22756,26605,13263}
    top = [r["index"] for r in sorted(ranked,key=lambda r:(-r["sole_declarations"],r["index"]))[:30]]
    with (frames/"certificate-reuse/blocker-timings.tsv").open() as f:
        companion = [int(r["index"]) for r in csv.DictReader(f,delimiter="\t") if r["ranking"]=="freed_alone"]
    fixed = targets|set(top)|set(companion)
    populations = {}
    for r in ranked:
        i = r["index"]
        if i in fixed:
            continue
        state,seconds = prior.get(i,("untried",0))
        if state=="failure":
            state = "short_failure" if seconds<60 else "long_failure"
        populations.setdefault(state,[]).append(i)
    design = dict(seed=2026112104,ranked=top,paired_ranking=companion,strata={})
    for label,pop in sorted(populations.items()):
        size = min(len(pop),8 if label=="long_failure" else 12)
        design["strata"][label] = dict(size=len(pop),population=sorted(pop),sample=rng.sample(sorted(pop),size))
    return design


def prefix_evidence(folder):
    key_record = expected_key_record()
    prior = ROOT/"target/s4/first3450"
    plan = read(prior/"plan.json")
    assert not plan["assumed"] and plan["manifest"]["before"] == ["empty"]
    batches = {tuple(tuple(t[0]) for t in b["export_payloads"]):(i,b) for i,b in enumerate(plan["batches"])}
    rows = []
    for cert in sorted((prior/"certificates").glob("*.bin")):
        d = folder/cert.stem
        run = scope(d,"replay",[BIN/"examples/judgment_cut",cert,"250000",
                                "--memory-mib",str(MEMORY),"--native"],120,8192)
        if run["exit"]:
            rows.append(dict(certificate=cert.name,run=run))
            continue
        native_result = json.loads((d/"replay.log").read_text().splitlines()[-1])
        run["tail"] = run["tail"][:1]
        i,b = batches[tuple(map(tuple,native_result["exports"]))]
        assert native_result["import_cores"] == [x["core"] for x in b["imports"]]
        assert native_result["exports"] == [x["address"] for x in plan["manifest"]["batches"][i]]
        rows.append(dict(batch=i,indices=b["indices"],certificate=cert.name,expected_key_record_sha256=key_record,
                         measured=native_result,run=run))
    save(REPORT/"prefix.json",rows)


def audit_interfaces(folder):
    """Read declaration metadata from the pinned export; no kernel recording."""
    digest = read(REPORT/"inputs.json")["export"]["sha256"]
    assert binary_identity(INIT)==digest
    addresses = folder/"addresses.tsv"
    with machine_slot():
        cores = scope(folder,"cores",[BIN/"examples/replay","--index",INIT],180,4096)
        addr = scope(folder,"addresses",[BIN/"vlean-import",INIT,"--axioms",addresses],180,4096)
    assert cores["exit"]==addr["exit"]==0
    by_name = {name:core for name,_,core in (line.split("\t") for line in
               (ROOT/cores["log"]).read_text().splitlines() if "\t" in line)}
    selected = read(REPORT/"prefix.json")
    sample = read(REPORT/"sample.json.gz")["units"]
    measured = [o["measured"] for o in selected if "measured" in o]
    measured += [o["native"] for o in list(sample.values())+[read(p) for p in REPORT.glob("unit-*.json")] if "native" in o]
    measured += [o["native"] for o in read(RECORDER_REPORT/"outcomes.json.gz").values() if "native" in o]
    needed = {tuple(a) for m in measured for a in m["imports"]+m["exports"]}
    table = []
    for line in addresses.read_text().splitlines():
        name,_,address,_ = line.split("\t")
        words = [int(address[i:i+8],16) for i in range(0,64,8)]
        if tuple(words) in needed:
            core = by_name[name]
            table.append([name,words,[int(core[i:i+8],16) for i in range(0,64,8)]])
    assert len(table)==len(needed)
    save(REPORT/"importer-interfaces.json.gz",table)
    save(REPORT/"interface-audit.json",dict(export_sha256=digest,addresses=addr,cores=cores,
                                            indexed=len(table),total_names=len(by_name)))


def audit_publications(folder):
    results = {}
    with machine_slot():
        for first in (22756,26605):
            outcome = read(REPORT/f"unit-{first}.json")
            pub = read(REPORT/outcome["publication_file"]) if "publication_file" in outcome else outcome["publication"]
            job = (ROOT/pub["plan"]["log"]).parent
            proof = job/"proof/final.proof"
            assert binary_identity(proof)==pub["proof_sha256"]
            owners = {read(REPORT/f"unit-{i}.json")["recorder"]["name"]:i
                      for i in ([22756] if first==22756 else [26605,13263])}
            for number,(name,expected) in enumerate(pub["target_checks"].items()):
                old = pub.get("verification_jobs",{}).get(name,pub["verify"])
                suffix = Path(old["log"]).stem.removeprefix("verify")
                output = folder/str(first)/str(number)
                rec = scope(output,"verify",[BIN/"vlean-verify","--strict-publication",
                            job/"proof/manifest.json",INIT,job/f"policy{suffix}.json",
                            job/f"opening{suffix}.json",proof],180,10240)
                assert rec["exit"]==0 and read(ROOT/rec["log"])==expected
                results[str(owners[name])] = dict(proof_sha256=pub["proof_sha256"],verification={name:rec})
    save(REPORT/"verified-again.json",results)


def audit_early_fits(folder):
    """Repeat the five individually evidenced fits from dirty recording groups."""
    sample = read(REPORT/"sample.json.gz")["units"]
    results = {}
    with machine_slot():
        for index in (1529,1579,1712,2493,5140):
            unit = sample[str(index)]
            certificate = (ROOT/unit["costing"]["log"]).parents[1]/"certs"/f"{index}.bin"
            run = scope(folder/str(index),"fit",["env","RAYON_NUM_THREADS=4",
                        BIN/"examples/judgment_cut",certificate,"250000","--memory-mib",
                        str(MEMORY),"--native"],120,8192)
            assert run["exit"]==0
            native = json.loads((ROOT/run["log"]).read_text().splitlines()[-1])
            for field in ("imports","exports","import_cores","export_cores","export_root"):
                assert native[field]==unit["native"][field]
            pieces = [piece["cost"] for piece in native["pieces"]]
            assert all(p["rows"]<=250000 and p["padded_cells"]*112<=(MEMORY-1700)*1048576 for p in pieces)
            results[index] = dict(certificate_sha256=binary_identity(certificate),
                export_root=native["export_root"],pieces=pieces,run=run)
    save(REPORT/"early-fits-checked.json",results)


def prune_estimate(pieces):
    # At most 59,979 logical inserts. A right-spine insertion keeps at
    # most 16 left siblings, the anchor and the final declaration. The
    # mixed tree adds a binary piece tree and one base edge to those paths.
    opens = 18
    items = opens * 2 - 1
    path_rows = opens * (18 + (pieces-1).bit_length() + 1)
    cells = 51 * 2**(items-1).bit_length() + 45 * 2**(path_rows-1).bit_length()
    return dict(max_items=items,max_path_rows=path_rows,max_padded_item_path_cells=cells,
                fits=max(items,path_rows)<=2**19)


def save_sample(folder, results, recorder, finished=None):
    started = datetime.datetime.strptime(folder.name,"%Y%m%dT%H%M%S%fZ").replace(tzinfo=datetime.timezone.utc)
    end = finished or time.time()
    for observation in recorder:
        if "scan" in observation:
            continue
        summary = read((ROOT/observation["log"]).parent/"scan/summary.json")
        observation["scan"] = {k:summary[k] for k in (
            "command","commit","dirty","input_sha256","caps","workers","wall_seconds",
            "peak_memory_bytes","unit_classes","load_start","load_end")}
    save(REPORT/"sample.json.gz",dict(units=results,recorder=recorder,
         started_utc=started.isoformat(),
         finished_utc=datetime.datetime.fromtimestamp(end,datetime.timezone.utc).isoformat(),
         total_wall_seconds_including_lock_waits=end-started.timestamp()))


def estimated_cells(rows, expressions):
    return 1000000+160*rows+256*expressions


def packing(available, graph, units, outcomes, model_percent, singleton_percent=None,
            *, memory_mib=MEMORY, row_limit=250000):
    import collections
    import heapq

    groups = []
    ordinary = []
    work = {}
    cell_limit = (memory_mib-1700)*1048576//112

    def model(rows, expressions):
        return (estimated_cells(rows,expressions)*model_percent+99)//100

    def pack_ordinary(indices):
        # Like the planner's estimate path, prefer newly released dependents
        # within each batch. A rejected candidate cannot fit later in it.
        population = set(indices)
        users = collections.defaultdict(list)
        waiting = {}
        ready = []
        for i in indices:
            deps = population.intersection(graph[i])
            waiting[i] = len(deps)
            for provider in deps:
                users[provider].append(i)
            if not deps:
                heapq.heappush(ready,i)
        placed = 0
        while ready:
            batch, preferred, deferred = [], [], []
            rows = expressions = largest = 0
            while preferred or ready:
                i = heapq.heappop(preferred if preferred else ready)
                n,e,cells = work[i]
                charged = max(largest,cells,model(rows+n,expressions+e))
                if not batch and singleton_percent is not None:
                    # No interning across declarations in a one-unit batch.
                    charged = cells or (estimated_cells(n,e)*singleton_percent+99)//100
                if (row_limit is not None and rows+n>row_limit) or charged>cell_limit:
                    deferred.append(i)
                    continue
                batch.append(i)
                rows += n
                expressions += e
                largest = max(largest,cells)
                batch_cells = charged
                for user in users[i]:
                    waiting[user] -= 1
                    if not waiting[user]:
                        heapq.heappush(preferred,user)
            if not batch:
                raise ValueError(f"no fitting ready unit among {deferred}")
            imports = {dep for i in batch for dep in graph[i]}-set(batch)
            groups.append(dict(rows=rows,cells=[batch_cells],
                               imports=len(imports)))
            ready = deferred
            heapq.heapify(ready)
            placed += len(batch)
        assert placed==len(indices)

    for i in sorted(available):
        record = units[i]
        native = outcomes.get(i,{}).get("native")
        pieces = native["pieces"] if native else []
        rows = pieces[0]["cost"]["rows"] if pieces else record["rule_rows"]
        terms = pieces[0]["terms"] if pieces else record["store_rows"]["expressions"]
        cells = pieces[0]["cost"]["padded_cells"] if pieces else 0
        isolated = len(pieces)>1 or (native and model(rows,terms)>cell_limit)
        if isolated:
            pack_ordinary(ordinary)
            ordinary.clear()
            assert len(pieces)==1 or record["kind"]!="inductive-block"
            assert all((row_limit is None or p["cost"]["rows"]<=row_limit) and p["cost"]["padded_cells"]<=cell_limit
                       for p in pieces)
            groups.append(dict(rows=sum(p["cost"]["rows"] for p in pieces),
                               cells=[p["cost"]["padded_cells"] for p in pieces],
                               imports=sum(p["declaration_imports"] for p in pieces)+len(pieces)-1))
        else:
            work[i] = (rows,terms,cells)
            ordinary.append(i)
    pack_ordinary(ordinary)
    return groups


def estimate_cost(groups, prune_seconds):
    import collections
    jobs = collections.Counter()
    join_seconds = 0
    def join(child,unary,prune=False):
        nonlocal join_seconds
        jobs["unary" if unary else "binary"] += 1
        nominal = (33.4 if unary else 49.4) if child==0 else (18.6 if unary else 29.2 if child==1 else 29.3)
        join_seconds += prune_seconds if prune else nominal
        return min(2,child+1)
    def compose(layers):
        if len(layers)==1:
            return layers[0]
        mid = 1<<((len(layers)-1).bit_length()-1)
        a,b = compose(layers[:mid]),compose(layers[mid:])
        while a<b:
            a = join(a,True)
        while b<a:
            b = join(b,True)
        return join(a,False)
    layers = []
    k_time = l_time = 0
    for batch in groups:
        n = len(batch["cells"])
        for cells in batch["cells"]:
            jobs["K"] += 1
            jobs["L"] += 1
            mib = (cells*112+1048575)//1048576
            k_time += 34.5+.003*mib
            l_time += 30+1.15*max(0,(mib+1791)//1792-1)
        l_time += .00014*batch["imports"]*(1+(len(groups)-1).bit_length())
        layer = compose([0]*n)
        if n>1:
            layer = join(layer, True,prune=True)
        layers.append(layer)
    if layers==[0]:
        join(0,True)
    elif layers:
        compose(layers)
    proof_s = k_time+l_time+join_seconds
    total_rows = sum(b["rows"] for b in groups)
    wall_s = proof_s+16.8+.000055*total_rows+15.7*jobs["K"]+.000017*total_rows+10.1+.12*(sum(jobs.values())+jobs["K"]+1)
    return dict(logical_batches=len(groups),proving_jobs=dict(jobs),proofs=sum(jobs.values()),
                prune_jobs=sum(len(b["cells"])>1 for b in groups),seconds_per_prune=prune_seconds,
                rule_rows=total_rows,stage_seconds=dict(kernel=k_time,link=l_time,join=join_seconds),
                proving_hours=proof_s/3600,planning_pipeline_hours_excluding_cut_search=wall_s/3600)


def count_census(census, old_units, old_graph, outcomes, evidenced, design, calibration, proved_count, check):
    """Condition the census forecast on the measured whole-unit fits."""
    import math
    import random
    import statistics

    output = census.parent / "count.json"
    with gzip.open(census, "rt") as src:
        rows = {r["index"]: r for r in map(json.loads, src)}
    assert rows.keys() == old_units.keys()
    graph = {i: sorted(set(old_graph[i]).union(r["dependencies"])) for i,r in rows.items()}
    sizes = {}
    prior_fits = {i:o["native"] for i,o in outcomes.items() if o.get("native") and
                  prune_estimate(len(o["native"]["pieces"]))["fits"]}
    cell_limit = (MEMORY-1700)*1048576//112
    packed_scale = calibration["packed_model_calibration"]["percent"]
    single_scale = calibration["packed_model_calibration"]["singleton_percent"]
    measured = set()
    modeled = set()
    for i,r in rows.items():
        if r["rule_rows"] is None:
            continue
        n, terms = r["rule_rows"], r["store_rows"]["expressions"]
        cells = r["padded_cells"] or r.get("modeled_cells")
        layout_estimated = cells is not None and not r.get("layout_failure")
        if cells is None:
            # A verified old cut can still need a cost donor. Do not count an
            # unmeasured or failed layout as a whole-unit fit on this basis.
            cells = math.ceil(estimated_cells(n,terms)*single_scale/100)
        sizes[i] = (n,terms,cells)
        if n <= 250000 and cells <= cell_limit:
            if r["ceilings_ok"]:
                measured.add(i)
            elif layout_estimated and r["ceilings_ok"] is None:
                modeled.add(i)

    def closure(local):
        result = set(evidenced)
        for i in sorted(local):
            if all(d in result for d in graph[i]):
                result.add(i)
        return result

    def names(indices):
        return sum(rows[i]["members"] for i in indices)

    known = evidenced | measured | prior_fits.keys()
    floor = closure(known)
    fixed = known | modeled
    model = closure(fixed)
    # Condition on the remaining need for cuts. Old successful cuts are
    # reusable witnesses. Old cut/recorder failures are screen observations.
    # Unrecorded units cannot enter a new cut.
    uncertain = {i for i in sizes.keys() - fixed
                 if rows[i]["kind"] != "inductive-block" and not rows[i].get("layout_failure")}
    strata = {}
    other = set(uncertain)
    sampled = set()
    for label,s in design["strata"].items():
        sample = set(s["sample"])
        sampled.update(sample)
        pool = set(s["population"]) & uncertain
        other -= pool
        trial = {i for i in sample & sizes.keys() if i not in measured|modeled}
        strata[label] = (sorted(pool), len(trial & prior_fits.keys()), len(trial))
    trial = {i for i in sampled & sizes.keys() if i not in measured|modeled}
    strata["outside_original_strata"] = (sorted(other), len(trial & prior_fits.keys()), len(trial))
    # Each distinct set of uncertain ancestors needs one draw per unit.
    pos = {i:k for k,i in enumerate(sorted(uncertain))}
    masks, weights = {}, {}
    for i in sorted(rows):
        m = 0 if i in fixed else (1<<pos[i] if i in pos else -1)
        if i not in evidenced:
            for d in graph[i]:
                m |= masks[d]
        masks[i] = m
        if m >= 0:
            weights[m] = weights.get(m,0)+rows[i]["members"]

    def prediction(prior):
        rng = random.Random(design["seed"]+1)
        draws = []
        for _ in range(1000):
            missing = 0
            for population,x,n in strata.values():
                p = rng.betavariate(x+prior,n-x+prior)
                for i in population:
                    if rng.random()>p:
                        missing |= 1<<pos[i]
            draws.append((sum(w for m,w in weights.items() if not m&missing),missing))
        draws.sort()
        return draws
    posterior = prediction(.5)
    sensitivity = prediction(1)
    median,mask = posterior[500]
    interval = [posterior[k][0] for k in (25,974)]
    uniform = sensitivity[500][0]
    uniform_interval = [sensitivity[k][0] for k in (25,974)]
    allowed = {i for i,m in masks.items() if m>=0 and not m&mask}
    assert names(allowed)==median
    donors = [m for m in prior_fits.values() if len(m["pieces"])>1]
    factors = [(sum(p["cost"]["rows"] for p in m["pieces"])/m["unsplit"]["cost"]["rows"],
                sum(p["cost"]["padded_cells"] for p in m["pieces"])/m["unsplit"]["cost"]["padded_cells"])
               for m in donors]
    plan = read(REPORT/"planning-300.json")
    per_unit = max(0,(plan["seconds"]-16.8-.000055*plan["rows"])/plan["units"])
    split_seconds = [m.get("glue_seconds_including_cut",0) for m in donors]
    def forecast(seed, memory_mib, row_limit, population):
        extra_recording = sum(max(0,(rows[i]["record_seconds"] or 0)-per_unit-.000055*sizes[i][0])
                              for i in population if i in sizes)
        rng = random.Random(seed)
        capacity = (memory_mib-1700)*1048576//112
        work = {}
        cut_seconds = 0
        for i in sorted(population):
            if i in sizes:
                n,t,c = sizes[i]
            elif i in prior_fits:
                u = prior_fits[i]["unsplit"]
                n,t,c = u["cost"]["rows"],u["terms"],u["cost"]["padded_cells"]
            else:
                old = old_units[i]
                n = old["rule_rows"]
                if n is None:
                    u = rng.choice(list(prior_fits.values()))["unsplit"]
                    n,t,c = u["cost"]["rows"],u["terms"],u["cost"]["padded_cells"]
                else:
                    t = old["store_rows"]["expressions"]
                    c = math.ceil(estimated_cells(n,t)*single_scale/100)
            count = 1
            if c>capacity or (row_limit and n>row_limit):
                if i in prior_fits and memory_mib==MEMORY:
                    cut_seconds += prior_fits[i].get("glue_seconds_including_cut",0)
                    work[i] = {"native":prior_fits[i]}
                    continue
                donor = rng.randrange(len(factors))
                fr,fc = factors[donor]
                cut_seconds += split_seconds[donor]
                n,c = math.ceil(n*max(1,fr)),math.ceil(c*max(1,fc))
                count = max(math.ceil(c/capacity),math.ceil(n/row_limit) if row_limit else 1)
            pieces = [dict(cost=dict(rows=(n+k)//count,padded_cells=(c+k)//count),
                       terms=(t+k)//count,declaration_imports=len(graph[i])) for k in range(count)]
            work[i] = {"native":{"pieces":pieces}}
        groups = packing(population,graph,old_units,work,packed_scale,single_scale,
                         memory_mib=memory_mib,row_limit=row_limit)
        cost = estimate_cost(groups,calibration["seconds_per_prune"])
        cost["maximum_piece_cells"] = max(c for batch in groups for c in batch["cells"])
        cost["maximum_estimated_mib"] = 1700 + math.ceil(cost["maximum_piece_cells"]*112/1048576)
        assert cost["maximum_estimated_mib"] <= memory_mib
        cost["extra_planning_hours"] = (per_unit*len(population)+extra_recording+cut_seconds)/3600
        cost["cut_seconds"] = cut_seconds
        cost["extra_recording_seconds"] = extra_recording
        cost["end_to_end_hours"] = cost["planning_pipeline_hours_excluding_cut_search"]+cost["extra_planning_hours"]
        return cost

    cost = forecast(design["seed"]+2,MEMORY,250000,allowed)
    high = forecast(design["seed"]+2,192*1024,None,allowed)
    decimal_high = forecast(design["seed"]+2,192*10**9//2**20,None,allowed)
    reachable = set()
    for i in sorted(rows):
        if (i in sizes and rows[i]["ceilings_ok"] and sizes[i][2] <= (192*10**9//2**20-1700)*1048576//112
                and all(d in reachable for d in graph[i])):
            reachable.add(i)
    full_cost = forecast(design["seed"]+2,192*10**9//2**20,None,reachable)
    draws = []
    decimal_draws = []
    for k in range(1,31):
        _, failed = posterior[(2*k-1)*len(posterior)//60]
        population = {i for i,m in masks.items() if m >= 0 and not m & failed}
        draws.append(forecast(k,MEMORY,250000,population))
        decimal_draws.append(forecast(k,192*10**9//2**20,None,population))

    def cost_range(draws):
        proofs = [c["proofs"] for c in draws]
        proving = sorted(c["proving_hours"] for c in draws)
        wall = sorted(c["end_to_end_hours"] for c in draws)
        return dict(proof_count_range=[min(proofs),max(proofs)],
                    proving_hours_range=[proving[1],proving[-2]],
                    end_to_end_range=[wall[1],wall[-2]])

    result = dict(input_sha256=binary_identity(census),g6_packing_percent=packed_scale,
                  g6_singleton_percent=single_scale,locally_measured_whole=len(measured),
                  reused_local_fits=len(prior_fits.keys()-measured), modeled_local_fits=len(modeled),
                  evidenced=names(floor),modeled_with_measured_blockers=names(model),
                  projected=median,conditional_95_predictive_interval=interval,
                  uniform_prior_sensitivity=dict(median=uniform,interval=uniform_interval),
                  actually_proved_joined_init=proved_count,
                  strata={k:dict(uncertain=len(p),successful=x,screened=n) for k,(p,x,n) in strata.items()},
                  cost=cost,high_memory_cost=high,decimal_192gb_cost=decimal_high,extra_recording_seconds=cost["extra_recording_seconds"],
                  projection_end_to_end_hours=cost["end_to_end_hours"],
                  high_memory_end_to_end_hours=high["end_to_end_hours"],
                  decimal_192gb_all_reachable=dict(names=names(reachable),cost=full_cost),
                  decimal_192gb_range=cost_range(decimal_draws), **cost_range(draws))
    if check:
        if read(output)!=result:
            raise ValueError("G7 forecast differs from archived count")
    else:
        save(output,result)
    print(json.dumps(result))


def count_strict(check=False, historical=False):
    import collections
    import random
    import statistics
    census = ROOT / "docs/reports/init-row-census/g7/units.ndjson.gz"
    use_census = census.exists() and not historical
    units, graph = graph_inputs()
    design = read(REPORT/"sampling.json")
    sample = read(REPORT/"sample.json.gz")
    outcomes = {int(i):o for i,o in sample["units"].items()}
    outcomes.update({o["index"]:o for path in REPORT.glob("unit-*.json") if (o:=read(path))})
    first_pass = {"sample":[]} if historical else read(RECORDER_REPORT/"first-pass-selection.json")
    if not historical:
        repeat_ids = {22756,26605,13263}
        repeat_ids.update(i for i,o in outcomes.items() if o.get("limiting_operation") in
                          ("wall-seconds","cut search deadline"))
        repeats = read(RECORDER_REPORT/"outcomes.json.gz")
        for i, observation in repeats.items():
            assert int(i) == observation["index"] == observation["recorder"]["index"]
            outcomes[int(i)] = observation
        additional = read(RECORDER_REPORT/"extension.json")
        draw_rng = random.Random(additional["seed"])
        for label, draws in additional["strata"].items():
            frame = design["strata"][label]
            remaining = sorted(set(frame["population"])-set(frame["sample"]))
            assert draws == draw_rng.sample(remaining,len(draws))
            frame["sample"].extend(draws)
            repeat_ids.update(draws)
        repeat_ids.update(first_pass["sample"])
        assert repeat_ids==set(map(int,repeats)), "incomplete G6 screen"
    pins = read(REPORT/"inputs.json")["pins"]
    recorded_key = ROOT/pins["path"]
    key_record = hashlib.sha256(recorded_key.read_bytes()).hexdigest()
    if key_record != pins["sha256"]:
        raise ValueError("key record differs from the measured production keys")
    for o in outcomes.values():
        if o.get("native") and o.get("expected_key_record_sha256")!=key_record:
            raise ValueError("unexpected key-record label for a fitted unit")
        if "publication_file" in o:
            o["publication"] = read(REPORT/o["publication_file"])
        pub = o.get("publication",{})
        if pub.get("planned_names_from_empty"):
            raw = gzip.decompress((ROOT/pub["manifest"]).read_bytes())
            assert hashlib.sha256(raw).hexdigest()==pub["manifest_sha256"]
            manifest = json.loads(raw)
            entries = [entry for batch in manifest["batches"] for entry in batch]
            assert manifest["before"]==["empty"]
            assert pub["planned_names_from_empty"]==[e["name"] for e in entries]
            assert [a for a,_ in pub["planned_interfaces"]]==[e["address"] for e in entries]
            if pub.get("verified_members"):
                assert pub["verified_members"]==[e["address"] for e in entries]
                assert pub["verified_names"]==pub["planned_names_from_empty"]
                by_name = {e["name"]:e["address"] for e in entries}
                checks = pub["target_checks"]
                assert checks and all(c["before_basis"]=="empty" and c["conditional"] is False
                                      and c["root"]==manifest["after_root"] and c["address"]==by_name[name]
                                      for name,c in checks.items())
    expected = set(design["ranked"]+design["paired_ranking"]+[22756,26605,13263])
    if not historical:
        frozen_frame = REPORT/"g4-evidence-index.ndjson.gz"
        assert hashlib.sha256(frozen_frame.read_bytes()).hexdigest()==first_pass["frame_file_sha256"]
        with gzip.open(frozen_frame,"rt") as src:
            population = sorted(r["index"] for r in map(json.loads,src)
                                if r["evidence"]=="historical first-pass replay only")
        assert len(population)==first_pass["frame_units"]
        assert random.Random(first_pass["seed"]).sample(population,50)==first_pass["sample"]
    for i in first_pass["sample"]:
        old = units[i]
        current = outcomes[i]
        assert old["class"] == "ok"
        if current["recorder"]["class"] == "ok":
            assert current["recorder"]["export_root"] == old["export_root"]
        assert i not in expected
        expected.add(i)
    expected.update(i for stratum in design["strata"].values() for i in stratum["sample"])
    if set(outcomes)!=expected:
        raise ValueError("count requires final records for the prespecified selection")
    for i,o in outcomes.items():
        graph[i] = sorted(set(graph[i]) | set(o.get("replayed_dependencies",[])))
    def closed(admissible):
        accepted = set()
        for i in sorted(units):
            if i in admissible and all(d in accepted for d in graph[i]):
                accepted.add(i)
        return accepted
    def members(accepted):
        return sum(len(units[i]["members"]) for i in accepted)
    baseline = {i for i,r in units.items() if r["class"]=="ok"}
    # The static cost model is only used in the projection.
    baseline = {i for i in baseline if units[i]["rule_rows"]<=250000 and
                estimated_cells(units[i]["rule_rows"],units[i]["store_rows"]["expressions"])*112
                <= (MEMORY-1700)*1048576}
    successes = {i for i,o in outcomes.items() if o.get("native") and
                 prune_estimate(len(o["native"]["pieces"]))["fits"]}
    fixed = (baseline-set(outcomes)) | successes
    prior = read(REPORT/"prefix.json")
    assert all(b.get("expected_key_record_sha256")==key_record for b in prior if "measured" in b)
    pinned = {tuple(a):(name,tuple(c)) for name,a,c in read(REPORT/"importer-interfaces.json.gz")}
    for batch in prior:
        if "measured" in batch:
            assert len(batch["measured"]["pieces"])==1
            names = {pinned[tuple(a)][0] for a in batch["measured"]["exports"]}
            assert names=={name for i in batch["indices"] for name in units[i]["members"]}
    for i in successes:
        native_result = outcomes[i]["native"]
        expected_class = "fits one proof" if len(native_result["pieces"])==1 else "splits and fits K"
        assert outcomes[i]["classification"]==expected_class
        assert {pinned[tuple(a)][0] for a in native_result["exports"]}==set(units[i]["members"])
    interfaces = {}
    for m in [b["measured"] for b in prior if "measured" in b]+[o["native"] for o in outcomes.values() if "native" in o]:
        assert m["pieces"] and all(
            p["cost"]["rows"]<=250000 and p["cost"]["padded_cells"]*112<=(MEMORY-1700)*1048576
            for p in m["pieces"])
        for addresses,commitments in [(m["imports"],m["import_cores"]),(m["exports"],m["export_cores"])]:
            for addr,core in zip(addresses,commitments,strict=True):
                if pinned.get(tuple(addr),(None,None))[1]!=tuple(core):
                    raise ValueError("measured interface differs from pinned importer")
                if interfaces.setdefault(tuple(addr),tuple(core)) != tuple(core):
                    raise ValueError("incompatible core at a shared declaration address")
    planned_names = set()
    available_addresses, evidenced = set(),set()
    for o in outcomes.values():
        pub = o.get("publication",{})
        names = pub.get("planned_names_from_empty",[])
        entries = pub.get("planned_interfaces",[])
        for name,(address,core) in zip(names,entries,strict=True):
            addr,core = tuple(address),tuple(core)
            if interfaces.setdefault(addr,core) != core:
                raise ValueError(f"packed plan disagrees with measured core for {name}")
            available_addresses.add(addr)
            planned_names.add(name)
    planned = {i for i,r in units.items() if set(r["members"])<=planned_names}
    assert members(planned)==len(planned_names)
    evidenced.update(planned)
    for b in sorted((b for b in prior if "measured" in b),key=lambda b:b["batch"]):
        m = b["measured"]
        ids = set(b["indices"])
        if all(tuple(a) in available_addresses for a in m["imports"]) and all(
                set(graph[i]) <= evidenced|ids for i in ids):
            assert len(m["export_cores"]) == members(ids)
            available_addresses.update(map(tuple,m["exports"]))
            evidenced.update(ids)
    for i in sorted(successes-evidenced):
        m = outcomes[i]["native"]
        if all(tuple(a) in available_addresses for a in m["imports"]) and set(graph[i])<=evidenced:
            assert len(m["export_cores"]) == len(units[i]["members"])
            available_addresses.update(map(tuple,m["exports"]))
            evidenced.add(i)
    proved = {tuple(a) for o in outcomes.values()
              for a in o.get("publication",{}).get("verified_members",[])}
    proven_names = {name for o in outcomes.values() for name in o.get("publication",{}).get("verified_names",[])}
    assert len(proven_names)==len(proved) and proven_names<=planned_names
    evidenced.update(i for i,r in units.items() if set(r["members"])<=proven_names)
    fixed |= evidenced
    measured_graph = closed(fixed)
    whole = {i for i in successes if len(outcomes[i]["native"]["pieces"])==1}
    current_whole = closed((baseline-set(outcomes))|whole)
    prior_deadlines = {i for i in whole if units[i]["sub_class"]=="wall-seconds"}
    counted = baseline-(set(outcomes)-whole)
    attribution = {}
    for label, additional in [
            ("first_pass",set()),("whole_after_row_or_memory_cap",whole-prior_deadlines),
            ("whole_after_recorder_deadline",prior_deadlines),
            ("other_current_packed_evidence",evidenced-successes),
            ("measured_split",successes-whole)]:
        counted |= additional
        attribution[label] = members(closed(counted))
    def outcome_class(o):
        if o["classification"]=="recorder failure":
            return "recorder "+o["recorder"]["sub_class"]
        if o["classification"]=="other failure" and o.get("limiting_operation")=="cut search deadline":
            return "cut search deadline"
        return o["classification"]
    classified = collections.defaultdict(list)
    for i,o in sorted(outcomes.items()):
        classified[outcome_class(o)].append(i)
    all_units = set(units)
    blocked_if_others_fit = {
        label:59979-members(closed(all_units-(set(indices)-fixed)))
        for label,indices in classified.items()
        if any(i not in fixed for i in indices)}
    # Compress equal blocker sets. Every shared failed ancestor blocks its
    # entire downstream closure in a draw.
    strata = {}
    for cap,s in design["strata"].items():
        random_sample = s["sample"]
        unseen = sorted(set(s["population"])-set(outcomes))
        assert len(unseen)+len(random_sample)==s["size"]
        strata[cap] = (unseen,sum(i in successes for i in random_sample),len(random_sample))
    ids = {i:j for j,i in enumerate(i for pop,_,_ in strata.values() for i in pop)}
    ancestors = {}
    weights = collections.Counter()
    for i in sorted(units):
        mask = 0 if i in fixed else (1<<ids[i] if i in ids else -1)
        for d in graph[i]:
            mask |= ancestors[d]
        ancestors[i] = mask
        if mask>=0:
            weights[mask] += len(units[i]["members"])
    rng = random.Random(design["seed"]+1)
    def predictive(draw_rng, prior_shape):
        draws = []
        for _ in range(1000):
            missing = 0
            for pop,x,n in strata.values():
                probability = draw_rng.betavariate(x+prior_shape,n-x+prior_shape)
                for i in pop:
                    if draw_rng.random()>probability:
                        missing |= 1<<ids[i]
            draws.append((sum(w for mask,w in weights.items() if not mask&missing),missing))
        return sorted(draws)
    predictions = predictive(rng,.5)
    uniform = predictive(random.Random(design["seed"]+1),1)
    # Some prerequisites were measured inside executable packed groups only.
    # Their membership is known, but a missing singleton cost needs a donor
    # for the independent repacking forecast.
    costs = dict(outcomes)
    missing_costs = sorted(i for i in measured_graph
                           if not units[i]["rule_rows"] and not costs.get(i,{}).get("native"))
    packed_donors = {}
    for i in missing_costs:
        donor = rng.choice(sorted(successes))
        packed_donors[i] = donor
        costs[i] = outcomes[donor]
    # Packing receives the sum of singleton sizes. A second calculation
    # uses terms measured *after* the packed stores have been shared.
    calibration_batches = []
    for batch in prior:
        if "measured" not in batch:
            continue
        source = batch["measured"]["unsplit"]
        cells = source["cost"]["padded_cells"]
        packed = estimated_cells(source["cost"]["rows"],source["terms"])
        singleton_rows = singleton_terms = 0
        largest = 0
        for i in batch["indices"]:
            native = costs.get(i,{}).get("native")
            if native:
                assert len(native["pieces"])==1
                piece = native["pieces"][0]
                singleton_rows += piece["cost"]["rows"]
                singleton_terms += piece["terms"]
                largest = max(largest,piece["cost"]["padded_cells"])
            else:
                singleton_rows += units[i]["rule_rows"]
                singleton_terms += units[i]["store_rows"]["expressions"]
        forecast = max(largest,estimated_cells(singleton_rows,singleton_terms))
        calibration_batches.append(dict(batch=batch["batch"],measured_cells=cells,
            packed_rows=source["cost"]["rows"],packed_terms=source["terms"],packed_estimate=packed,
            singleton_rows=singleton_rows,singleton_terms=singleton_terms,forecast_estimate=forecast))
    forecast_ratios = [b["measured_cells"]/b["forecast_estimate"] for b in calibration_batches]
    layout_ratios = [b["measured_cells"]/b["packed_estimate"] for b in calibration_batches]
    singleton_ratios = []
    for observation in outcomes.values():
        if "native" in observation:
            source = observation["native"]["unsplit"]
            layout = source["cost"]
            singleton_ratios.append(layout["padded_cells"]/estimated_cells(layout["rows"],source["terms"]))
    singleton_percent = round(100*statistics.median(singleton_ratios))
    packed_percent = round(100*statistics.median(forecast_ratios))
    layout_percent = round(100*statistics.median(layout_ratios))
    groups = packing(measured_graph,graph,units,costs,packed_percent,singleton_percent)
    predicted,missing = predictions[500]
    allowed = {i for i,m in ancestors.items() if m>=0 and not m&missing}
    assert members(allowed)==predicted
    def borrow_costs(draw_rng, bootstrap=False):
        imputed = dict(costs)
        for stratum in design["strata"].values():
            donors = [i for i in stratum["sample"] if i in successes]
            if bootstrap and donors:
                donors = draw_rng.choices(donors,k=len(donors))
            # An all-censored stratum can only borrow from other recoveries.
            donors = donors or sorted(successes)
            for i in sorted(set(stratum["population"]) & allowed - set(outcomes)):
                imputed[i] = outcomes[draw_rng.choice(donors)]
        return imputed

    imputed = borrow_costs(rng)
    measured_prunes = {}
    calibrations = [o.get("publication",{}) for o in outcomes.values()]
    for pub in calibrations:
        if pub.get("proof_sha256"):
            prunes = {int(pr["node"]) for pr in pub["prunes"]}
            for job in pub["jobs"]:
                if job["stage"]=="join" and job["index"] in prunes and job["created"]:
                    measured_prunes[(pub["proof_sha256"],job["index"])] = job["seconds"]
    prune_seconds = statistics.median(measured_prunes.values()) if measured_prunes else 18.6
    projected_cost = estimate_cost(packing(allowed,graph,units,imputed,packed_percent,singleton_percent),prune_seconds)
    # These nine units were seen inside ordinary batches. Vary only their
    # donors to measure the effect of imputing a split or a large singleton.
    donor_rng = random.Random(design["seed"]+2)
    whole_donors = {i:donor_rng.choice(sorted(whole)) for i in missing_costs}
    alternate = {**imputed,**{i:outcomes[d] for i,d in whole_donors.items()}}
    sensitivity = estimate_cost(packing(allowed,graph,units,alternate,packed_percent,singleton_percent),prune_seconds)
    projected_cost["packed_only_donors"] = packed_donors
    projected_cost["whole_donor_sensitivity"] = dict(donors=whole_donors,
        proofs=sensitivity["proofs"],proving_hours=sensitivity["proving_hours"],rule_rows=sensitivity["rule_rows"])
    calibration = read(REPORT/"planning-300.json")
    measured_rows = calibration["rows"]
    per_unit = max(0,(calibration["seconds"]-16.8-.000055*measured_rows)/calibration["units"])
    cut_seconds = sum(imputed[i]["native"].get("glue_seconds_including_cut",0)
                      for i in allowed if i in imputed and "native" in imputed[i])
    # The historical row slope does not capture search time on difficult
    # low-row recordings. Charge the observed excess for one singleton pass.
    recorder_excess = 0
    for i in allowed:
        if i not in imputed or not imputed[i].get("native"):
            continue
        observation = imputed[i]["recorder"]
        row_charge = per_unit+.000055*observation["rule_rows"]
        recorder_excess += max(0,observation["wall_seconds"]-row_charge)
    extra_planning = (per_unit*len(allowed)+cut_seconds+recorder_excess)/3600
    projected_cost["packed_only_cost_donors"] = missing_costs
    projected_cost["extra_planning_hours"] = extra_planning
    projected_cost["cut_search_and_glue_hours"] = cut_seconds/3600
    projected_cost["excess_singleton_recording_hours"] = recorder_excess/3600
    projected_cost["planning_and_pipeline_hours"] = projected_cost["planning_pipeline_hours_excluding_cut_search"]+extra_planning
    if not historical:
        # Hold the reachable population and extra planning allowance fixed.
        # Independent streams preserve the coverage and central cost draws.
        draws = []
        for seed in range(1,31):
            borrowed = borrow_costs(random.Random(seed),bootstrap=True)
            batches = packing(allowed,graph,units,borrowed,packed_percent,singleton_percent)
            cost = estimate_cost(batches,prune_seconds)
            draws.append(dict(seed=seed,proofs=cost["proofs"],proving_hours=cost["proving_hours"],
                end_to_end_hours=cost["planning_pipeline_hours_excluding_cut_search"]+extra_planning))
        proof_counts = sorted(draw["proofs"] for draw in draws)
        hours = {}
        for metric in ("proving_hours","end_to_end_hours"):
            values = sorted(draw[metric] for draw in draws)
            hours[metric] = dict(second=values[1],median=statistics.median(values),penultimate=values[-2])
        projected_cost["stratified_donor_bootstrap"] = dict(draws=draws,
            fixed_extra_planning_hours=extra_planning, hours=hours,
            proofs=dict(minimum=proof_counts[0],median=statistics.median(proof_counts),maximum=proof_counts[-1]))
    # Sensitivity of the packed model under the original singleton policy.
    # The central forecast above treats one-unit batches separately.
    calibrated = {}
    for scale in sorted({100,130,layout_percent,145}):
        cost = estimate_cost(packing(allowed,graph,units,imputed,scale),prune_seconds)
        calibrated[str(scale)] = dict(logical_batches=cost["logical_batches"],proofs=cost["proofs"],
            proving_hours=cost["proving_hours"],
            planning_and_pipeline_hours=cost["planning_pipeline_hours_excluding_cut_search"]+extra_planning)
    projected_cost["packed_model_percent_sensitivity"] = calibrated
    projected_cost["packed_model_calibration"] = dict(percent=packed_percent,
        measured_batches=len(calibration_batches),median=statistics.median(forecast_ratios),
        minimum=min(forecast_ratios),maximum=max(forecast_ratios),
        packed_layout_percent=layout_percent,packed_layout_median=statistics.median(layout_ratios),
        packed_layout_minimum=min(layout_ratios),packed_layout_maximum=max(layout_ratios),
        singleton_percent=singleton_percent,measured_singletons=len(singleton_ratios),
        singleton_median=statistics.median(singleton_ratios),batches=calibration_batches)
    def namespace(i):
        name = units[i]["name"]
        return name.split(".0.")[0] if name.startswith("_private.") else ".".join(name.split(".")[:2])
    clustered = []
    for _ in range(500):
        missing = 0
        for pop,x,n in strata.values():
            probability = rng.betavariate(x+.5,n-x+.5)
            draws = {}
            for i in pop:
                key = namespace(i)
                if key not in draws:
                    draws[key] = rng.random()
                if draws[key]>probability:
                    missing |= 1<<ids[i]
        clustered.append(sum(weight for mask,weight in weights.items() if not mask&missing))
    clustered.sort()
    if historical:
        # Reuse the original selection, donor sequence and closure. Only
        # the cost calibration and the alternate prior are new observations.
        result = dict(evidenced=members(evidenced),projected=predicted,
            conditional_95_predictive_interval=[predictions[25][0],predictions[974][0]],
            uniform_prior_sensitivity=dict(median=uniform[500][0],interval=[uniform[25][0],uniform[974][0]]),
            actually_proved_joined_init=len(proved),projected_cost=projected_cost)
        dest = RECORDER_REPORT/"g4-recalibration.json"
        if check:
            assert dest.read_bytes()==(json.dumps(result,indent=2)+"\n").encode()
        else:
            save(dest,result)
        print(json.dumps(result))
        return
    prefix_ids = {i for b in prior if "measured" in b for i in b["indices"]}
    by_stratum = {i:s for s,frame in design["strata"].items() for i in frame["population"]}
    coverage_reasons = collections.Counter()
    index_path = REPORT/"evidence-index.ndjson.gz"
    encoded_index = io.BytesIO()
    with gzip.GzipFile(filename="",fileobj=encoded_index,mode="wb",mtime=0) as binary, io.TextIOWrapper(binary,encoding="utf-8") as dest:
        for i,unit in sorted(units.items()):
            origin = []
            if i in prefix_ids:
                origin.append("current packed prefix replay")
            if i in planned:
                origin.append("current strict plan from E")
            if i in successes:
                origin.append("current native replay and K fit")
            stratum = by_stratum.get(i,"certainty" if i in expected else None)
            if i in evidenced:
                reason = "closed replay and fit"
            elif i in successes:
                reason = "locally fitted with unconfirmed prerequisites"
            elif i in outcomes:
                reason = outcome_class(outcomes[i])
            elif i in baseline:
                reason = "historical first-pass replay only"
            else:
                reason = "unmeasured capped unit"
            coverage_reasons[reason] += len(unit["members"])
            row = dict(index=i,first_pass=unit["sub_class"],current=origin,stratum=stratum,
                       public_members=len(unit["members"]),evidence=reason,
                       representative_projected_root=i in allowed,
                       verified_from_empty=all(n in proven_names for n in unit["members"]))
            dest.write(json.dumps(row,separators=(",",":"))+"\n")
    if check or use_census:
        if encoded_index.getvalue()!=index_path.read_bytes():
            raise ValueError("archived evidence index differs from recomputation")
    else:
        temporary = index_path.with_suffix(".tmp")
        temporary.write_bytes(encoded_index.getvalue())
        temporary.replace(index_path)
    inputs = {UNITS,GRAPH,REPORT/"inputs.json",recorded_key,REPORT/"sampling.json",REPORT/"sample.json.gz",
              REPORT/"prefix.json",REPORT/"planning-300.json",REPORT/"importer-interfaces.json.gz"}
    inputs.update(REPORT.glob("unit-*.json"))
    inputs.add(REPORT/"g4-evidence-index.ndjson.gz")
    inputs.update(RECORDER_REPORT/name for name in ("outcomes.json.gz","extension.json","first-pass-selection.json"))
    for o in outcomes.values():
        if "publication_file" in o:
            inputs.add(REPORT/o["publication_file"])
        if "manifest" in o.get("publication",{}):
            inputs.add(ROOT/o["publication"]["manifest"])
    result = dict(total=59979,historical_s2=37397,historical_s3=37664,
                  input_sha256={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(inputs)},
                  simulation=dict(python=platform.python_version(),seed=design["seed"]+1,
                                  independent_draws=1000,namespace_draws=500),
                  evidenced=members(evidenced),evidenced_units=sorted(evidenced),
                  projected=predicted,conditional_95_predictive_interval=[predictions[25][0],predictions[974][0]],
                  uniform_prior_sensitivity=dict(median=uniform[500][0],interval=[uniform[25][0],uniform[974][0]]),
                  static_upper_all_untried_fit=sum(weights.values()),projected_cost=projected_cost,
                  namespace_sensitivity=dict(median=clustered[250],interval=[clustered[12],clustered[487]]),
                  current_interface_addresses=len(interfaces),untried_capped=len(set(ids)-fixed),
                  outside_individual_screen=len(ids),packed_without_individual_screen=sorted(set(ids)&fixed),
                  class_indices=classified,conditional_attribution=attribution,
                  blocked_by_class_if_all_others_fit=blocked_if_others_fit,
                  evidence_by_declarations=coverage_reasons,
                  current_prefix_members=members(prefix_ids),
                  union_of_prefix_and_plans=members(prefix_ids|planned),
                  evidenced_in_hard_plans=members(planned),actually_proved_joined_init=len(proved),modeled_with_measured_blockers=members(measured_graph),
                  modeled_with_whole_recoveries=members(current_whole),classes=dict(collections.Counter(outcome_class(o) for o in outcomes.values())),
                  repacked_measured_scenario=estimate_cost(groups,prune_seconds),
                  stratum_counts={s:dict(unsampled=len(p),known_packed=len(set(p)&fixed),
                                         success=x,drawn=n) for s,(p,x,n) in strata.items()})
    if check or use_census:
        if (json.dumps(result,indent=2)+"\n").encode()!=(REPORT/"count.json").read_bytes():
            raise ValueError("archived count differs from recomputation")
    else:
        save(REPORT/"count.json",result)
    if use_census:
        count_census(census,units,graph,outcomes,evidenced,design,projected_cost,len(proved),check)
    else:
        print(json.dumps({k:v for k,v in result.items() if k!="evidenced_units"}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--measure-prefix",action="store_true")
    mode.add_argument("--measure-interfaces",action="store_true")
    mode.add_argument("--audit-publications",action="store_true")
    mode.add_argument("--audit-early-fits",action="store_true")
    mode.add_argument("--build-tools",action="store_true")
    mode.add_argument("--measure-sample",action="store_true")
    mode.add_argument("--small",action="store_true")
    mode.add_argument("--indices")
    mode.add_argument("--count-strict",action="store_true")
    mode.add_argument("--calibrate-g4",action="store_true",help="Apply the packed calibration to the original G4 sample")
    parser.add_argument("--recording",type=Path,help="Reuse a completed raised-cap scan directory and its certificates")
    parser.add_argument("--resume",type=Path,help="Resume a completed target plan or a checkpointed native sample")
    parser.add_argument("--strict",action="store_true")
    parser.add_argument("--check",action="store_true",help="Compare --count-strict outputs byte for byte without writing")
    args = parser.parse_args()
    os.environ["RAYON_NUM_THREADS"] = "8"
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
    folder = WORK / stamp
    if args.check and not (args.count_strict or args.calibrate_g4):
        parser.error("--check requires --count-strict or --calibrate-g4")
    if args.count_strict or args.calibrate_g4:
        count_strict(args.check,args.calibrate_g4)
        return 0
    if args.build_tools:
        build_tools()
        return 0
    receipt = WORK/"build-identity.json"
    recorded = read(receipt).get("binaries",{}) if receipt.exists() else {}
    if not recorded or any(not (ROOT/path).is_file() or binary_identity(ROOT/path)!=digest
                           for path,digest in recorded.items()):
        build_tools()
    if args.measure_interfaces:
        audit_interfaces(folder)
        return 0
    if args.audit_publications:
        audit_publications(folder)
        return 0
    if args.audit_early_fits:
        audit_early_fits(folder)
        return 0
    if args.small:
        if not args.strict:
            parser.error("--small requires --strict")
        result = publication(folder,ROOT/"tests/lean/PhaseA.ndjson",
                             ROOT/"crates/vlean-plan/tests/data/phase-a.ndjson",
                             ["baseP","baseProof","useAxiom"],"useAxiom",4,180)
        save(REPORT/"small.json",result)
        print(json.dumps({k:v for k,v in result.items() if k != "jobs"}))
        required = [[{"str":"baseP"}],[{"str":"baseProof"}]]
        return int(not result.get("verified_members") or not result["mixed_import_batches"] or
                   sorted(result["verifier_result"]["axiom_bound"],key=str)!=sorted(required,key=str))
    if args.indices and args.strict:
        if args.resume and args.recording:
            parser.error("choose either a prior recording or a completed plan")
        hard_cases(args.resume.resolve() if args.resume else folder,
                   list(dict.fromkeys(map(int,args.indices.split(",")))),
                   args.recording.resolve() if args.recording else None, bool(args.resume))
        return 0
    if args.measure_prefix:
        with machine_slot():
            prefix_evidence(folder)
        return 0
    if args.measure_sample:
        design = choose_sample()
        save(REPORT/"sampling.json",design)
        selection = list(dict.fromkeys(design["ranked"]+design["paired_ranking"]+[i for s in design["strata"].values() for i in s["sample"]]))
        results, recorder = {}, []
        if args.resume:
            folder = args.resume.resolve()
            previous = read(folder/"sample-checkpoint.json")
            results = {int(i):o for i,o in previous["units"].items()}
            recorder = previous["recorder"]
            assert set(results)==set(selection[:len(results)])
        # Short groups give the proof pipeline a chance to acquire the machine
        # between groups, and preserve the completed measurements on interruption.
        for start in range(0,len(selection),12):
            group = selection[start:start+12]
            if all(i in results for i in group):
                continue
            sample_folder = folder/f"sample-{start}"
            if sample_folder.exists():
                # Preserve a partially completed group when resuming.
                sample_folder = folder/f"sample-{start}-{stamp}"
            with machine_slot():
                chunk,run = native(sample_folder,group,seconds=240,
                                   jobs=5,cut_seconds=120,cutters=3)
            results.update(chunk)
            recorder.append(run)
            save(folder/"sample-checkpoint.json",dict(units=results,recorder=recorder))
        units,graph = graph_inputs()
        add_replayed_dependencies(folder,graph,units,results)
        save_sample(folder,results,recorder)
        return 0
    parser.error("select a measurement mode")


if __name__ == "__main__":
    raise SystemExit(main())
