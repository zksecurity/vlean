#!/usr/bin/env python3
"""Bounded G4 measurements. Run from the checkout containing the Init export."""
import argparse
import datetime
import gzip
import fcntl
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / "target/g-run/g4"
REPORT = ROOT / "docs/reports/judgment-split"
BIN = ROOT / "target/release"
INIT = ROOT / "target/c3-native-init.ndjson"
UNITS = ROOT / "docs/reports/certificate-reuse/init-units.ndjson.gz"
GRAPH = REPORT / "syntactic-dependencies.json.gz"
MEMORY = 10240
RECORD_ROWS = 2097152


def read(path):
    return json.loads(path.read_bytes())


def save(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(obj, indent=2) + "\n")
    tmp.replace(path)


def scope(folder, label, command, seconds, mib, extra=()):
    folder.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    log = folder / (label + ".log")
    stats = folder / (label + ".time")
    args = ["/usr/bin/time", "-o", stats, "-f", "%M", "/usr/bin/systemd-run",
            "--scope", "-q", "-p", f"RuntimeMaxSec={seconds}", "-p", f"MemoryMax={mib}M",
            "-p", "MemorySwapMax=0", *extra, *command]
    with log.open("w") as output:
        p = subprocess.run(args, stdout=output, stderr=subprocess.STDOUT, cwd=ROOT)
    lines = log.read_text(errors="replace").splitlines()
    elapsed = time.monotonic()-start
    return dict(exit=p.returncode, seconds=elapsed, deadline_seconds=seconds, scope_limit_mib=mib,
                deadline_reached=p.returncode!=0 and elapsed>=seconds,
                peak_rss_kib=int(stats.read_text().splitlines()[-1]), log=str(log.relative_to(ROOT)),
                tail=[line[-1500:] for line in lines[-3:]])


def publication(folder, export, coverage, names, target, rows, plan_seconds, expand=None):
    plan = BIN / "vlean-plan"
    run = folder / "proof"
    rec = dict(name=target, record_rows=RECORD_ROWS, proof_rows=rows, memory_mib=MEMORY)
    args = [plan, "plan", export, run, "--coverage", coverage, "--strict",
            "--rows", str(rows), "--record-rows", str(RECORD_ROWS), "--memory-mib", str(MEMORY)]
    for name in names:
        args.extend(["--name", name])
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
    p = read(run / "plan.json")
    manifest = p["manifest"]
    candidates = [(i,j,e) for i,b in enumerate(manifest["batches"])
                  for j,e in enumerate(b) if e["name"] == target]
    if len(candidates) != 1:
        rec["exclusions"] = [x for x in p["excluded"] if x["name"] in names]
        rec["limiting_operation"] = "strict dependency selection"
        return rec
    rec["pieces"] = [dict(batch=int(i), **piece["cost"]) for i,piece in p.get("pieces", {}).items()]
    rec["prunes"] = [dict(node=i, items=len(pr["items"]), path_rows=pr["path_rows"],
                          padded_cells=pr["padded_item_and_path_cells"])
                     for i,pr in p.get("prunes", {}).items()]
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
    with (WORK/"proof.lock").open("a") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        rec["run"] = scope(folder, "run", ["env","G4_PROOF_DEADLINE="+str(int(time.time())+3595),
                            "PATH="+str(wrapper.parent)+":"+os.environ["PATH"],
                            plan, "run", export, run],3600,14336)
    rec["jobs"] = [json.loads(line) for line in (folder/"run.log").read_text().splitlines()
                   if line.startswith("{") and "stage" in json.loads(line)]
    if rec["run"]["exit"]:
        rec["limiting_operation"] = "proof pipeline"
        return rec
    i,j,entry = candidates[0]
    opening = folder/"opening.json"
    with opening.open("w") as out:
        subprocess.run([plan,"opening",run/"manifest.json",str(i),str(j)],stdout=out,check=True)
    # Read component identities and allowed axiom names from the same export.
    allowed = {tuple(a) for a in entry["axioms"]}
    ax_names = {e["name"] for b in manifest["batches"] for e in b if tuple(e["address"]) in allowed}
    policy = folder/"policy.json"
    save(policy,dict(root=manifest["after_root"], theorem=components(export,target),
                     allowed_axioms=[components(export,n) for n in sorted(ax_names)], before=[]))
    rec["verify"] = scope(folder, "verify", [BIN/"vlean-verify","--strict-publication",
                         run/"manifest.json",export,policy,opening,run/"final.proof"],180,10240)
    if rec["verify"]["exit"] == 0:
        rec["verified_members"] = [e["address"] for b in manifest["batches"] for e in b]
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


def native(folder, indices, seconds=240, jobs=3, cut_seconds=120):
    folder.mkdir(parents=True, exist_ok=True)
    save(folder/"indices.json", indices)
    caps = dict(live_rows=RECORD_ROWS, private_mib=3072, wall_seconds=seconds)
    recording = scope(folder, "record", ["python3",ROOT/"scripts/coverage.py", INIT,
                      folder/"scan", "--indices",folder/"indices.json","--keep",folder/"certs",
                      "--max-rows",str(RECORD_ROWS),"--private-mib","3072","--seconds",str(seconds),
                      "--jobs",str(jobs),"--working-set-mib","12288","--delegated-memory"],
                      180+seconds*((len(indices)+jobs-1)//jobs), 14336, ["-p","Delegate=memory"])
    scan = folder/"scan/units.ndjson"
    by_index = {r["index"]:r for r in map(json.loads,scan.read_text().splitlines())} if scan.exists() else {}
    result = {}
    for index in indices:
        record = by_index.get(index)
        unit = dict(index=index, recorder_caps=caps, recorder=record)
        result[index] = unit
        if not record:
            unit.update(classification="other failure",limiting_operation=recording)
        elif record["class"] != "ok":
            unit.update(classification="recorder failure" if record["class"]=="resource-limit" else "other failure",
                        limiting_operation=record["sub_class"])
        else:
            sub = folder/str(index)
            run = scope(sub,"cut",[BIN/"examples/judgment_cut",folder/"certs"/f"{index}.bin",
                                  "250000","--memory-mib",str(MEMORY),"--native"],cut_seconds,8192)
            unit["costing"] = run
            if run["exit"]:
                stage = "cut selection or glue" if any("replayed source:" in s for s in run["tail"]) else "unsplit trace construction or replay"
                unit.update(classification="other failure",limiting_operation=stage)
                if any("no feasible cut" in s or "indivisible" in s for s in run["tail"]):
                    unit["classification"] = "does not split"
                if record["kind"] == "inductive-block" and any("expected" in s for s in run["tail"]):
                    unit["classification"] = "inductive block over budget"
            else:
                measurement = json.loads((sub/"cut.log").read_text().splitlines()[-1])
                assert measurement["export_root"] == record["export_root"]
                unit["native"] = measurement
                if len(measurement["pieces"])>1:
                    unit["prune_model"] = prune_estimate(len(measurement["pieces"]))
                unit["classification"] = "splits and fits K" if len(measurement["pieces"])>1 else "fits one proof"
        save(folder/str(index)/"outcome.json",unit)
    return result, recording


def graph_inputs():
    with gzip.open(UNITS,"rt") as src:
        units = {r["index"]:r for r in map(json.loads,src)}
    with gzip.open(GRAPH,"rt") as f:
        graph = dict(json.load(f)["units"])
    assert set(units) == set(graph) and len(units) == 58547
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
            graph[i] = sorted(set(graph[i])|extra)


def hard_cases(folder, indices):
    units, graph = graph_inputs()
    outcomes, recorder = native(folder/"targets",indices,cut_seconds=360)
    add_replayed_dependencies(folder,graph,units,outcomes)
    coverage = folder/"coverage.ndjson"
    with gzip.open(UNITS,"rb") as src, coverage.open("wb") as out:
        shutil.copyfileobj(src,out)
    owner = {n:i for i,r in units.items() for n in r["members"]}
    def expand(names):
        return {units[j]["name"] for n in names for j in closure(graph,owner[n])}
    for i,u in outcomes.items():
        if "native" in u:
            deps = closure(graph,i)
            u["publication"] = publication(folder/str(i), INIT,coverage,
                                          [units[j]["name"] for j in sorted(deps)],units[i]["name"],
                                          250000,1200,expand)
        save(REPORT/f"unit-{i}.json",u)
        print(i,u["classification"],u.get("publication",{}).get("limiting_operation",u.get("limiting_operation")),flush=True)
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
    prior = ROOT/"target/s4/first3450"
    plan = read(prior/"plan.json")
    assert not plan["assumed"] and plan["manifest"]["before"] == ["empty"]
    batches = {tuple(b["export_tree"]):(i,b) for i,b in enumerate(plan["batches"])}
    rows = []
    for cert in sorted((prior/"certificates").glob("*.bin")):
        d = folder/cert.stem
        run = scope(d,"replay",[BIN/"examples/judgment_cut",cert,"250000",
                                "--memory-mib",str(MEMORY),"--native"],120,8192)
        if run["exit"]:
            rows.append(dict(certificate=cert.name,run=run))
            continue
        native_result = json.loads((d/"replay.log").read_text().splitlines()[-1])
        i,b = batches[tuple(native_result["export_root"])]
        assert native_result["import_cores"] == [x["core"] for x in b["imports"]]
        assert native_result["exports"] == [x["address"] for x in plan["manifest"]["batches"][i]]
        rows.append(dict(batch=i,indices=b["indices"],certificate=cert.name,
                         measured=native_result,run=run))
    save(REPORT/"prefix.json",rows)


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


def packing(available, graph, units, outcomes):
    # Conservative feasible proposals in export order. A multi-piece
    # admission owns all its physical batches. Units include whole blocks.
    groups = []
    pending = []
    rows = expressions = 0
    def close():
        if pending:
            groups.append(dict(units=len(pending),pieces=1,rows=rows))
    for i in sorted(available):
        r = units[i]
        o = outcomes.get(i,{})
        if o.get("native"):
            pieces = o["native"]["pieces"]
            # Reserve a measured singleton in full. Adding it to a modelled
            # batch could cross a power-of-two boundary in an auxiliary AIR.
            close()
            groups.append(dict(units=1,pieces=len(pieces),rows=sum(x["cost"]["rows"] for x in pieces)))
            pending = []
            rows = expressions = 0
            continue
        n = r["rule_rows"]
        e = r["store_rows"]["expressions"]
        total = (rows+n)*160+(expressions+e)*256+1000000
        if rows+n>250000 or 1700+(total*112+1048575)//1048576>MEMORY:
            close()
            pending = []
            rows = expressions = 0
        pending.append(i)
        rows += n
        expressions += e
    close()
    return groups


def count_strict():
    import collections
    import random
    units, graph = graph_inputs()
    design = read(REPORT/"sampling.json")
    sample = read(REPORT/"sample.json")
    outcomes = {int(i):o for i,o in sample["units"].items()}
    outcomes.update({o["index"]:o for path in REPORT.glob("unit-*.json") if (o:=read(path))})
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
                (1000000+160*units[i]["rule_rows"]+256*units[i]["store_rows"]["expressions"])*112
                <= (MEMORY-1700)*1048576}
    successes = {i for i,o in outcomes.items() if o.get("native") and
                 prune_estimate(len(o["native"]["pieces"]))["fits"]}
    fixed = (baseline-set(outcomes)) | successes
    measured_graph = closed(fixed)
    prior = read(REPORT/"prefix.json")
    cores, evidenced = set(),set()
    for b in sorted((b for b in prior if "measured" in b),key=lambda b:b["batch"]):
        m = b["measured"]
        ids = set(b["indices"])
        if all(tuple(c) in cores for c in m["import_cores"]) and all(
                set(graph[i]) <= evidenced|ids for i in ids):
            assert len(m["export_cores"]) == members(ids)
            cores.update(map(tuple,m["export_cores"]))
            evidenced.update(ids)
    for i in sorted(successes-evidenced):
        m = outcomes[i]["native"]
        if all(tuple(c) in cores for c in m["import_cores"]) and set(graph[i])<=evidenced:
            assert len(m["export_cores"]) == len(units[i]["members"])
            cores.update(map(tuple,m["export_cores"]))
            evidenced.add(i)
    proved = {tuple(a) for o in outcomes.values()
              for a in o.get("publication",{}).get("verified_members",[])}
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
    predictions = []
    for _ in range(1000):
        missing = 0
        for pop,x,n in strata.values():
            # Conditional predictive interval, exchangeable Bernoulli outcomes
            # in each cap stratum with a Jeffreys prior on its success rate.
            probability = rng.betavariate(x+.5,n-x+.5)
            for i in pop:
                if rng.random()>probability:
                    missing |= 1<<ids[i]
        predictions.append(sum(w for mask,w in weights.items() if not mask&missing))
    predictions.sort()
    groups = packing(measured_graph,graph,units,outcomes)
    k = sum(b["pieces"] for b in groups)
    split_jobs = sum(1 for b in groups if b["pieces"]>1)
    result = dict(total=59979,historical_s2=37397,historical_s3=37664,
                  evidenced=members(evidenced),evidenced_units=sorted(evidenced),
                  projected=predictions[500],conditional_95_predictive_interval=[predictions[25],predictions[974]],
                  actually_proved_joined_init=len(proved),modeled_with_measured_blockers=members(measured_graph),
                  classes=dict(collections.Counter(o["classification"] for o in outcomes.values())),
                  repacked_measured_scenario=dict(logical_batches=len(groups),kernels=k,links=k,
                                                binary_joins=k-1,prunes=split_jobs),
                  stratum_counts={s:dict(unsampled=len(p),success=x,drawn=n) for s,(p,x,n) in strata.items()})
    save(REPORT/"count.json",result)
    print(json.dumps({k:v for k,v in result.items() if k!="evidenced_units"}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--measure-prefix",action="store_true")
    mode.add_argument("--measure-sample",action="store_true")
    mode.add_argument("--small",action="store_true")
    mode.add_argument("--indices")
    mode.add_argument("--count-strict",action="store_true")
    parser.add_argument("--strict",action="store_true")
    args = parser.parse_args()
    os.environ["RAYON_NUM_THREADS"] = "8"
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
    folder = WORK / stamp
    if args.count_strict:
        count_strict()
        return 0
    if args.small:
        if not args.strict:
            parser.error("--small requires --strict")
        result = publication(folder,ROOT/"tests/lean/PhaseA.ndjson",
                             ROOT/"target/coverage-fixture-PhaseA/units.ndjson",
                             ["idProof"],"idProof",12,180)
        save(REPORT/"small.json",result)
        print(json.dumps({k:v for k,v in result.items() if k != "jobs"}))
        return int(not result.get("verified_members") or len(result["pieces"]) < 2)
    if args.indices and args.strict:
        hard_cases(folder,list(dict.fromkeys(map(int,args.indices.split(",")))))
        return 0
    if args.measure_prefix:
        prefix_evidence(folder)
        return 0
    if args.measure_sample:
        design = choose_sample()
        save(REPORT/"sampling.json",design)
        selection = list(dict.fromkeys(design["ranked"]+design["paired_ranking"]+[i for s in design["strata"].values() for i in s["sample"]]))
        results, recorder = native(folder/"sample",selection,seconds=150,cut_seconds=60)
        units,graph = graph_inputs()
        add_replayed_dependencies(folder,graph,units,results)
        save(REPORT/"sample.json",dict(units=results,recorder=recorder))
        return 0
    parser.error("select a measurement mode")


if __name__ == "__main__":
    raise SystemExit(main())
