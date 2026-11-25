#!/bin/bash
set -euo pipefail
run=${1:?fresh output directory}
rows=${VLEAN_ROWS:-80}
case "$rows" in
  80) root="[1141441636,859105665,791243231,988221527,475855440,1053392226,1568144168,460254392]" ;;
  48) root="[1640930562,1211316801,1815440867,809270436,1025521098,1957724938,453489086,340768352]" ;;
  *) exit 2 ;;
esac
b="${VLEAN_BIN:-$PWD/target/release}"
in=tests/lean/PhaseA.ndjson
export RAYON_NUM_THREADS=16
export VLEAN_TRACE_TIMINGS=1
export GLIBC_TUNABLES=${GLIBC_TUNABLES-glibc.malloc.hugetlb=1}
mkdir "$run"
/usr/bin/time -f '%e %M %U %S' -o "$run/plan.time" "$b/vlean-plan" plan "$in" "$run" --strict --rows "$rows" --memory-mib 10240 --coverage crates/vlean-plan/tests/data/phase-a.ndjson >"$run/plan.log"
/usr/bin/time -f '%e %M %U %S' -o "$run/run.time" timeout -k 5 590 "$b/vlean-plan" run "$in" "$run" >"$run/run.log"
read -r batch entry < <(python3 - "$run/manifest.json" <<'PYTHON'
import json, sys
for batch, entries in enumerate(json.load(open(sys.argv[1]))['batches']):
    for index, entry in enumerate(entries):
        if entry['name'] == 'useAxiom':
            print(batch, index)
PYTHON
)
"$b/vlean-plan" opening "$run/manifest.json" "$batch" "$entry" >"$run/opening.json"
cat >"$run/policy.json" <<JSON
{"root":$root,"theorem":[{"str":"useAxiom"}],"allowed_axioms":[[{"str":"baseP"}],[{"str":"baseProof"}]],"before":[]}
JSON
/usr/bin/time -f '%e %M %U %S' -o "$run/verify.time" timeout 590 "$b/vlean-verify" --require-unconditional "$in" "$run/policy.json" "$run/opening.json" "$run/final.proof" >"$run/verify.log"
