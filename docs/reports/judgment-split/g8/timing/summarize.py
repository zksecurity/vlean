"""Check each run and derive non-overlapping wall-clock phases from the backend spans."""
import gzip
import json
from pathlib import Path
import sys

out, archive = map(Path, sys.argv[1:])
raw = []
for unit in (0, 3679, 3949):
    for rep in (1, 2):
        r = json.loads((out / f"{unit}-{rep}.json").read_text())
        assert (r["unit"], r["repetition"], r["verified"]) == (unit, rep, True)
        spans = r["spans"]

        def one(name):
            [(start, end)] = [(a,b) for n,a,b in spans if n == name]
            return start, end

        def elapsed(interval):
            return interval[1] - interval[0]

        def total(name, interval):
            a,b = interval
            return sum(end-start for n,start,end in spans if n == name and a <= start <= end <= b)

        backend = one("stark_prove_excluding_trace")
        commit = one("prover.main_trace_commit")
        rap = one("prove_zerocheck_and_logup")
        frac = one("fractional_sumcheck")
        stack = one("prove_stacked_opening_reduction")
        whir = one("prove_whir_opening_cpu")
        assert backend[0] <= commit[0] < commit[1] <= rap[0] < frac[0] < frac[1] < rap[1] <= stack[0] < stack[1] <= whir[0] < whir[1] <= backend[1]
        # CPU prove_zerocheck_and_logup begins batch sumcheck just after fractional_sumcheck.
        phases = dict(commit=elapsed(commit), logup_gkr=frac[1]-rap[0],
                      batch_constraints=rap[1]-frac[1], stacking=elapsed(stack), whir=elapsed(whir))
        phases["other_prover"] = r["prove_seconds"] - sum(phases.values())
        assert phases["other_prover"] >= 0
        parts = {n:total(n,commit) for n in ("eval_to_coeff_phase","transpose_to_rm","dft_batch","row_hash","digest_layers")}
        assert all(v > 0 for v in parts.values()) and sum(parts.values()) < phases["commit"]
        details = {n:total(n,whir) for n in ("whir_mle_conversion","whir_f_evals_batch","whir_sumcheck","whir_dft_merkle","whir_w_evals_accum")}
        assert all(v > 0 for v in details.values()) and sum(details.values()) < phases["whir"]
        details["after_column_batch"] = whir[1] - one("whir_f_evals_batch")[1]
        r["phases"] = phases
        r["commit_detail"] = parts
        r["whir_detail"] = details
        r["airs_present"] = len(r["tables"])
        print(unit, rep, {k:round(v,3) for k,v in phases.items()})
        raw.append(r)
with archive.open("wb") as file:
    file.write(gzip.compress(("".join(json.dumps(r,separators=(",",":"))+"\n" for r in raw)).encode(),mtime=0))
