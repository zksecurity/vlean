#!/usr/bin/env python3
"""Pass 2: re-record units that hit a pass-1 limit at raised caps, one recorder worker at a time.

usage: pass2.py OUTDIR INDICES.json [--chunk N] [--private-mib M] [--seconds S] [--max-rows R] [--stop-at EPOCH]

Units are processed in the order given, in chunks (coverage.py itself orders a chunk by index).
After each chunk its certificates are costed one at a time by census_cost in a scope
sized for the trace, then kept zstd-compressed.
"""
import argparse, json, subprocess, time
from pathlib import Path

ROOT = Path("/root/vlean")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out", type=Path)
    ap.add_argument("indices", type=Path)
    ap.add_argument("--chunk", type=int, default=6)
    ap.add_argument("--private-mib", type=int, default=12288)
    ap.add_argument("--seconds", type=int, default=900)
    ap.add_argument("--max-rows", type=int, default=1 << 28)
    ap.add_argument("--cost-mib", type=int, default=19456)
    ap.add_argument("--stop-at", type=float, default=None)
    a = ap.parse_args()
    order = json.loads(a.indices.read_text())
    a.out.mkdir(parents=True, exist_ok=True)
    done = set()
    for d in sorted(a.out.glob("c*/scan/units.ndjson")):
        done |= {json.loads(l)["index"] for l in d.read_text().splitlines() if l.strip()}
    todo = [i for i in order if i not in done]
    n = len(list(a.out.glob("c*")))
    while todo:
        if a.stop_at and time.time() > a.stop_at:
            print(json.dumps(dict(stopped="time budget", remaining=todo)), flush=True)
            (a.out/"remaining.json").write_text(json.dumps(todo))
            return
        chunk, todo = todo[:a.chunk], todo[a.chunk:]
        c = a.out/f"c{n:03d}"
        n += 1
        c.mkdir()
        (c/"indices.json").write_text(json.dumps(sorted(chunk)))
        ws = a.private_mib+2048
        t = time.monotonic()
        p = subprocess.run(["/usr/bin/time", "-o", c/"scope.time", "-f", "%M %e", "systemd-run", "--scope", "-q",
                            "-p", f"MemoryMax={ws+1024}M", "-p", "MemorySwapMax=0", "-p", "Delegate=memory",
                            "-p", f"RuntimeMaxSec={a.seconds*len(chunk)+600}",
                            "python3", ROOT/"scripts/coverage.py", ROOT/"target/c3-native-init.ndjson", c/"scan",
                            "--indices", c/"indices.json", "--keep", c/"certs", "--max-rows", str(a.max_rows),
                            "--private-mib", str(a.private_mib), "--seconds", str(a.seconds), "--jobs", "1",
                            "--working-set-mib", str(ws), "--delegated-memory"],
                           cwd=ROOT, stdout=(c/"record.log").open("w"), stderr=subprocess.STDOUT)
        rec = dict(chunk=c.name, indices=sorted(chunk), exit=p.returncode, seconds=time.monotonic()-t)
        rows = [json.loads(l) for l in (c/"scan/units.ndjson").read_text().splitlines()] if (c/"scan/units.ndjson").exists() else []
        rec["classes"] = {r["index"]: [r["class"], r["sub_class"], r.get("rule_rows"), r.get("wall_seconds"),
                                       r.get("sampled_peak_private_kib")] for r in rows}
        print(json.dumps(rec), flush=True)
        for cert in sorted((c/"certs").glob("*.bin")) if (c/"certs").exists() else []:
            lst = c/f"{cert.stem}.list"
            lst.write_text(str(cert)+"\n")
            q = subprocess.run(["/usr/bin/time", "-o", c/f"{cert.stem}.cost.time", "-f", "%M %e", "systemd-run", "--scope", "-q",
                                "-p", f"MemoryMax={a.cost_mib}M", "-p", "MemorySwapMax=0", "-p", "RuntimeMaxSec=1800",
                                ROOT/"target/release/examples/census_cost", lst], capture_output=True, text=True)
            peak = (c/f"{cert.stem}.cost.time").read_text().split()
            got = [json.loads(l) for l in q.stdout.splitlines() if l.startswith('{"cert"')]
            with (c/"costs.ndjson").open("a") as f:
                for r in got:
                    r["batch_size"], r["batch_peak_rss_kib"] = 1, int(peak[-2]) if len(peak) >= 2 else None
                    f.write(json.dumps(r, separators=(",", ":"))+"\n")
            print(json.dumps(dict(cost=cert.name, exit=q.returncode, peak=peak, cells=got[0]["padded_cells"] if got else None,
                                  err=q.stderr[-300:])), flush=True)
            subprocess.run(["zstd", "-q", "-3", "-f", "--rm", str(cert)], check=True)


if __name__ == "__main__":
    main()
