#!/usr/bin/env python3
"""Cost recorded certificates as they appear, then keep them zstd-compressed.

usage: consume.py CERTDIR COSTS.ndjson [--until-file DONE] [--memory-mib M] [--max-bytes B]

Each certificate `{index}.bin` is measured by census_cost (padded K cells of the
unsplit singleton trace) inside a bounded systemd scope. On success it is
compressed to `{index}.bin.zst` and the uncompressed duplicate is removed.
Certificates larger than --max-bytes, or whose measurement fails, are listed
in COSTS.deferred and left uncompressed for a later run with more memory.
"""
import argparse, json, os, subprocess, time
from pathlib import Path

ROOT = Path("/root/vlean")
BIN = ROOT/"target/release/examples/census_cost"


def run(paths, out, mib, log):
    lst = out.with_suffix(".list")
    lst.write_text("".join(str(p)+"\n" for p in paths))
    stats = out.with_suffix(".time")
    t = time.monotonic()
    p = subprocess.run(["/usr/bin/time", "-o", stats, "-f", "%M", "systemd-run", "--scope", "-q",
                        "-p", f"MemoryMax={mib}M", "-p", "MemorySwapMax=0", "-p", "RuntimeMaxSec=1800",
                        "env", f"RAYON_NUM_THREADS={os.environ.get('CENSUS_THREADS','4')}", BIN, lst], capture_output=True, text=True)
    elapsed = time.monotonic()-t
    lines = [json.loads(l) for l in p.stdout.splitlines() if l.startswith("{")]
    rows = [l for l in lines if "cert" in l]
    try:
        peak = int(stats.read_text().split()[-1])
    except Exception:
        peak = None
    log.write(json.dumps(dict(n=len(paths), ok=len(rows), exit=p.returncode, seconds=elapsed,
                              peak_rss_kib=peak, scope_mib=mib, stderr=p.stderr[-600:]))+"\n")
    log.flush()
    for r in rows:
        r["batch_size"] = len(paths)
        r["batch_peak_rss_kib"] = peak
    return rows, p.returncode


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("certs", type=Path)
    ap.add_argument("costs", type=Path)
    ap.add_argument("--until-file", type=Path)
    ap.add_argument("--memory-mib", type=int, default=5120)
    ap.add_argument("--max-bytes", type=int, default=150_000_000)
    ap.add_argument("--single-bytes", type=int, default=20_000_000)
    ap.add_argument("--retry-deferred", action="store_true")
    ap.add_argument("--shard", default="0/1", help="K/N: only certificates whose index is K mod N")
    a = ap.parse_args()
    k, n = map(int, a.shard.split("/"))
    tag = "" if n == 1 else f"-{k}"
    deferred_path = a.costs.with_name(a.costs.stem+tag+".deferred")
    deferred = set(json.loads(deferred_path.read_text())) if deferred_path.exists() else set()
    done = set()
    for f in a.costs.parent.glob(a.costs.stem+"*.ndjson"):
        done |= {Path(json.loads(l)["cert"]).name for l in f.read_text().splitlines() if l.strip()}
    if a.retry_deferred:
        deferred = set()
    log = a.costs.with_name(a.costs.stem+tag+".log").open("a")
    out = a.costs.with_name(a.costs.stem+tag+".ndjson").open("a")
    def mine(p):
        return int(p.name.split(".")[0]) % n == k
    while True:
        finished = a.until_file is None or a.until_file.exists()
        # Compress every new certificate at once; costing decompresses one batch at a time.
        for p in a.certs.glob("*.bin"):
            if mine(p):  # no batch of this shard is open here, so any .bin is new or stale
                subprocess.run(["zstd", "-q", "-3", "-f", "--rm", str(p)], check=True)
        sizes = {}
        for z in a.certs.glob("*.bin.zst"):
            name = z.name[:-4]
            if mine(z) and name not in done and name not in deferred:
                sizes[name] = z.stat().st_size*18
        ready = [a.certs/name for name in sorted(sizes, key=sizes.get)]
        if not ready:
            if finished:
                break
            time.sleep(5)
            continue
        small = [p for p in ready if sizes[p.name] <= a.single_bytes][:40]
        if small:
            groups = [small]
        else:
            groups = [[ready[0]]]
        for g in groups:
            if any(sizes[p.name] > a.max_bytes for p in g):
                deferred.update(p.name for p in g)
                deferred_path.write_text(json.dumps(sorted(deferred)))
                continue
            for p in g:
                subprocess.run(["zstd", "-q", "-d", "-f", str(p)+".zst", "-o", str(p)], check=True)
            rows, code = run(g, a.costs.with_name("batch"+tag), a.memory_mib, log)
            got = {Path(r["cert"]).name for r in rows}
            for r in rows:
                out.write(json.dumps(r, separators=(",", ":"))+"\n")
            out.flush()
            for p in g:
                if p.name not in got and len(g) > 1:
                    single, _ = run([p], a.costs.with_name("batch"+tag), a.memory_mib, log)
                    for r in single:
                        out.write(json.dumps(r, separators=(",", ":"))+"\n")
                    out.flush()
                    got |= {Path(r["cert"]).name for r in single}
                if p.name in got:
                    done.add(p.name)
                else:
                    deferred.add(p.name)
                p.unlink()  # the compressed copy stays
            deferred_path.write_text(json.dumps(sorted(deferred)))
    print(json.dumps(dict(done=len(done), deferred=sorted(deferred))))


if __name__ == "__main__":
    main()
