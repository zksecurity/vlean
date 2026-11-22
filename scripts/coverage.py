#!/usr/bin/env python3
"""Scan a whole lean4export with the release vlean-coverage worker (Linux, Python 3.11+)."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import contextmanager
import hashlib
import json
import math
import os
from pathlib import Path
import resource
import shlex
import signal
import socket
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time

ROOT = Path(__file__).resolve().parents[1]
CLASSES = ("ok", "uncovered", "recorder-defect", "replay-reject", "resource-limit",
           "kernel-reject", "not-attempted", "air-reject")


def shard(value):
    i, n = map(int, value.split("/"))
    if not 0 <= i < n:
        raise ValueError("expected 0 <= index < count")
    return i, n


def positive(value):
    n = int(value)
    if n <= 0:
        raise ValueError("expected positive integer")
    return n


def configure_child():
    # Match the CLI's deep recursion stack, without starting threads before fork.
    _, hard = resource.getrlimit(resource.RLIMIT_STACK)
    resource.setrlimit(resource.RLIMIT_STACK, (min(1 << 30, hard) if hard >= 0 else 1 << 30, hard))


def memory_tree():
    # Invoked only inside a dedicated systemd scope with Delegate=memory.
    rel = Path("/proc/self/cgroup").read_text().strip().removeprefix("0::/")
    root = Path("/sys/fs/cgroup") / rel
    if (root / "cgroup.procs").read_text().split() != [str(os.getpid())]:
        raise RuntimeError("--delegated-memory requires a dedicated cgroup")
    base = root / "loader"
    base.mkdir()
    (base / "cgroup.procs").write_text(str(os.getpid()))
    (root / "cgroup.subtree_control").write_text("+memory")
    return root


@contextmanager
def server(args, work):
    group = memory_tree() if args.delegated_memory else None
    path = work / "socket"
    command = [os.environ.get("VLEAN_COVERAGE_BINARY", ROOT / "target/release/vlean-coverage"), "--worker", args.input, path, work / "manifest",
               str(args.max_rows), args.keep or "-", "air" if args.air else "native" if args.native_only else "-"]
    process = subprocess.Popen(command, stdout=subprocess.PIPE, text=True, start_new_session=True,
                               preexec_fn=configure_child, env={**os.environ, "RAYON_NUM_THREADS": "1",
                               "VLEAN_COVERAGE_PARENT": str(os.getpid())})
    done = threading.Event()
    rss = [0]
    # A pidfd stays attached to its original process even if Linux recycles the
    # numeric PID. Associate cap observations with the currently dispatched unit.
    active = {}
    active_lock = threading.Lock()

    def monitor():
        while not done.is_set():
            if group:
                rss[0] = max(rss[0], int((group / "memory.peak").read_text()))
            else:
                try:
                    children = Path(f"/proc/{process.pid}/task/{process.pid}/children").read_text().split()
                    total = 0
                    for pid in [process.pid, os.getpid(), *children]:
                        try:
                            smaps = Path(f"/proc/{pid}/smaps_rollup").read_text().splitlines()
                            total += next(int(l.split()[1]) for l in smaps if l.startswith("Pss:"))
                        except (FileNotFoundError, ProcessLookupError, StopIteration):
                            pass
                    rss[0] = max(rss[0], total * 1024)
                except FileNotFoundError:
                    pass
            if args.private_mib:
                with active_lock:
                    attempts = list(active.values())
                for attempt in attempts:
                    try:
                        pid = attempt["pid"]
                        if group:
                            # Anonymous pages faulted or copied by this worker
                            # after placement. Inherited loader pages keep their
                            # original charge; file cache and page tables excluded.
                            stats = (attempt["group"] / "memory.stat").read_text().splitlines()
                            private_kib = next(int(l.split()[1]) for l in stats if l.startswith("anon ")) // 1024
                        else:
                            status = Path(f"/proc/{pid}/statm").read_text().split()
                            if int(status[1]) * os.sysconf("SC_PAGE_SIZE") <= args.private_mib << 20:
                                continue
                            rollup = Path(f"/proc/{pid}/smaps_rollup").read_text().splitlines()
                            private_kib = sum(int(l.split()[1]) for l in rollup
                                              if l.startswith(("Private_Dirty:", "Private_Clean:")))
                        with active_lock:
                            if id(attempt) not in active:
                                continue
                            attempt["peak_private_kib"] = max(attempt.get("peak_private_kib", 0), private_kib)
                            if private_kib > args.private_mib * 1024:
                                attempt["private_kib"] = private_kib
                                signal.pidfd_send_signal(attempt["pidfd"], signal.SIGKILL)
                    except (FileNotFoundError, ProcessLookupError, IndexError):
                        pass
            done.wait(.1)

    sampler = threading.Thread(target=monitor)
    sampler.start()
    try:
        if process.stdout.readline().strip() != "ready":
            raise RuntimeError(f"loader failed ({process.wait()})")
        # This is a physical working-set estimate. The loader is shared and
        # every additional worker may grow to its private cap.
        loader_bytes = int(Path(f"/proc/{process.pid}/statm").read_text().split()[1]) * os.sysconf("SC_PAGE_SIZE")
        available_kib = next(int(line.split()[1]) for line in Path("/proc/meminfo").read_text().splitlines()
                             if line.startswith("MemAvailable:"))
        room = min(available_kib // 1024, args.working_set_mib - math.ceil(loader_bytes / 2**20))
        jobs = min(args.jobs, room // args.private_mib)
        if jobs < 1:
            raise RuntimeError(f"loader left {room} MiB in the working-set budget; "
                               f"one worker requests {args.private_mib} MiB (--working-set-mib, --private-mib)")
        yield path, rss, (active, active_lock), jobs, group
    finally:
        if group:
            rss[0] = int((group / "memory.peak").read_text())
        done.set()
        sampler.join()
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        process.wait()
        process.stdout.close()


class Worker(threading.local):
    sock = None

    def connect(self, path):
        self.sock = socket.socket(socket.AF_UNIX)
        self.sock.connect(str(path))
        self.stream = self.sock.makefile("rb")
        self.pid = int(self.stream.readline())
        # The newly forked worker is waiting for its first request. Retain this
        # process identity across requests, including after unexpected death.
        self.handle = os.fdopen(os.pidfd_open(self.pid), "rb", buffering=0)

    def close(self):
        self.handle.close()
        self.stream.close()
        self.sock.close()
        self.sock = None

    def run(self, unit, path, seconds, registry, private_mib, group=None, unit_peak=False):
        if not self.sock:
            self.connect(path)
            if group:
                self.group = group / f"worker-{self.pid}"
                self.group.mkdir(exist_ok=True)
                (self.group / "cgroup.procs").write_text(str(self.pid))
        active, lock = registry
        attempt = {"pid": self.pid, "pidfd": self.handle.fileno()}
        if group:
            attempt["group"] = self.group
        # Linux resets memory.peak per open file description. Keep this fd
        # through the reply, even when a worker exits during the request.
        peak = None
        if unit_peak:
            peak = (self.group / "memory.peak").open("r+")
            peak.write("0")
            peak.flush()
        with lock:
            active[id(attempt)] = attempt
        lost = False
        fields = dict(steps=[], reason=None, rule_rows=None, store_rows=None)
        phase = "prefix"
        start = time.monotonic()
        try:
            self.sock.settimeout(seconds)
            self.sock.sendall(f"{unit['index']}\n".encode())
            while True:
                line = self.stream.readline()
                if not line.endswith(b"\n"):
                    raise EOFError
                event = json.loads(line)
                fields.update(event)
                if "class" in event:
                    break
                phase = event["phase"]
                if phase == "prefix":
                    self.sock.settimeout(300)
                    continue
                if phase == "native":
                    fields["prefix_seconds"] = round(time.monotonic() - start, 6)
                    start = time.monotonic()
                self.sock.settimeout(max(.001, seconds - (time.monotonic() - start)))
        except TimeoutError:
            try:
                signal.pidfd_send_signal(attempt["pidfd"], signal.SIGKILL)
            except ProcessLookupError:
                pass
            lost = True
            fields.update({"class": "resource-limit", "sub_class": "wall-seconds", "reason": seconds})
        except (EOFError, ConnectionError):
            lost = True
            fields.update({"class": "not-attempted", "sub_class": "worker-exit",
                           "reason": f"worker exited during {phase}"})
        finally:
            with lock:
                del active[id(attempt)]
            if peak:
                peak.seek(0)
                fields["peak_worker_charge_bytes"] = int(peak.read())
                peak.close()
            if lost or "private_kib" in attempt or fields.get("sub_class") in ("reference-panic", "debugger"):
                self.close()
        if "peak_private_kib" in attempt:
            fields["sampled_peak_private_kib"] = attempt["peak_private_kib"]
        if "private_kib" in attempt:
            fields.update({"class": "resource-limit", "sub_class": "private-mib", "reason": private_mib,
                           "observed_private_kib": attempt["private_kib"]})
        return unit | fields | {"wall_seconds": round(time.monotonic()-start, 6)}


def ordered_rows(pool, fn, chosen, spool, jobs):
    # Position is dense even on a sparse shard. Keep completed rows on disk and
    # emit each contiguous prefix without blocking dispatch on an earlier gap.
    with sqlite3.connect(spool) as db:
        db.execute("CREATE TABLE results (position INTEGER PRIMARY KEY, id INTEGER UNIQUE, row TEXT NOT NULL)")
        pending = {}
        source = enumerate(chosen)
        next_output = 0
        exhausted = False
        try:
            while pending or not exhausted:
                while len(pending) < 2 * jobs and not exhausted:
                    item = next(source, None)
                    if item is None:
                        exhausted = True
                    else:
                        position, unit = item
                        pending[pool.submit(fn, unit)] = position
                if not pending:
                    continue
                done, _ = wait(pending, return_when=FIRST_COMPLETED)
                for future in done:
                    row = future.result()
                    db.execute("INSERT INTO results VALUES (?,?,?)",
                               (pending.pop(future), row["index"], json.dumps(row)))
                    if db.total_changes % 1000 == 0:
                        db.commit()
                        print(f"{db.total_changes} units classified", file=sys.stderr, flush=True)
                for position, line in db.execute("SELECT position,row FROM results WHERE position>=? ORDER BY position",
                                                 (next_output,)):
                    if position != next_output:
                        break
                    yield json.loads(line)
                    next_output += 1
        finally:
            db.commit()


def distribution(counts):
    if not counts:
        return None
    def quantile(q):
        threshold = math.ceil(q * sum(counts.values()))
        n = 0
        for value, freq in sorted(counts.items()):
            n += freq
            if n >= threshold:
                return value
    return dict(median=quantile(.5), p99=quantile(.99), maximum=max(counts))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path, help="new directory for units.ndjson and summary.json")
    parser.add_argument("--delegated-memory", action="store_true", help="charge workers in a dedicated cgroup v2 scope")
    parser.add_argument("--unit-peak", action="store_true", help="measure per-request cgroup charge high-water mark")
    parser.add_argument("--jobs", type=positive, default=16)
    parser.add_argument("--private-mib", type=positive, default=768,
                        help="sampled private resident memory cap per fork, in MiB")
    parser.add_argument("--working-set-mib", type=positive, default=16384,
                        help="loader plus private worker budget used to size concurrency")
    parser.add_argument("--max-rows", type=positive, default=32768)
    parser.add_argument("--seconds", type=positive, default=12)
    parser.add_argument("--shard", type=shard, default=(0, 1), metavar="I/N")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--native-only", action="store_true", help="check with opaque theorems and survey executed kernel steps")
    mode.add_argument("--air", action="store_true", help="debug all replayed units of this selection")
    parser.add_argument("--indices", type=Path, help="JSON array of selected unit indices")
    parser.add_argument("--keep", type=Path)
    args = parser.parse_args()
    if args.unit_peak and not args.delegated_memory:
        parser.error("--unit-peak requires --delegated-memory")
    args.output.mkdir(parents=True, exist_ok=False)
    if args.keep:
        args.keep.mkdir(parents=True, exist_ok=False)
    start = time.monotonic()
    start_load = os.getloadavg()
    dirty = bool(subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT))
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    command = ([os.environ["VLEAN_COVERAGE_BINARY"], *sys.argv[1:]]
               if "VLEAN_COVERAGE_BINARY" in os.environ else ["python3", *sys.argv])
    worker = Worker()
    classes = Counter(dict.fromkeys(CLASSES, 0))
    units = classes.copy()
    subclasses = Counter()
    refused = defaultdict(Counter)
    observations = defaultdict(Counter)
    unfold_names = []
    examples = defaultdict(list)
    sizes = Counter()
    stores = Counter()
    top = []
    selected = set(json.loads(args.indices.read_text())) if args.indices else None
    checked = 0
    unfold = 0
    spool = args.output / "rows.sqlite"
    with tempfile.TemporaryDirectory(dir=args.output) as temp:
        work = Path(temp)
        with server(args, work) as (path, rss, registry, jobs, group), (work / "manifest").open() as manifest, \
                (args.output / "units.ndjson").open("x", buffering=1) as out, ThreadPoolExecutor(jobs) as pool:
            load_seconds = time.monotonic() - start
            chosen = (u for line in manifest if (u := json.loads(line))["index"] % args.shard[1] == args.shard[0]
                      and (selected is None or u["index"] in selected))
            for row in ordered_rows(pool, lambda u: worker.run(u, path, args.seconds, registry, args.private_mib, group, args.unit_peak), chosen, spool, jobs):
                print(json.dumps(row, separators=(",", ":")), file=out)
                key = row["class"]
                sub = row["sub_class"]
                n = len(row["members"])
                units[key] += 1
                classes[key] += n
                subclasses[sub] += n
                if key in ("uncovered", "recorder-defect"):
                    refused[key][sub] += n
                for step in row["steps"]:
                    observations[key][step] += n
                if args.keep:
                    (args.keep / f".{row['index']}.partial").unlink(missing_ok=True)
                examples[sub].extend(row["members"][:max(0, 20-len(examples[sub]))])
                if row.get("phase") in ("native-checked","emit","replay","air") or sub in ("theorem-unfolding","native-rejection"):
                    checked += n
                if sub == "theorem-unfolding":
                    unfold += n
                    unfold_names.extend(row["members"])
                if key == "ok":
                    r = row["rule_rows"]
                    s = max(row["store_rows"].values())
                    sizes[r] += 1
                    stores[s] += 1
                    top.append((r, row["name"], s))
                    top.sort(reverse=True)
                    del top[50:]
    with args.input.open("rb") as source:
        digest = hashlib.file_digest(source, "sha256").hexdigest()
    result = dict(schema=2, shard_index=args.shard[0], shard_count=args.shard[1],
        working_set_mib=args.working_set_mib,
        cgroup_limit_bytes=(group / "memory.max").read_text().strip() if group else None,
        command=shlex.join(command), commit=commit, dirty=dirty, load_start=start_load, load_end=os.getloadavg(), input_sha256=digest,
        declarations=sum(classes.values()), units=sum(units.values()), classes=classes, unit_classes=units,
        sub_classes=subclasses, refused_steps=refused, observed_steps=observations, theorem_unfold_names=unfold_names, examples=examples, native_checked=checked, needs_theorem_unfolding=unfold, workers=jobs,
        rule_rows=distribution(sizes), largest_store_rows=distribution(stores),
        largest_units=[dict(name=name,rule_rows=r,largest_store=s) for r,name,s in top],
        wall_seconds=round(time.monotonic()-start,3), load_seconds=round(load_seconds,3), peak_memory_bytes=int((group / "memory.peak").read_text()) if group else rss[0],
        memory_method="cgroup memory.peak including charged cache and kernel memory" if group else "sampled sum of PSS",
        caps=dict(live_rows=args.max_rows, wall_seconds=args.seconds, private_mib=args.private_mib))
    (args.output / "summary.json").write_text(json.dumps(result,indent=2)+"\n")
    spool.unlink()
    print(json.dumps({k:result[k] for k in ("classes","wall_seconds","peak_memory_bytes")}))


if __name__ == "__main__":
    main()
