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


@contextmanager
def server(args, work):
    path = work / "socket"
    command = [os.environ.get("VLEAN_COVERAGE_BINARY", ROOT / "target/release/vlean-coverage"), "--worker", args.input, path, work / "manifest",
               str(args.max_rows), args.keep or "-", "air" if args.air else "-"]
    process = subprocess.Popen(command, stdout=subprocess.PIPE, text=True, start_new_session=True,
                               preexec_fn=configure_child, env={**os.environ, "RAYON_NUM_THREADS": "1"})
    done = threading.Event()
    rss = [0]
    # A pidfd stays attached to its original process even if Linux recycles the
    # numeric PID. Associate cap observations with the currently dispatched unit.
    active = {}
    active_lock = threading.Lock()

    def monitor():
        while not done.is_set():
            children = []
            try:
                children = Path(f"/proc/{process.pid}/task/{process.pid}/children").read_text().split()
                pages = 0
                for pid in [process.pid, os.getpid(), *children]:
                    try:
                        pages += int(Path(f"/proc/{pid}/statm").read_text().split()[1])
                    except (FileNotFoundError, ProcessLookupError, IndexError):
                        pass
                rss[0] = max(rss[0], pages * os.sysconf("SC_PAGE_SIZE"))
            except FileNotFoundError:
                pass
            # RSS counts shared pages in every fork. Charge only private pages to
            # this cap. Probe large workers and keep the ordinary Init path cheap.
            if args.private_mib:
                for child in children:
                    try:
                        pid = int(child)
                        with active_lock:
                            attempt = active.get(pid)
                        if attempt is None:
                            continue
                        status = Path(f"/proc/{pid}/statm").read_text().split()
                        if int(status[1]) * os.sysconf("SC_PAGE_SIZE") <= args.private_mib << 20:
                            continue
                        rollup = Path(f"/proc/{pid}/smaps_rollup").read_text().splitlines()
                        private_kib = sum(int(l.split()[1]) for l in rollup
                                          if l.startswith(("Private_Dirty:", "Private_Clean:")))
                        if private_kib > args.private_mib * 1024:
                            with active_lock:
                                if active.get(pid) is attempt:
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
        jobs = min(args.jobs, max(1, (16 * 1024 - math.ceil(loader_bytes / 2**20)) // args.private_mib))
        yield path, rss, (active, active_lock), jobs
    finally:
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

    def close(self):
        self.stream.close()
        self.sock.close()
        self.sock = None

    def run(self, unit, path, seconds, registry, private_mib):
        if not self.sock:
            self.connect(path)
        active, lock = registry
        try:
            pidfd = os.pidfd_open(self.pid)
        except ProcessLookupError:
            # The previous response may already have reached the socket when
            # that worker died. No request for this unit has been sent yet.
            self.close()
            self.connect(path)
            pidfd = os.pidfd_open(self.pid)
        attempt = {"pidfd": pidfd}
        with lock:
            active[self.pid] = attempt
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
                self.sock.settimeout(max(.001, seconds - (time.monotonic() - start)))
        except TimeoutError:
            try:
                signal.pidfd_send_signal(attempt["pidfd"], signal.SIGKILL)
            except ProcessLookupError:
                pass
            self.close()
            fields.update({"class": "resource-limit", "sub_class": "wall-seconds", "reason": seconds})
        except (EOFError, ConnectionError):
            self.close()
            fields.update({"class": "not-attempted", "sub_class": "worker-exit",
                           "reason": f"worker exited during {phase}"})
        finally:
            with lock:
                active.pop(self.pid)
            os.close(attempt["pidfd"])
        if "private_kib" in attempt:
            if self.sock:
                self.close()
            fields.update({"class": "resource-limit", "sub_class": "private-mib", "reason": private_mib,
                           "observed_private_kib": attempt["private_kib"]})
        return unit | fields | {"wall_seconds": round(time.monotonic()-start, 6)}


def ordered_rows(pool, fn, chosen, work, jobs):
    # Spool completions while a lower index is still running. The disk-backed
    # primary key both restores dependency order and rejects duplicate work.
    with sqlite3.connect(work / "rows.sqlite") as db:
        db.execute("CREATE TABLE results (id INTEGER PRIMARY KEY, row TEXT NOT NULL)")
        pending = set()
        exhausted = False
        while pending or not exhausted:
            while len(pending) < 2 * jobs and not exhausted:
                unit = next(chosen, None)
                if unit is None:
                    exhausted = True
                else:
                    pending.add(pool.submit(fn, unit))
            if pending:
                done, pending = wait(pending, return_when=FIRST_COMPLETED)
                for future in done:
                    row = future.result()
                    db.execute("INSERT INTO results VALUES (?,?)", (row["index"], json.dumps(row)))
                    if db.total_changes % 1000 == 0:
                        db.commit()
                        print(f"{db.total_changes} units classified", file=sys.stderr, flush=True)
        for (line,) in db.execute("SELECT row FROM results ORDER BY id"):
            yield json.loads(line)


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
    parser.add_argument("--jobs", type=positive, default=16)
    parser.add_argument("--private-mib", type=positive, default=768,
                        help="sampled private resident memory cap per fork, in MiB")
    parser.add_argument("--max-rows", type=positive, default=32768)
    parser.add_argument("--seconds", type=positive, default=12)
    parser.add_argument("--shard", type=shard, default=(0, 1), metavar="I/N")
    parser.add_argument("--air", action="store_true", help="debug all replayed units of this selection")
    parser.add_argument("--indices", type=Path, help="JSON array of selected unit indices")
    parser.add_argument("--keep", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    if args.keep:
        args.keep.mkdir(parents=True, exist_ok=False)
    start = time.monotonic()
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    command = ([os.environ["VLEAN_COVERAGE_BINARY"], *sys.argv[1:]]
               if "VLEAN_COVERAGE_BINARY" in os.environ else ["python3", *sys.argv])
    worker = Worker()
    classes = Counter(dict.fromkeys(CLASSES, 0))
    units = classes.copy()
    subclasses = Counter()
    examples = defaultdict(list)
    sizes = Counter()
    stores = Counter()
    top = []
    selected = set(json.loads(args.indices.read_text())) if args.indices else None
    checked = 0
    unfold = 0
    with tempfile.TemporaryDirectory(dir=args.output) as temp:
        work = Path(temp)
        with server(args, work) as (path, rss, registry, jobs), (work / "manifest").open() as manifest, \
                (args.output / "units.ndjson").open("x") as out, ThreadPoolExecutor(jobs) as pool:
            chosen = (u for line in manifest if (u := json.loads(line))["index"] % args.shard[1] == args.shard[0]
                      and (selected is None or u["index"] in selected))
            for row in ordered_rows(pool, lambda u: worker.run(u, path, args.seconds, registry, args.private_mib), chosen, work, jobs):
                print(json.dumps(row, separators=(",", ":")), file=out)
                key = row["class"]
                sub = row["sub_class"]
                n = len(row["members"])
                units[key] += 1
                classes[key] += n
                subclasses[sub] += n
                examples[sub].extend(row["members"][:max(0, 20-len(examples[sub]))])
                if row.get("phase") in ("emit","replay","air") or sub in ("theorem-unfolding","native-rejection"):
                    checked += n
                if sub == "theorem-unfolding":
                    unfold += n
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
    result = dict(command=shlex.join(command), commit=commit, input_sha256=digest,
        declarations=sum(classes.values()), units=sum(units.values()), classes=classes, unit_classes=units,
        sub_classes=subclasses, examples=examples, native_checked=checked, needs_theorem_unfolding=unfold, workers=jobs,
        rule_rows=distribution(sizes), largest_store_rows=distribution(stores),
        largest_units=[dict(name=name,rule_rows=r,largest_store=s) for r,name,s in top],
        wall_seconds=round(time.monotonic()-start,3), sampled_peak_rss_bytes=rss[0],
        caps=dict(live_rows=args.max_rows, wall_seconds=args.seconds, private_mib=args.private_mib))
    (args.output / "summary.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({k:result[k] for k in ("classes","wall_seconds","sampled_peak_rss_bytes")}))


if __name__ == "__main__":
    main()
