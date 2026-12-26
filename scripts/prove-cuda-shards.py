#!/usr/bin/env python3
"""Prove the kernel batches of a sealed GPU plan on several devices of one host.

Each shard runs in PLAN/shards/I-of-N, which holds hard links to the plan, to the certificates
of the shard and to the kernel proofs that PLAN already has. The unchanged worker proves the
shard there. Proofs it has verified are then linked into PLAN/kernel. A rerun with any device
list resumes. Changing the number of shards loses only proofs that were not yet linked into PLAN.

With --recursive, one more worker then runs on the first device. It verifies every kernel proof
again and proves the links and joins. A failed worker stops the others and the run. Nothing
falls back to the CPU.
"""

import argparse
from contextlib import contextmanager
import fcntl
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import signal
import stat
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
CHECKSUM = re.compile(r"[0-9a-f]{64}")
DEVICE = re.compile(r"0|[1-9][0-9]*|(?:GPU|MIG)-[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}")
POLL_SECONDS = 0.1
STOP_SECONDS = 30
EPILOG = """\
host memory: a worker may use the host budget stored in the plan, so at most
  --host-mib / (plan host budget) workers run at a time and the other shards wait. The default
  is MemAvailable, which ignores container limits. The plan budget is an estimate, not a limit.

environment: RAYON_NUM_THREADS applies to each shard worker. By default the available CPUs are
  divided among the workers that can run together. VLEAN_GPU_PREPARE_JOBS is passed on.
  CUDA_DEVICE_ORDER defaults to PCI_BUS_ID, the numbering of nvidia-smi. If
  CUDA_VISIBLE_DEVICES is set, it must contain every selected device.

output: JSON lines on stdout. Worker output is appended to worker.log and worker.err in each
  shard directory, and to recursion.log and recursion.err in PLAN/shards. That directory can be
  deleted when no run is active.
"""

stop_signals = []


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def check_stop():
    if stop_signals:
        print(f"Interrupted by {signal.Signals(stop_signals[0]).name}", file=sys.stderr)
        raise SystemExit(128 + stop_signals[0])


def emit(event, **fields):
    print(json.dumps({"event": event, **fields}), flush=True)


def positive(text):
    value = int(text)
    if value <= 0:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return value


def device_list(text):
    devices = text.split(",")
    for device in devices:
        if not DEVICE.fullmatch(device):
            raise argparse.ArgumentTypeError(
                f"invalid device {device!r}, expected an index or a full GPU or MIG UUID")
    if len(set(devices)) != len(devices):
        raise argparse.ArgumentTypeError("a device is listed twice")
    # An index and a UUID can name the same device.
    if len({device.isdecimal() for device in devices}) != 1:
        raise argparse.ArgumentTypeError("use either indices or UUIDs, not both")
    return devices


def is_file(path):
    """Whether the path exists. Anything but a regular file is an error."""
    try:
        mode = path.lstat().st_mode
    except FileNotFoundError:
        return False
    require(stat.S_ISREG(mode), f"Expected a regular file at {path}")
    return True


def make_directory(path):
    path.mkdir(exist_ok=True)
    require(not path.is_symlink(), f"Expected a directory at {path}, found a symlink")


def replace_with_link(source, dest):
    """Atomically make `dest` a hard link to `source`."""
    require(is_file(source), f"Missing {source}")
    if is_file(dest) and dest.samefile(source):
        return
    staged = dest.with_suffix(".partial")
    staged.unlink(missing_ok=True)
    os.link(source, staged)
    staged.replace(dest)


@contextmanager
def run_lock(directory):
    """The lock that the worker takes on its plan directory."""
    fd = os.open(directory / "run.lock", os.O_CREAT | os.O_WRONLY | os.O_NOFOLLOW, 0o666)
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise SystemExit(f"GPU plan already in use: {directory}") from None
        yield
    finally:
        os.close(fd)


def load_plan(root):
    checksum = root / "plan.sha256"
    require(checksum.is_file(), f"No finished plan in {root}")
    data = (root / "plan.json").read_bytes()
    require(hashlib.sha256(data).hexdigest() == checksum.read_text().rstrip(),
            f"Checksum mismatch in {root / 'plan.json'}")
    plan = json.loads(data)
    require(plan["version"] == 1, f"Unsupported plan version {plan['version']}")
    require(plan["batches"], "The plan has no batches")
    for batch in plan["batches"]:
        require(CHECKSUM.fullmatch(batch["key"]), f"Invalid batch key {batch['key']!r}")
        cells = batch["shape"]["padded_cells"]
        require(type(cells) is int and 0 <= cells < 1 << 64, f"Invalid padded cells {cells!r}")
    return plan


def assign_shards(batches, count):
    """`assign_shards` in the worker, which must agree. Return the shard of each key and the
    padded cells of each shard that can have a batch.

    The largest key goes first, to the shard with the fewest cells so far. Batches with equal
    keys share a shard and a proof, so their cells count once."""
    cells = {}
    for key, n in batches:
        cells[key] = max(n, cells.get(key, 0))
    # Shards beyond the number of keys stay empty.
    loads = [(0, shard) for shard in range(min(count, len(cells)))]
    shards = {}
    for key in sorted(cells, key=lambda key: (-cells[key], key)):
        load, shard = loads[0]
        heapq.heapreplace(loads, (load + cells[key], shard))
        shards[key] = shard
    return shards, [load for load, _ in sorted(loads, key=lambda entry: entry[1])]


def available_mib():
    for line in Path("/proc/meminfo").read_text().splitlines():
        if line.startswith("MemAvailable:"):
            return int(line.split()[1]) // 1024
    raise SystemExit("Cannot read the available memory, pass --host-mib")


class Worker:
    """A worker process whose output is appended to NAME.log and NAME.err."""

    def __init__(self, args, directory, name, device, arguments, env):
        self.device = device
        self.log = directory / f"{name}.log"
        self.err = directory / f"{name}.err"
        self.started = time.monotonic()
        with self.log.open("ab") as log, self.err.open("ab") as err:
            self.offsets = log.tell(), err.tell()
            self.process = subprocess.Popen(
                [args.worker, *arguments], stdin=subprocess.DEVNULL, stdout=log, stderr=err,
                env={**env, "CUDA_VISIBLE_DEVICES": device})

    def seconds(self):
        return round(time.monotonic() - self.started, 3)

    def jobs(self):
        """Successful jobs as {(stage, index): created}."""
        jobs = {}
        with self.log.open("rb") as stream:
            stream.seek(self.offsets[0])
            for line in stream:
                # A killed worker can leave an incomplete last line.
                if line.startswith(b"{") and line.endswith(b"\n"):
                    event = json.loads(line)
                    if event.get("event") == "job" and event["success"]:
                        jobs[event["stage"], event["index"]] = event["created"]
        return jobs

    def report_failure(self, what):
        with self.err.open("rb") as stream:
            stream.seek(self.offsets[1])
            tail = stream.read().decode(errors="replace").splitlines()[-20:]
        print(f"{what} on device {self.device} failed with exit status {self.process.returncode}, "
              f"see {self.log} and {self.err}", *tail, sep="\n", file=sys.stderr, flush=True)


def stop(workers):
    for worker in workers:
        if worker.process.poll() is None:
            worker.process.terminate()
    deadline = time.monotonic() + STOP_SECONDS
    for worker in workers:
        try:
            worker.process.wait(max(0, deadline - time.monotonic()))
        except subprocess.TimeoutExpired:
            worker.process.kill()
            worker.process.wait()


class Shard:
    def __init__(self, root, index, count, keys, cells):
        self.root = root
        self.name = f"{index}/{count}"
        self.directory = root / "shards" / f"{index}-of-{count}"
        self.keys = keys
        self.cells = cells

    def proofs(self, key):
        return self.root / "kernel" / f"{key}.proof", self.directory / "kernel" / f"{key}.proof"

    def rejected(self, key):
        """Whether the worker rejected the proof in the plan. It keeps a link to rejected bytes."""
        planned, proof = self.proofs(key)
        return any(path.samefile(planned) for path in proof.parent.glob(f"{key}.invalid.*"))

    def prepare(self):
        make_directory(self.directory)
        # An earlier worker can outlive a killed parent.
        with run_lock(self.directory):
            for name in ["certificates", "kernel"]:
                make_directory(self.directory / name)
            for name in ["plan.json", "plan.sha256"]:
                replace_with_link(self.root / name, self.directory / name)
            for key in sorted(set(self.keys.values())):
                replace_with_link(self.root / "certificates" / key,
                                  self.directory / "certificates" / key)
                planned, proof = self.proofs(key)
                # Keep a replacement that an interrupted run did not link into the plan.
                if is_file(planned) and not (is_file(proof) and self.rejected(key)):
                    replace_with_link(planned, proof)

    def collect(self, jobs):
        """Link the proofs of finished jobs into the plan. The caller holds the plan lock."""
        linked = 0
        for key in sorted({self.keys[index] for _, index in jobs}):
            planned, proof = self.proofs(key)
            require(is_file(proof), f"Missing {proof}")
            if not is_file(planned):
                os.link(proof, planned)
            elif planned.samefile(proof):
                continue
            else:
                require(self.rejected(key), f"{planned} changed during the run")
                n = 0
                while os.path.lexists(preserved := planned.with_suffix(f".invalid.{n}")):
                    n += 1
                os.link(planned, preserved)
                replace_with_link(proof, planned)
            linked += 1
        directory = os.open(self.root / "kernel", os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(directory)
        finally:
            os.close(directory)
        return linked

    def finish(self, worker):
        """Keep what an exited worker completed. Return whether the shard is complete."""
        jobs = worker.jobs()
        require(all(stage == "kernel" and index in self.keys for stage, index in jobs),
                f"Shard {self.name} reported a job of another shard, see {worker.log}")
        linked = self.collect(jobs)
        success = worker.process.returncode == 0 and len(jobs) == len(self.keys)
        emit("shard", shard=self.name, device=worker.device, success=success,
             assigned=len(self.keys), proved=sum(jobs.values()),
             reused=len(jobs) - sum(jobs.values()), linked=linked,
             seconds=worker.seconds(), log=str(worker.log))
        return success


def prove_shards(args, shards, slots, env):
    waiting = list(shards)
    free = list(args.devices)
    running = {}
    try:
        while waiting or running:
            check_stop()
            while waiting and free and len(running) < slots:
                shard = waiting.pop(0)
                running[shard] = Worker(args, shard.directory, "worker", free.pop(0),
                                        [shard.directory, "--shard", shard.name], env)
            for shard, worker in list(running.items()):
                if worker.process.poll() is None:
                    continue
                del running[shard]
                if not shard.finish(worker):
                    # A signal to the process group also ends the workers.
                    check_stop()
                    worker.report_failure(f"Shard {shard.name}")
                    raise SystemExit(1)
                free.append(worker.device)
            time.sleep(POLL_SECONDS)
    finally:
        stop(running.values())
        for shard, worker in running.items():
            shard.finish(worker)


def prove_recursion(args, root, env):
    worker = Worker(args, root / "shards", "recursion", args.devices[0],
                    [root, "--recursive"], env)
    try:
        while worker.process.poll() is None:
            check_stop()
            time.sleep(POLL_SECONDS)
    finally:
        stop([worker])
    success = worker.process.returncode == 0
    jobs = worker.jobs()
    emit("recursion", device=worker.device, success=success,
         kernel_rebuilt=sum(created for (stage, _), created in jobs.items() if stage == "kernel"),
         proved=sum(created for (stage, _), created in jobs.items() if stage != "kernel"),
         seconds=worker.seconds(), log=str(worker.log))
    if not success:
        check_stop()
        worker.report_failure("Recursion")
        raise SystemExit(1)


def check_recursion_support(args, root, env):
    """A worker without the cuda-recursion feature rejects the flag with status 2. Others get as
    far as opening the plan, which does not exist. Find out before proving the shards."""
    result = subprocess.run(
        [args.worker, root / "shards/absent", "--recursive"], stdin=subprocess.DEVNULL,
        capture_output=True, text=True, env={**env, "CUDA_VISIBLE_DEVICES": args.devices[0]})
    check_stop()
    require(result.returncode == 1, f"The worker cannot run --recursive on device "
            f"{args.devices[0]} (exit status {result.returncode})\n{result.stderr}")


def run(args):
    started = time.monotonic()
    root = args.plan.resolve(strict=True)
    args.worker = args.worker.resolve()
    require(args.worker.is_file() and os.access(args.worker, os.X_OK),
            f"No worker at {args.worker}")
    env = os.environ.copy()
    if (visible := env.get("CUDA_VISIBLE_DEVICES")) is not None:
        require(set(args.devices) <= set(visible.split(",")),
                f"CUDA_VISIBLE_DEVICES={visible} does not contain every selected device")
    env.setdefault("CUDA_DEVICE_ORDER", "PCI_BUS_ID")
    count = args.shards or len(args.devices)
    require(count >= len(args.devices), "Expected at least one shard for each device")

    # The recursive worker takes this lock itself.
    with run_lock(root):
        plan = load_plan(root)
        assignment, loads = assign_shards(
            ((batch["key"], batch["shape"]["padded_cells"]) for batch in plan["batches"]), count)
        keys = [{} for _ in loads]
        for i, batch in enumerate(plan["batches"]):
            keys[assignment[batch["key"]]][i] = batch["key"]
        shards = [Shard(root, index, count, keys[index], cells)
                  for index, cells in enumerate(loads) if keys[index]]
        total = available_mib() if args.host_mib is None else args.host_mib
        reserve = plan["budget"]["host_mib"]
        slots = min(total // reserve, len(args.devices), len(shards))
        require(slots > 0, f"One worker may use {reserve} MiB of host memory, but the budget is "
                f"{total} MiB. Set --host-mib or make a plan with a smaller host budget")
        shard_env = env.copy()
        shard_env.setdefault("RAYON_NUM_THREADS",
                             str(max(1, len(os.sched_getaffinity(0)) // slots)))
        for name in ["shards", "kernel"]:
            make_directory(root / name)
        if args.recursive:
            check_recursion_support(args, root, env)
        for shard in shards:
            check_stop()
            shard.prepare()
        emit("shards", plan=str(root), devices=args.devices, shards=count,
             batches=len(plan["batches"]), assigned=[len(shard.keys) for shard in shards],
             padded_cells=[shard.cells for shard in shards],
             concurrent=slots, host_mib=total, worker_host_mib=reserve,
             threads=shard_env["RAYON_NUM_THREADS"])
        prove_shards(args, shards, slots, shard_env)
        for batch in plan["batches"]:
            path = root / "kernel" / f"{batch['key']}.proof"
            require(is_file(path), f"Missing {path}")
    check_stop()
    if args.recursive:
        prove_recursion(args, root, env)
    emit("shards_run", success=True, recursive=args.recursive,
         seconds=round(time.monotonic() - started, 3))


def main():
    parser = argparse.ArgumentParser(description=__doc__, epilog=EPILOG,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("plan", type=Path, metavar="PLAN",
                        help="Finished output directory of vlean-gpu-plan")
    parser.add_argument("--devices", type=device_list, required=True, metavar="LIST",
                        help="Comma-separated indices, or full GPU or MIG UUIDs, such as 0,1,2,3")
    parser.add_argument("--shards", type=positive, metavar="N",
                        help="Default is one for each device. The rest wait for a free device.")
    parser.add_argument("--host-mib", type=positive, metavar="MIB",
                        help="Host memory for all shard workers together (default: MemAvailable)")
    parser.add_argument("--recursive", action="store_true",
                        help="Then prove links and joins on the first device")
    parser.add_argument("--worker", type=Path, default=ROOT / "target/release/vlean-cuda-worker")
    args = parser.parse_args()
    for number in [signal.SIGINT, signal.SIGTERM, signal.SIGHUP]:
        # Leave a signal ignored under nohup or in a background job.
        if signal.getsignal(number) != signal.SIG_IGN:
            signal.signal(number, lambda received, _: stop_signals.append(received))
    run(args)


if __name__ == "__main__":
    main()
