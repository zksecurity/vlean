#!/usr/bin/env python3
"""Prove a Lean export on this machine's GPU, on top of an earlier publication.

  prove EXPORT --initial FROM [--base FILE]... --work-dir DIR -o EXTENSION
  prove --ready
  prove --stop DIR

FROM is proved from the empty tree. The layers below it are found by their roots, in the --base
files, next to FROM or in the Mathlib publication of this installation. EXTENSION goes on from FROM,
as with `vlean prove`.

The work runs in a session of its own and does not end with the command that started it. A command
with the same DIR follows running work, or goes on from what is finished: the recording and every
kernel proof. One job at a time uses the GPU.

--ready checks the installation and prints the root of its library and the name of its GPU.
--stop ends the work in DIR and keeps what is finished.

Exit status: 0 when EXTENSION is written, otherwise 1 with the reason at the end of stderr.
"""

import argparse
import contextlib
import ctypes
import fcntl
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
BIN = ROOT / "target/release"
INSTALL = Path.home() / "vlean-gpu"
LIBRARY = INSTALL / "Mathlib.vlean"
CUDA_LIB = INSTALL / "cuda/lib"
JEMALLOC = INSTALL / "libjemalloc.so.2"
SETUP = f"Run {ROOT}/scripts/gpu/setup.sh"

# The share of the device memory that the planner may fill. The rest is for the driver, the link key
# and allocations that the planner does not count.
DEVICE_SHARE = 0.92
# The worker's share of the free host memory. The recorder runs next to it.
HOST_SHARE = 0.6
RECORD_SHARE = 0.75
PROVE_SHARE = 0.3
WORKERS_PER_POOL = 4
# New units in one partition. Small partitions keep one large unit from holding up the others.
PARTITION_UNITS = 192
POLL_SECONDS = 0.1

spec = importlib.util.spec_from_file_location("launcher", ROOT / "scripts/record-and-prove-cuda.py")
launcher = importlib.util.module_from_spec(spec)
sys.dont_write_bytecode = True
spec.loader.exec_module(launcher)


class Failure(Exception):
    """Reported in one message, without a trace."""


def cgroup(name):
    """A limit of this container, or None."""
    try:
        value = (Path("/sys/fs/cgroup") / name).read_text().split()
    except OSError:
        return None
    return None if value[0] == "max" else [int(v) for v in value]


def cpus():
    count = len(os.sched_getaffinity(0))
    quota = cgroup("cpu.max")
    return max(1, min(count, quota[0] // quota[1])) if quota else count


def free_memory_mib():
    lines = Path("/proc/meminfo").read_text().splitlines()
    available = next(int(line.split()[1]) // 1024 for line in lines if line.startswith("MemAvailable"))
    limit, used = cgroup("memory.max"), cgroup("memory.current")
    if not limit or not used:
        return available
    # The cache of files makes room when a program needs it.
    stat = dict(line.split() for line in Path("/sys/fs/cgroup/memory.stat").read_text().splitlines())
    return min(available, (limit[0] - used[0] + int(stat["file"])) >> 20)


def device():
    """Name, total and used memory in MiB of the first GPU."""
    query = ["nvidia-smi", "--id=0", "--query-gpu=name,memory.total,memory.used",
             "--format=csv,noheader,nounits"]
    try:
        result = subprocess.run(query, capture_output=True, text=True)
    except FileNotFoundError:
        raise Failure("nvidia-smi is missing. Install the NVIDIA driver, version 580 or newer")
    if result.returncode:
        raise Failure(f"nvidia-smi failed: {(result.stdout + result.stderr).strip()}")
    name, total, used = result.stdout.strip().rsplit(", ", 2)
    return name, int(total), int(used)


def environment(**extra):
    return {**os.environ, "LD_LIBRARY_PATH": str(CUDA_LIB), "LD_PRELOAD": str(JEMALLOC),
            "CUDA_VISIBLE_DEVICES": "0", **extra}


def check_ready():
    """The root of the library and the name of the GPU."""
    programs = [BIN / name for name in ["vlean-gpu-plan", "vlean-record", "vlean-cuda-worker"]]
    for path in [*programs, LIBRARY, CUDA_LIB, JEMALLOC]:
        if not path.exists():
            raise Failure(f"{path} is missing. {SETUP}")
    name, _, _ = device()
    # Without arguments it starts CUDA and then prints its usage.
    probe = subprocess.run([programs[-1]], env=environment(), capture_output=True, text=True)
    if probe.returncode != 2:
        raise Failure(f"the CUDA worker does not start: {probe.stderr.strip()[-500:]}")
    with LIBRARY.open() as stream:
        return json.loads(stream.readline())["after"], name


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write_text(path, text):
    partial = path.with_name(path.name + ".partial")
    partial.write_text(text)
    partial.replace(path)


def write_json(path, value):
    write_text(path, json.dumps(value))


def read_json(path):
    try:
        return json.loads(path.read_text())
    except FileNotFoundError:
        return None


@contextlib.contextmanager
def locked(path):
    with path.open("a") as stream:
        fcntl.flock(stream, fcntl.LOCK_EX)
        yield


def is_locked(path):
    """Looking does not get in the way of others that look."""
    with path.open("a") as stream:
        try:
            fcntl.flock(stream, fcntl.LOCK_SH | fcntl.LOCK_NB)
        except BlockingIOError:
            return True
    return False


def die_with_parent():
    """A killed supervisor takes its programs with it."""
    ctypes.CDLL(None).prctl(1, signal.SIGKILL)  # PR_SET_PDEATHSIG


class Stopped(BaseException):
    pass


class Work:
    """One job, in the session of its own. `dir` holds everything that a later command goes on from:

    inputs/            the export, the initial tree and the units to record
    settings.json      the sizes that decide the batches, and so which proofs can be used again
    units.vreg         the recording, complete once `recorded` exists
    proofs/            the kernel proofs of earlier attempts
    attempt/           the directory of the running worker
    """

    def __init__(self, directory):
        self.dir = directory
        self.job = read_json(directory / "job.json")
        self.started = time.monotonic()
        self.children = []

    def say(self, text):
        with (self.dir / "progress").open("a") as stream:
            stream.write(text + "\n")

    def start(self, command, log, **env):
        with (self.dir / log).open("w") as stream:
            child = subprocess.Popen(list(map(str, command)), stdin=subprocess.DEVNULL,
                                     stdout=stream, stderr=subprocess.STDOUT, env=environment(**env),
                                     preexec_fn=die_with_parent)
        self.children.append(child)
        return child

    def failed(self, what, log):
        """The last lines of a log that are not events."""
        lines = [line for line in (self.dir / log).read_text(errors="replace").splitlines()
                 if line.strip() and not line.startswith("{")]
        return Failure("\n".join([f"{what} failed:", *lines[-8:]]))

    def prepare(self):
        inputs = self.dir / "inputs"
        if inputs.exists():
            return
        self.say("Checking the proof to go on from")
        partial = self.dir / "inputs.partial"
        shutil.rmtree(partial, ignore_errors=True)
        command = [BIN / "vlean-gpu-plan", "prepare", self.job["export"], self.job["initial"],
                   partial, *self.job["bases"]]
        if self.start(command, "prepare.log").wait():
            raise self.failed("reading the inputs", "prepare.log")
        partial.rename(inputs)

    def settings(self):
        path = self.dir / "settings.json"
        name, total, used = device()
        settings = read_json(path)
        if settings is None:
            settings = {"device_mib": int(total * DEVICE_SHARE),
                        "host_mib": int(free_memory_mib() * HOST_SHARE)}
            write_json(path, settings)
        if total - used < settings["device_mib"]:
            raise Failure(f"another program uses {used} MiB of the {name}. See nvidia-smi")
        return settings

    def keep_proofs(self):
        """Move the kernel proofs of the last attempt to the others. The worker checks each again."""
        attempt, kept = self.dir / "attempt", self.dir / "proofs/kernel"
        kept.mkdir(parents=True, exist_ok=True)
        for proof in attempt.glob("kernel/*.proof"):
            proof.replace(kept / proof.name)
        shutil.rmtree(attempt, ignore_errors=True)

    def prove(self):
        settings, count = self.settings(), cpus()
        inputs, registry, recorded = [self.dir / n for n in ["inputs", "units.vreg", "recorded"]]
        units = len((inputs / "units").read_text().splitlines())
        self.keep_proofs()
        recorder = None
        if not recorded.exists():
            registry.unlink(missing_ok=True)
            workers = max(1, int(count * RECORD_SHARE))
            recorder = self.start(
                [BIN / "vlean-record", inputs / "export.ndjson", registry, workers,
                 "--partition-size", PARTITION_UNITS, "--units", inputs / "units"],
                "record.log", VLEAN_RECORD_PROGRESS="1", VLEAN_RECORD_SHARED_WORKERS="1",
                VLEAN_RECORD_PARTITION_JOBS=str(max(1, workers // WORKERS_PER_POOL)))
        self.say(f"Proving {units} new units" if recorder is None
                 else f"Recording and proving {units} new units")
        worker, minutes = None, 0
        while worker is None or worker.poll() is None:
            if recorder is not None and recorder.poll() is not None:
                if recorder.returncode:
                    raise self.failed("recording", "record.log")
                recorded.touch()
                recorder = None
            following = recorder is not None
            if worker is None and (not following or launcher.read_magic(registry)
                                   == launcher.PARTITIONED_MAGIC):
                worker = self.start(
                    [BIN / "vlean-cuda-worker", self.dir / "attempt", "--stream", registry,
                     inputs / "export.ndjson", settings["device_mib"], settings["host_mib"],
                     "--no-certificates", "--reuse", self.dir / "proofs",
                     "--publish", self.dir / "extension.vlean"],
                    "prove.log", VLEAN_GPU_INITIAL=str(inputs / "initial.vlean"),
                    VLEAN_GPU_FOLLOW=str(int(following)), VLEAN_GPU_DIRECT="1",
                    VLEAN_GPU_FAST_PLAN="1", VLEAN_GPU_DAG_SIZING="1", VLEAN_GPU_PREFETCH="1",
                    VLEAN_GPU_PLAN_JOBS="4", VLEAN_GPU_STREAM_LINKS="1",
                    VLEAN_GPU_EARLY_PUBLICATION="1", VLEAN_GPU_IMPORT_OPENINGS="1",
                    VPMM_PAGE_SIZE=str(32 << 20),
                    RAYON_NUM_THREADS=str(max(1, int(count * PROVE_SHARE)) if following else count))
            elapsed = int(time.monotonic() - self.started) // 60
            if elapsed > minutes:
                minutes = elapsed
                batches = len(list((self.dir / "attempt").glob("kernel/*.proof")))
                self.say(f"{batches} kernel proofs after {minutes} min")
            time.sleep(POLL_SECONDS)
        if worker.returncode:
            raise self.failed("proving", "prove.log")

    def run(self):
        if is_locked(INSTALL / "gpu.lock"):
            self.say("Another job is using the GPU. Waiting for it")
        with locked(INSTALL / "gpu.lock"):
            check_ready()
            self.prepare()
            (self.dir / "extension.vlean").unlink(missing_ok=True)
            self.prove()
        output = Path(self.job["output"])
        partial = output.with_name(output.name + ".partial")
        shutil.copyfile(self.dir / "extension.vlean", partial)
        partial.replace(output)
        self.say(f"Proved in {int(time.monotonic() - self.started)} s")

    def supervise(self):
        def stop(*_):
            signal.signal(signal.SIGTERM, signal.SIG_IGN)
            raise Stopped

        signal.signal(signal.SIGTERM, stop)
        write_text(self.dir / "pid", str(os.getpid()))
        reason = "the work ended without a result. See " + str(self.dir)
        try:
            self.run()
            reason = None
        except Stopped:
            reason = "stopped. The same command goes on from what is finished"
        except (Failure, OSError) as error:
            reason = str(error)
        finally:
            signal.signal(signal.SIGTERM, signal.SIG_IGN)
            launcher.stop(self.children)
            write_json(self.dir / "result.json", {"failure": reason})


def supervise(directory):
    """Leave the session of the caller, who holds the lock of `directory` until this one does."""
    log = (directory / "supervisor.log").open("w")
    return subprocess.Popen([sys.executable, __file__, "--supervise", directory],
                            stdin=subprocess.DEVNULL, stdout=log, stderr=log, start_new_session=True)


def job(args):
    files = [args.export, args.initial, *args.base]
    for path in files:
        if not path.is_file():
            raise Failure(f"no file at {path}")
    if not args.output.parent.is_dir():
        raise Failure(f"no folder for {args.output}")
    return {"export": str(args.export.resolve()), "initial": str(args.initial.resolve()),
            "bases": [str(path.resolve()) for path in [*args.base, LIBRARY]],
            "output": str(args.output.resolve()), "sha256": [digest(path) for path in files]}


def prove(args):
    wanted, directory = job(args), args.work_dir.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    progress = directory / "progress"
    with locked(directory / "start.lock"):
        previous = read_json(directory / "job.json")
        if previous not in [None, wanted]:
            raise Failure(f"{directory} has the work of another job")
        if not is_locked(directory / "run.lock"):
            done = read_json(directory / "result.json")
            if done == {"failure": None} and Path(wanted["output"]).is_file():
                return
            for name in ["result.json", "progress", "pid"]:
                (directory / name).unlink(missing_ok=True)
            progress.touch()
            write_json(directory / "job.json", wanted)
            child = supervise(directory)
            # The supervisor holds the lock before the next command can look at it.
            while child.poll() is None and not is_locked(directory / "run.lock"):
                time.sleep(POLL_SECONDS)
    follow(directory, progress)


def follow(directory, progress):
    with progress.open() as stream:
        while True:
            ended = not is_locked(directory / "run.lock")
            for line in stream:
                print(line, end="", file=sys.stderr, flush=True)
            if ended:
                break
            time.sleep(POLL_SECONDS)
    result = read_json(directory / "result.json")
    if result is None:
        raise Failure(f"the work was killed. The same command goes on from what is finished. "
                      f"See {directory}/supervisor.log")
    if result["failure"] is not None:
        raise Failure(result["failure"])


def stop(directory):
    if not directory.is_dir():
        raise Failure(f"no work in {directory}")
    while is_locked(directory / "run.lock"):
        # A job that has just started has no number yet.
        with contextlib.suppress(FileNotFoundError, ProcessLookupError):
            os.kill(int((directory / "pid").read_text()), signal.SIGTERM)
        time.sleep(POLL_SECONDS)


class Parser(argparse.ArgumentParser):
    def error(self, message):
        raise Failure(f"{message}. See --help")


def main():
    parser = Parser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("export", type=Path, nargs="?", metavar="EXPORT")
    parser.add_argument("--initial", type=Path, metavar="FROM")
    parser.add_argument("--base", type=Path, action="append", default=[], metavar="FILE")
    parser.add_argument("--work-dir", type=Path, metavar="DIR")
    parser.add_argument("-o", "--output", type=Path, metavar="EXTENSION")
    parser.add_argument("--ready", action="store_true")
    parser.add_argument("--stop", type=Path, metavar="DIR")
    parser.add_argument("--supervise", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.supervise:
        with locked(args.supervise / "run.lock"):
            Work(args.supervise).supervise()
    elif args.ready:
        library, name = check_ready()
        print(json.dumps({"library": library, "device": name}))
    elif args.stop:
        stop(args.stop.resolve())
    elif args.export and args.initial and args.work_dir and args.output:
        prove(args)
    else:
        parser.error("expected EXPORT, --initial, --work-dir and -o")


if __name__ == "__main__":
    try:
        main()
    except (Failure, OSError) as error:
        with contextlib.suppress(OSError):
            print(f"error: {error}", file=sys.stderr, flush=True)
        # Leave without flushing closed pipes again.
        os._exit(1)
