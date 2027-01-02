#!/usr/bin/env python3
"""Record an export and prove it on one device at the same time.

The recorder writes REGISTRY one partition at a time. As soon as the file shows that there are
several partitions, the worker starts with VLEAN_GPU_FOLLOW=1 and proves each partition once it is
complete. A registry with a single partition cannot be followed, so the worker then starts after
the recorder has finished. REGISTRY, WORK_DIR and PUBLICATION must not exist.
"""

import argparse
import itertools
import json
import os
from pathlib import Path
import shlex
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
# The first bytes of a registry, from crates/vlean-dag.
SINGLE_MAGIC = b"VLEANDG1"
PARTITIONED_MAGIC = b"VLEANPT1"
POLL_SECONDS = 0.1
STOP_SECONDS = 30
EPILOG = """\
failures: nothing is deleted, replaced or retried.
  If the recorder fails, the worker is stopped at once. The registry is incomplete and must be
  recorded again, but --reuse WORK_DIR can keep the finished proofs.
  If the worker fails, the recorder still runs to its end, because the registry stays useful. The
  script then exits with status 1 and prints a worker command that continues from the registry and
  the finished proofs. Interrupt the script if you do not want to wait for the recorder.
  SIGINT, SIGTERM and SIGHUP stop both processes. The exit status is 128 plus the signal.

environment: passed on to both processes, for example CUDA_VISIBLE_DEVICES, RAYON_NUM_THREADS and
  VLEAN_GPU_FAST_PLAN. Only VLEAN_GPU_FOLLOW is set by this script.

host memory: --host-mib is the budget of the worker. The recorder runs next to it and is not
  counted.

output: the output of both processes, and JSON lines from this script on stdout.
"""

stop_signals = []


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def check_stop():
    if stop_signals:
        print(f"Stopped by {signal.Signals(stop_signals[0]).name}", file=sys.stderr, flush=True)
        raise SystemExit(128 + stop_signals[0])


def emit(event, **fields):
    print(json.dumps({"event": event, **fields}), flush=True)


def positive(text):
    value = int(text)
    if value <= 0:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return value


def new_output(path):
    """The absolute path of an output that does not exist yet."""
    require(path.name and path.parent.is_dir(), f"No parent directory for {path}")
    path = path.parent.resolve() / path.name
    require(not os.path.lexists(path), f"{path} already exists")
    return path


def executable(path):
    require(path.is_file() and os.access(path, os.X_OK), f"No executable at {path}")
    return path.resolve()


def read_magic(registry):
    """The first bytes of the registry, or None if they are not written yet."""
    try:
        with registry.open("rb") as stream:
            magic = stream.read(len(PARTITIONED_MAGIC))
    except FileNotFoundError:
        return None
    if len(magic) < len(PARTITIONED_MAGIC):
        return None
    require(magic in [SINGLE_MAGIC, PARTITIONED_MAGIC], f"{registry} is not a registry")
    return magic


def stop(processes):
    for process in processes:
        if process.poll() is None:
            process.terminate()
    deadline = time.monotonic() + STOP_SECONDS
    for process in processes:
        try:
            process.wait(max(0, deadline - time.monotonic()))
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait()


def start_recorder(args):
    command = [args.recorder, args.export, args.registry, str(args.workers)]
    if args.partition_size is not None:
        command += ["--partition-size", str(args.partition_size)]
    # Follow the partition header as soon as the recorder writes it.
    command.append("--bare")
    return subprocess.Popen(command, stdin=subprocess.DEVNULL)


def worker_command(args, work, reuse):
    # The worker accepts the options only in this order.
    command = [args.worker, work, "--stream", args.registry, args.export,
               str(args.device_mib), str(args.host_mib)]
    if args.no_certificates:
        command.append("--no-certificates")
    if reuse is not None:
        command += ["--reuse", reuse]
    return [*command, "--publish", args.publication]


def start_worker(args, follow):
    emit("start_worker", follow=follow)
    return subprocess.Popen(worker_command(args, args.work_dir, args.reuse),
                            stdin=subprocess.DEVNULL,
                            env={**os.environ, "VLEAN_GPU_FOLLOW": str(int(follow))})


def continue_command(args):
    """A worker command that proves the finished registry in a new directory."""
    proved = any((args.work_dir / "kernel").glob("*.proof"))
    work = next(path for n in itertools.count(1)
                if not os.path.lexists(path := Path(f"{args.work_dir}.{n}")))
    return shlex.join(map(str, worker_command(args, work, args.work_dir if proved else args.reuse)))


def record_and_prove(args):
    recorder = start_recorder(args)
    worker = None
    failure_reported = False
    try:
        while True:
            recorded = recorder.poll()
            proved = None if worker is None else worker.poll()
            # A signal to the process group also ends the children.
            check_stop()
            require(recorded in [None, 0],
                    f"The recorder failed with exit status {recorded}. {args.registry} is not "
                    "complete")
            if worker is None:
                magic = read_magic(args.registry)
                require(recorded is None or magic is not None,
                        f"The recorder wrote no registry to {args.registry}")
                if recorded == 0 or magic == PARTITIONED_MAGIC:
                    worker = start_worker(args, follow=recorded is None)
            elif proved is not None:
                if proved != 0 and not failure_reported:
                    failure_reported = True
                    print(f"The worker failed with exit status {proved}", file=sys.stderr,
                          flush=True)
                    if recorded is None:
                        print("The recorder continues. Interrupt this script to stop it",
                              file=sys.stderr, flush=True)
                if recorded == 0:
                    break
            time.sleep(POLL_SECONDS)
    finally:
        stop([process for process in [worker, recorder] if process is not None])
    require(proved == 0, f"{args.registry} is recorded. After fixing the cause, continue with\n"
            f"{continue_command(args)}")
    require(args.publication.is_file(), f"The worker did not write {args.publication}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, epilog=EPILOG,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("export", type=Path, metavar="EXPORT", help="Lean export (.ndjson)")
    parser.add_argument("registry", type=Path, metavar="REGISTRY", help="New registry (.vreg)")
    parser.add_argument("work_dir", type=Path, metavar="WORK_DIR",
                        help="New directory for the plan and the proofs")
    parser.add_argument("publication", type=Path, metavar="PUBLICATION",
                        help="New publication (.vlean)")
    parser.add_argument("--workers", type=positive, metavar="N",
                        default=len(os.sched_getaffinity(0)),
                        help="Recording threads (default: the available CPUs)")
    parser.add_argument("--partition-size", type=positive, metavar="N",
                        help="Units in a partition (default: that of the recorder)")
    parser.add_argument("--device-mib", type=positive, required=True, metavar="N",
                        help="Device memory budget of the worker")
    parser.add_argument("--host-mib", type=positive, required=True, metavar="N",
                        help="Host memory budget of the worker, without the recorder")
    parser.add_argument("--no-certificates", action="store_true",
                        help="Do not save certificates in WORK_DIR")
    parser.add_argument("--reuse", type=Path, metavar="OLD_DIR",
                        help="Reuse matching kernel proofs of an earlier work directory")
    parser.add_argument("--recorder", type=Path, default=ROOT / "target/release/vlean-record")
    parser.add_argument("--worker", type=Path, default=ROOT / "target/release/vlean-cuda-worker")
    args = parser.parse_args()

    require(args.export.is_file(), f"No export at {args.export}")
    args.export = args.export.resolve()
    outputs = [new_output(path) for path in [args.registry, args.work_dir, args.publication]]
    require(len(set(outputs)) == len(outputs), "The outputs must have different paths")
    args.registry, args.work_dir, args.publication = outputs
    if args.reuse is not None:
        require(args.reuse.is_dir(), f"No work directory at {args.reuse}")
        args.reuse = args.reuse.resolve()
    args.recorder = executable(args.recorder)
    args.worker = executable(args.worker)

    for number in [signal.SIGINT, signal.SIGTERM, signal.SIGHUP]:
        # Leave a signal ignored under nohup or in a background job.
        if signal.getsignal(number) != signal.SIG_IGN:
            signal.signal(number, lambda received, _: stop_signals.append(received))
    started = time.monotonic()
    record_and_prove(args)
    emit("record_and_prove", success=True, publication=str(args.publication),
         seconds=round(time.monotonic() - started, 3))


if __name__ == "__main__":
    main()
