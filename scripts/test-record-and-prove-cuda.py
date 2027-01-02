#!/usr/bin/env python3
"""Test record-and-prove-cuda.py with a stub recorder and worker. Needs no GPU."""

import importlib.util
import json
import os
from pathlib import Path
import shlex
import signal
import struct
import subprocess
import sys
import tempfile
import time
import unittest

SCRIPT = Path(__file__).with_name("record-and-prove-cuda.py")
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("record_and_prove_cuda", SCRIPT)
script = importlib.util.module_from_spec(spec)
spec.loader.exec_module(script)

# A stub registry is a magic, for a partitioned one the number of partitions in one byte, then
# "part" for each partition, and "seal". Files in the control directory select the behavior.
COMMON = """#!%s
import json, os, sys, time
from pathlib import Path

control = Path(os.environ["STUB"])

def has(name):
    return (control / name).exists()

def wait(condition):
    deadline = time.monotonic() + 60
    while not condition():
        if time.monotonic() > deadline:
            sys.exit("stub timeout")
        time.sleep(0.01)

def trace(name):
    (control / f"{name}.json").write_text(json.dumps({"pid": os.getpid(), "args": sys.argv[1:],
        "follow": os.environ.get("VLEAN_GPU_FOLLOW"), "fast": os.environ.get("VLEAN_GPU_FAST_PLAN"),
        "recorded": has("recorded")}))
""" % sys.executable

RECORDER = COMMON + """
trace("recorder")
export, registry, workers, *flags = sys.argv[1:]
units = len(Path(export).read_text().splitlines())
size = int(flags[1]) if flags else units
count = -(-units // size)
if has("slow"):
    time.sleep(0.4)
if has("no-output"):
    sys.exit(0)
output = open(registry, "xb", buffering=0)
magic = b"VLEANPT1" if count > 1 else b"VLEANDG1"
if has("bad-magic"):
    output.write(b"VLEAN???")
    wait(lambda: False)
if has("slow"):
    time.sleep(0.4)
    output.write(magic[:4])
    time.sleep(0.4)
    magic = magic[4:]
output.write(magic + (bytes([count]) if count > 1 else b""))
if count == 1:
    # The worker must not see an unfinished graph.
    time.sleep(0.4)
for i in range(count):
    if count > 1 and i == count - 1:
        # The last partition is written only after the worker has used the first one or failed.
        wait(lambda: has("proved-0") or has("worker-failed"))
        if has("worker-failed"):
            # Let the script see the failure while the recorder runs.
            time.sleep(0.6)
        if has("recorder-hangs"):
            wait(lambda: False)
        if has("recorder-fails"):
            sys.exit("injected recorder failure")
    output.write(b"part")
output.write(b"lies" if has("bad-seal") else b"seal")
(control / "recorded").touch()
if has("late-failure"):
    sys.exit(3)
"""

WORKER = COMMON + """
trace("worker")
work, stream, registry, export, device, host, *flags = sys.argv[1:]
assert stream == "--stream"
flags = [flag for flag in flags if flag != "--no-certificates"]
publication = Path(flags[flags.index("--publish") + 1])
work = Path(work)
work.mkdir()
(work / "kernel").mkdir()

def fail(message):
    (control / "worker-failed").touch()
    sys.exit(message)

if has("worker-fails-first"):
    fail("injected worker failure")
data = lambda: Path(registry).read_bytes()
partitioned = data()[:8] == b"VLEANPT1"
follow = os.environ.get("VLEAN_GPU_FOLLOW") == "1"
if follow:
    assert partitioned
    wait(lambda: len(data()) > 8)
else:
    assert data().endswith(b"seal")
count, at = (data()[8], 9) if partitioned else (1, 8)
for i in range(count):
    wait(lambda: len(data()) >= at + 4 * (i + 1))
    (work / "kernel" / f"{i}.proof").write_text("proof")
    (control / f"proved-{i}").touch()
    if has("worker-fails"):
        fail("injected worker failure")
wait(lambda: len(data()) >= at + 4 * (count + 1))
if not data().endswith(b"seal"):
    fail("finish the registry: incorrect library checksum")
if not has("no-publication"):
    with publication.open("x") as stream:
        stream.write("published")
"""


class RecordAndProve(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.control = Path(temporary.name).resolve()
        for name, text in [("recorder", RECORDER), ("worker", WORKER)]:
            (self.control / name).write_text(text)
            (self.control / name).chmod(0o755)
        # A shell would not keep these names.
        self.export = self.control / "in $(touch shell); 'x.ndjson"
        self.export.write_text("unit\n" * 7)
        self.registry = self.control / "a registry.vreg"
        self.work = self.control / "work dir"
        self.publication = self.control / "out.vlean"

    def test_reads_dag_registry_headers(self):
        fixture = script.ROOT / "crates/vlean-dag/tests/data/PhaseA-3.vreg"
        self.assertEqual(script.read_magic(fixture), script.PARTITIONED_MAGIC)
        first_graph = struct.calcsize("<8sQQ32s")
        self.registry.write_bytes(fixture.read_bytes()[first_graph:first_graph + len(script.SINGLE_MAGIC)])
        self.assertEqual(script.read_magic(self.registry), script.SINGLE_MAGIC)

    def command(self, *arguments):
        return [sys.executable, SCRIPT, self.export, self.registry, self.work, self.publication,
                "--recorder", self.control / "recorder", "--worker", self.control / "worker",
                "--device-mib", "1000", "--host-mib", "2000", "--workers", "3", *arguments]

    def environment(self, **extra):
        env = {k: v for k, v in os.environ.items() if not k.startswith("VLEAN_")}
        return {**env, "STUB": str(self.control), **extra}

    def run_script(self, *arguments, status=0, size=3, env=None):
        started = time.monotonic()
        result = subprocess.run(
            self.command("--partition-size", str(size), *arguments), cwd=self.control,
            env=self.environment(**(env or {})), capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, status, result.stdout + result.stderr)
        # Less than any wait of the stubs.
        self.assertLess(time.monotonic() - started, 20)
        self.assertFalse((self.control / "shell").exists())
        self.assert_stopped()
        return result

    def set(self, *names):
        for name in names:
            (self.control / name).touch()

    def trace(self, name):
        path = self.control / f"{name}.json"
        return json.loads(path.read_text()) if path.exists() else None

    def assert_stopped(self):
        for name in ["recorder", "worker"]:
            if trace := self.trace(name):
                with self.assertRaises(ProcessLookupError, msg=name):
                    os.kill(trace["pid"], 0)

    def assert_recorded(self):
        self.assertEqual(self.registry.read_bytes(), b"VLEANPT1\x03" + b"part" * 3 + b"seal")

    def test_proves_before_the_last_partition(self):
        result = self.run_script(env={"VLEAN_GPU_FAST_PLAN": "1"})
        self.assert_recorded()
        self.assertEqual(self.publication.read_text(), "published")
        self.assertEqual(self.trace("recorder")["args"],
                         [str(self.export), str(self.registry), "3", "--partition-size", "3"])
        worker = self.trace("worker")
        self.assertEqual(worker["args"],
                         [str(self.work), "--stream", str(self.registry), str(self.export),
                          "1000", "2000", "--publish", str(self.publication)])
        self.assertEqual((worker["follow"], worker["fast"]), ("1", "1"))
        self.assertFalse(worker["recorded"])
        self.assertTrue(json.loads(result.stdout.splitlines()[-1])["success"])

    def test_waits_for_a_slow_recorder(self):
        self.set("slow")
        self.run_script()
        self.assertEqual(self.trace("worker")["follow"], "1")
        self.assertTrue(self.publication.exists())

    def test_single_graph_is_not_followed(self):
        for size in ["7", "100"]:
            with self.subTest(size):
                self.run_script(size=size, env={"VLEAN_GPU_FOLLOW": "1"})
                worker = self.trace("worker")
                self.assertEqual((worker["follow"], worker["recorded"]), ("0", True))
                self.assertEqual(self.publication.read_text(), "published")
                self.registry.unlink()
                self.publication.unlink()
                self.work.rename(self.control / f"done-{size}")
                (self.control / "recorded").unlink()

    def test_worker_options(self):
        old = self.control / "old"
        old.mkdir()
        self.run_script("--reuse", "old", "--no-certificates")
        self.assertEqual(self.trace("worker")["args"][6:],
                         ["--no-certificates", "--reuse", str(old),
                          "--publish", str(self.publication)])

    def test_recorder_failure_stops_the_worker(self):
        self.set("recorder-fails")
        result = self.run_script(status=1)
        self.assertIn("injected recorder failure", result.stderr)
        self.assertIn("The recorder failed with exit status 1", result.stderr)
        self.assertFalse(self.publication.exists())
        # What is finished stays.
        self.assertEqual(self.registry.read_bytes(), b"VLEANPT1\x03" + b"part" * 2)
        self.assertTrue((self.work / "kernel/0.proof").exists())

    def test_recorder_failure_after_the_seal(self):
        self.set("late-failure")
        self.assertIn("The recorder failed with exit status 3", self.run_script(status=1).stderr)

    def test_recorder_without_a_valid_registry(self):
        self.set("no-output")
        self.assertIn("wrote no registry", self.run_script(status=1).stderr)
        (self.control / "no-output").unlink()
        self.set("bad-magic")
        self.assertIn("is not a registry", self.run_script(status=1).stderr)
        self.assertIsNone(self.trace("worker"))

    def test_invalid_checksum(self):
        self.set("bad-seal")
        result = self.run_script(status=1)
        self.assertIn("incorrect library checksum", result.stderr)
        self.assertFalse(self.publication.exists())

    def test_worker_failure_lets_the_recorder_finish(self):
        self.set("worker-fails")
        result = self.run_script(status=1)
        self.assertIn("The worker failed with exit status 1", result.stderr)
        self.assertIn("The recorder continues", result.stderr)
        self.assert_recorded()
        self.assertFalse(self.publication.exists())
        # The printed command finishes the run from the registry and the proofs.
        command = shlex.split(result.stderr.splitlines()[-1])
        self.assertEqual(command[1], f"{self.work}.1")
        self.assertEqual(command[command.index("--reuse") + 1], str(self.work))
        (self.control / "worker-fails").unlink()
        subprocess.run(command, env=self.environment(), check=True, timeout=30)
        self.assertEqual(self.publication.read_text(), "published")

    def test_worker_failure_without_proofs(self):
        self.set("worker-fails-first")
        for arguments, reuse in [([], None), (["--reuse", self.control], str(self.control))]:
            with self.subTest(reuse=reuse):
                error = self.run_script(*arguments, status=1).stderr
                command = shlex.split(error.splitlines()[-1])
                found = command[command.index("--reuse") + 1] if "--reuse" in command else None
                self.assertEqual(found, reuse)
                self.registry.unlink()
                self.work.rename(self.control / f"failed-{reuse is None}")

    def test_missing_publication_is_a_failure(self):
        self.set("no-publication")
        self.assertIn("did not write", self.run_script(status=1).stderr)

    def test_interruption(self):
        self.set("recorder-hangs")
        for failing in [False, True]:
            for number in [signal.SIGINT, signal.SIGTERM]:
                with self.subTest(number, failing=failing):
                    self.interrupt(number, failing)

    def interrupt(self, number, failing):
        """Signal the script while the recorder hangs, and the worker waits or has failed."""
        if failing:
            self.set("worker-fails")
        ready = self.control / ("worker-failed" if failing else "proved-0")
        process = subprocess.Popen(
            self.command("--partition-size", "3"), env=self.environment(),
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        self.addCleanup(process.kill)
        deadline = time.monotonic() + 20
        while not ready.exists():
            self.assertLess(time.monotonic(), deadline)
            time.sleep(0.02)
        process.send_signal(number)
        _, error = process.communicate(timeout=20)
        self.assertEqual(process.returncode, 128 + number, error)
        self.assertIn(number.name, error)
        self.assert_stopped()
        self.assertTrue((self.work / "kernel/0.proof").exists())
        self.assertFalse(self.publication.exists())
        self.registry.unlink()
        self.work.rename(self.control / f"stopped-{number}-{failing}")
        for name in ["proved-0", "worker-failed", "worker-fails"]:
            (self.control / name).unlink(missing_ok=True)

    def test_stop_kills_a_process_that_ignores_the_signal(self):
        process = subprocess.Popen(
            [sys.executable, "-c", "import signal, time\n"
             "signal.signal(signal.SIGTERM, signal.SIG_IGN)\n"
             "print('ready', flush=True)\ntime.sleep(60)"], stdout=subprocess.PIPE)
        self.addCleanup(process.stdout.close)
        self.addCleanup(process.kill)
        process.stdout.readline()
        self.addCleanup(setattr, script, "STOP_SECONDS", script.STOP_SECONDS)
        script.STOP_SECONDS = 0.2
        script.stop([process])
        self.assertEqual(process.returncode, -signal.SIGKILL)

    def test_existing_outputs_are_kept(self):
        for path in [self.registry, self.work, self.publication]:
            with self.subTest(path.name):
                path.write_text("old")
                self.assertIn("already exists", self.run_script(status=1).stderr)
                self.assertEqual(path.read_text(), "old")
                path.unlink()
                # A dangling link is an existing output as well.
                path.symlink_to(self.control / "absent")
                self.assertIn("already exists", self.run_script(status=1).stderr)
                path.unlink()
        self.assertIsNone(self.trace("recorder"))

    def test_rejected_arguments(self):
        self.run_script("--workers", "0", status=2)
        self.run_script("--reuse", self.control / "absent", status=1)
        self.run_script("--worker", self.export, status=1)
        self.run_script("--recorder", self.control / "absent", status=1)
        self.publication = self.registry
        self.assertIn("different paths", self.run_script(status=1).stderr)
        self.publication = self.control / "absent/out.vlean"
        self.assertIn("No parent directory", self.run_script(status=1).stderr)
        self.export = self.control / "absent"
        self.assertIn("No export", self.run_script(status=1).stderr)
        self.assertIsNone(self.trace("recorder"))


if __name__ == "__main__":
    unittest.main()
