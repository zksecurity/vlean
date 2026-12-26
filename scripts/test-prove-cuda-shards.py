#!/usr/bin/env python3
"""Test prove-cuda-shards.py with a stub worker. Needs no GPU."""

import fcntl
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest

SCRIPT = Path(__file__).with_name("prove-cuda-shards.py")
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("prove_cuda_shards", SCRIPT)
script = importlib.util.module_from_spec(spec)
spec.loader.exec_module(script)

# Follows the file protocol of vlean-cuda-worker. A valid proof is "proof KEY PID".
STUB = """#!%s
import fcntl, hashlib, json, os, sys, time
from pathlib import Path

control = Path(os.environ["STUB"])
work, arguments = Path(sys.argv[1]), sys.argv[2:]
device = os.environ["CUDA_VISIBLE_DEVICES"]
recursive = arguments == ["--recursive"]
if recursive and (control / "no-recursion").exists():
    sys.exit(2)
index, count = (0, 1) if recursive else map(int, arguments[1].split("/"))
assert recursive or arguments[0] == "--shard"
try:
    lock = open(work / "run.lock", "a")
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
except OSError as error:
    sys.exit(str(error))

def trace(event):
    with (control / "trace").open("a") as stream:
        stream.write(json.dumps({"event": event, "device": device, "work": str(work),
            "recursive": recursive, "threads": os.environ.get("RAYON_NUM_THREADS"),
            "order": os.environ["CUDA_DEVICE_ORDER"]}) + "\\n")

trace("start")
data = (work / "plan.json").read_bytes()
assert hashlib.sha256(data).hexdigest() == (work / "plan.sha256").read_text().strip()
for name in ["kernel", "links", "joins"]:
    (work / name).mkdir(exist_ok=True)
print("not JSON", flush=True)
batches = json.loads(data)["batches"]
cells = {batch["key"]: batch["shape"]["padded_cells"] for batch in batches}
loads, shards = [0] * min(count, len(cells)), {}
for key in sorted(cells, key=lambda key: (-cells[key], key)):
    shards[key] = loads.index(min(loads))
    loads[shards[key]] += cells[key]
for i, batch in enumerate(batches):
    key = batch["key"]
    if shards[key] != index:
        continue
    if (control / f"fail-{i}").exists():
        print("injected failure", file=sys.stderr)
        sys.exit(1)
    proof = work / "kernel" / f"{key}.proof"
    created = True
    if proof.exists():
        created = not proof.read_text().startswith(f"proof {key} ")
        if created:
            n = 0
            while (work / "kernel" / f"{key}.invalid.{n}").exists():
                n += 1
            os.link(proof, work / "kernel" / f"{key}.invalid.{n}")
    if created:
        certificate = (work / "certificates" / key).read_bytes()
        assert hashlib.sha256(certificate).hexdigest() == key
        partial = proof.with_suffix(".partial")
        partial.write_text(f"proof {key} {os.getpid()}")
        partial.rename(proof)
    if not (control / f"silent-{i}").exists():
        print(json.dumps({"event": "job", "stage": "kernel", "index": i, "created": created,
                          "success": True}), flush=True)
    if (control / f"hang-{i}").exists():
        trace("hang")
        print('{"event": "job", "sta', end="", flush=True)
        time.sleep(60)
time.sleep(0.3)
if recursive:
    (work / "joins/0.proof").write_text("final")
    print(json.dumps({"event": "job", "stage": "join", "index": 0, "created": True,
                      "success": True}), flush=True)
trace("end")
""" % sys.executable


class AssignShards(unittest.TestCase):
    """The same cases are in crates/vlean-cuda-worker/src/run.rs."""

    def test_cases(self):
        big = 2**64 - 1
        for batches, count, expected, loads in [
            ([("a", 5), ("b", 9), ("c", 4), ("d", 3)], 2, [1, 0, 1, 0], [12, 9]),
            ([("d", 7), ("b", 7), ("c", 7), ("a", 7)], 2, [1, 1, 0, 0], [14, 14]),
            ([("a", 6), ("b", 5), ("a", 6), ("c", 4)], 2, [0, 1, 0, 1], [6, 9]),
            ([("a", 1), ("b", 5), ("a", 6)], 2, [0, 1, 0], [6, 5]),
            ([("b", 0), ("a", 0), ("c", 1)], 3, [1, 1, 0], [1, 0, 0]),
            ([("a", big), ("b", big), ("c", big), ("d", 1)], 2, [0, 1, 0, 1],
             [2 * big, big + 1]),
            ([("a", 1), ("b", 2)], big, [1, 0], [2, 1]),
        ]:
            with self.subTest(batches=batches, count=count):
                shards, found = script.assign_shards(batches, count)
                self.assertEqual([shards[key] for key, _ in batches], expected)
                self.assertEqual(found, loads)

    def test_digest(self):
        batches = []
        for i in range(1000):
            digest = hashlib.sha256(f"batch {i % 900}".encode()).digest()
            batches.append((digest.hex(), digest[0] << digest[1] % 24))
        result = hashlib.sha256()
        for count in [1, 2, 3, 8, 64, 899, 900, 901, 2**64 - 1]:
            shards, _ = script.assign_shards(batches, count)
            for key, _ in batches:
                result.update(f"{shards[key]}\n".encode())
        self.assertEqual(result.hexdigest(),
                         "ed4cf6de08093cda081fe47811aec9a4d0bee2b189d2b2509a3606d66296eb02")


class ProveShards(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.control = Path(temporary.name).resolve()
        self.worker = self.control / "worker"
        self.worker.write_text(STUB)
        self.worker.chmod(0o755)
        self.plan = self.control / "plan"
        (self.plan / "certificates").mkdir(parents=True)
        self.keys = []
        for i in range(12):
            data = f"certificate {i}".encode()
            self.keys.append(hashlib.sha256(data).hexdigest())
            (self.plan / "certificates" / self.keys[-1]).write_bytes(data)
        # Identical batches share a key.
        self.keys.append(self.keys[0])
        self.write_plan()

    def batches(self):
        """Keys with uneven sizes, some of them equal."""
        return [(key, 1 + int(key[0], 16) ** 2) for key in self.keys]

    def shard_of(self, key, count=2):
        return script.assign_shards(self.batches(), count)[0][key]

    def write_plan(self):
        plan = json.dumps({"version": 1, "budget": {"device_mib": 4096, "host_mib": 1000},
                           "batches": [{"key": key, "shape": {"padded_cells": cells}}
                                       for key, cells in self.batches()]}).encode()
        (self.plan / "plan.json").write_bytes(plan)
        (self.plan / "plan.sha256").write_text(hashlib.sha256(plan).hexdigest() + "\n")

    def command(self, *arguments):
        return [sys.executable, SCRIPT, self.plan, "--worker", self.worker, *arguments]

    def environment(self, **extra):
        env = {k: v for k, v in os.environ.items()
               if not k.startswith("CUDA_") and k != "RAYON_NUM_THREADS"}
        return {**env, "STUB": str(self.control), **extra}

    def run_script(self, *arguments, status=0, devices="0,1", host="8000", env=None):
        result = subprocess.run(
            self.command("--devices", devices, "--host-mib", host, *arguments),
            env=self.environment(**(env or {})), capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, status, result.stdout + result.stderr)
        return [json.loads(line) for line in result.stdout.splitlines()], result.stderr

    def trace(self):
        path = self.control / "trace"
        return [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []

    def proof(self, key):
        return self.plan / "kernel" / f"{key}.proof"

    def shard_proof(self, key, count=2):
        return (self.plan / "shards" / f"{self.shard_of(key, count)}-of-{count}" / "kernel"
                / f"{key}.proof")

    def proofs(self):
        return {key: self.proof(key).read_text() for key in self.keys}

    def assert_complete(self):
        for key, text in self.proofs().items():
            self.assertTrue(text.startswith(f"proof {key} "))
        self.assertEqual(list((self.plan / "kernel").glob("*.partial")), [])

    def totals(self, events):
        shards = [event for event in events if event["event"] == "shard"]
        return tuple(sum(event[name] for event in shards)
                     for name in ["assigned", "proved", "reused", "linked"])

    def interrupt(self, number):
        """Signal the script while a worker hangs on batch 3, which it has proved."""
        hang = self.control / "hang-3"
        hang.touch()
        process = subprocess.Popen(
            self.command("--devices", "0,1", "--host-mib", "8000"), env=self.environment(),
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        self.addCleanup(process.kill)
        deadline = time.monotonic() + 20
        while not any(event["event"] == "hang" for event in self.trace()):
            self.assertLess(time.monotonic(), deadline)
            time.sleep(0.02)
        process.send_signal(number)
        _, error = process.communicate(timeout=20)
        hang.unlink()
        return process.returncode, error

    def test_prove_and_resume(self):
        events, _ = self.run_script("--recursive")
        self.assert_complete()
        self.assertEqual(self.totals(events), (13, 12, 1, 12))
        self.assertEqual(events[-2]["kernel_rebuilt"], 0)
        self.assertTrue(events[-1]["success"])
        self.assertEqual((self.plan / "joins/0.proof").read_text(), "final")
        trace = self.trace()
        self.assertEqual([e["event"] for e in trace],
                         ["start", "start", "end", "end", "start", "end"])
        self.assertEqual({e["device"] for e in trace[:2]}, {"0", "1"})
        self.assertTrue(trace[4]["recursive"] and trace[4]["device"] == "0")
        self.assertIsNone(trace[4]["threads"])
        self.assertEqual({e["order"] for e in trace}, {"PCI_BUS_ID"})
        self.assertEqual({e["threads"] for e in trace[:2]},
                         {str(max(1, len(os.sched_getaffinity(0)) // 2))})
        for key in self.keys:
            certificate = self.shard_proof(key).parents[1] / "certificates" / key
            self.assertTrue(certificate.samefile(self.plan / "certificates" / key))
            self.assertTrue(self.shard_proof(key).samefile(self.proof(key)))

        before = self.proofs()
        for arguments, devices in [([], "1,0"), (["--shards", "5"], "3")]:
            events, _ = self.run_script(*arguments, devices=devices)
            self.assertEqual(self.totals(events), (13, 0, 13, 0))
            self.assertEqual(self.proofs(), before)

    def test_host_memory_limits_concurrency(self):
        events, _ = self.run_script("--shards", "3", devices="0,1,2", host="1999")
        self.assertEqual(events[0]["concurrent"], 1)
        self.assertEqual([e["event"] for e in self.trace()], ["start", "end"] * 3)
        self.assert_complete()

    def test_more_shards_than_devices(self):
        self.run_script("--shards", "4", devices="7", env={"RAYON_NUM_THREADS": "3"})
        trace = self.trace()
        self.assertEqual([e["event"] for e in trace], ["start", "end"] * 4)
        self.assertEqual({(e["device"], e["threads"]) for e in trace}, {("7", "3")})
        self.assert_complete()

    def test_empty_shards_start_no_worker(self):
        self.keys = [self.keys[0]]
        self.write_plan()
        self.run_script(devices="0,1,2,3")
        self.assertEqual(len(self.trace()), 2)
        self.assert_complete()

    def test_far_more_shards_than_batches(self):
        events, _ = self.run_script("--shards", str(2**64 - 1), devices="0,1,2,3")
        self.assertEqual(sorted(events[0]["assigned"]), [1] * 11 + [2])
        self.assertEqual(self.totals(events), (13, 12, 1, 12))
        self.assert_complete()

    def test_shard_directories_of_another_assignment(self):
        # An unlinked proof is used if its key is still in that shard and ignored otherwise.
        for index in range(2):
            kernel = self.plan / "shards" / f"{index}-of-2" / "kernel"
            kernel.mkdir(parents=True)
            for key in self.keys[:6]:
                (kernel / f"{key}.proof").write_text(f"proof {key} old-{index}")
        events, _ = self.run_script()
        self.assertEqual(self.totals(events), (13, 6, 7, 12))
        self.assert_complete()
        for key in self.keys[:6]:
            self.assertEqual(self.proof(key).read_text(), f"proof {key} old-{self.shard_of(key)}")

    def test_repair_keeps_rejected_proof(self):
        self.run_script()
        damaged = self.proof(self.keys[3])
        before = self.proofs()
        damaged.unlink()
        damaged.write_text("damaged")
        events, _ = self.run_script()
        self.assertEqual(self.totals(events), (13, 1, 12, 1))
        self.assert_complete()
        self.assertEqual(damaged.with_suffix(".invalid.0").read_text(), "damaged")
        after = self.proofs()
        self.assertEqual([k for k in before if before[k] != after[k]], [self.keys[3]])
        # Damage in place also reaches the link of the shard.
        damaged.write_text("again")
        self.run_script()
        self.assert_complete()
        self.assertEqual(damaged.with_suffix(".invalid.1").read_text(), "again")

    def test_replacement_survives_a_killed_parent(self):
        self.run_script()
        key = self.keys[3]
        proof = self.shard_proof(key)
        # The worker replaced a bad proof, but the parent did not link the new one.
        rejected = proof.with_suffix(".invalid.0")
        self.proof(key).unlink()
        self.proof(key).write_text("damaged")
        os.link(self.proof(key), rejected)
        replacement = proof.read_text()
        events, _ = self.run_script()
        self.assertEqual(self.totals(events), (13, 0, 13, 1))
        self.assertEqual(self.proof(key).read_text(), replacement)

    def test_failure_stops_the_run_and_keeps_finished_proofs(self):
        failing = next(i for i in range(12)
                       if self.shard_of(self.keys[i]) != self.shard_of(self.keys[3]))
        (self.control / f"fail-{failing}").touch()
        (self.control / "hang-3").touch()
        started = time.monotonic()
        _, error = self.run_script("--recursive", status=1)
        self.assertLess(time.monotonic() - started, 20)
        self.assertIn("injected failure", error)
        self.assertFalse(any(event["recursive"] for event in self.trace()))
        self.assertFalse(self.proof(self.keys[failing]).exists())
        kept = {path: path.read_text() for path in (self.plan / "kernel").glob("*.proof")}
        (self.control / f"fail-{failing}").unlink()
        (self.control / "hang-3").unlink()
        self.run_script()
        self.assert_complete()
        self.assertEqual({path: path.read_text() for path in kept}, kept)

    def test_missing_job_is_a_failure(self):
        (self.control / "silent-3").touch()
        self.run_script("--recursive", status=1)
        self.assertFalse(self.proof(self.keys[3]).exists())

    def test_interruption(self):
        for number in [signal.SIGINT, signal.SIGTERM]:
            with self.subTest(number):
                status, error = self.interrupt(number)
                self.assertEqual(status, 128 + number, error)
                self.assertIn(number.name, error)
                self.assertTrue(self.proof(self.keys[3]).exists())
                (self.control / "trace").unlink()
        # The workers are gone, otherwise their locks would refuse this run.
        self.run_script()
        self.assert_complete()

    def test_locks(self):
        self.run_script()
        for directory in [self.plan, self.plan / "shards/0-of-2"]:
            with (directory / "run.lock").open("a") as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)
                _, error = self.run_script(status=1)
                self.assertIn(f"already in use: {directory}\n", error)

    def test_recursion_support_is_checked_first(self):
        (self.control / "no-recursion").touch()
        _, error = self.run_script("--recursive", status=1)
        self.assertIn("cannot run --recursive", error)
        self.assertEqual(self.trace(), [])

    def test_rejected_arguments(self):
        uuid = "GPU-01234567-89ab-cdef-0123-456789abcdef"
        for devices in ["", "0,", "0,0", "-1", "00", "0, 1", "GPU-0123", f"0,{uuid}"]:
            with self.subTest(devices):
                self.run_script(f"--devices={devices}", status=2)
        self.run_script("--shards", "1", status=1)
        self.run_script("--shards", "0", status=2)
        self.run_script(host="999", status=1)
        self.run_script(status=1, env={"CUDA_VISIBLE_DEVICES": "1,2"})
        self.assertEqual(self.trace(), [])
        self.run_script(devices=uuid)

    def test_rejected_plans(self):
        plan = self.plan / "plan.json"
        data = plan.read_bytes()
        plan.write_bytes(data + b" ")
        self.assertIn("Checksum mismatch", self.run_script(status=1)[1])
        plan.write_bytes(data)
        certificate = self.plan / "certificates" / self.keys[3]
        moved = self.control / "moved"
        certificate.rename(moved)
        certificate.symlink_to(moved)
        self.assertIn("Expected a regular file", self.run_script(status=1)[1])
        (self.plan / "plan.sha256").unlink()
        self.assertIn("No finished plan", self.run_script(status=1)[1])
        self.assertEqual(self.trace(), [])


if __name__ == "__main__":
    unittest.main()
