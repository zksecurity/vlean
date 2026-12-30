#!/usr/bin/env python3
"""Test prove.py with stand-ins for the programs that it runs. Needs no GPU."""

import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest

HERE = Path(__file__).resolve().parent

# Files in the folder $STUB choose what the programs do. Each program adds a line to `calls`.
COMMON = """#!%s
import json, os, sys, time
from pathlib import Path

control = Path(os.environ["STUB"])
env = {k: v for k, v in os.environ.items() if k.startswith(("VLEAN", "VPMM", "RAYON", "CUDA"))}
name = Path(sys.argv[0]).name

def has(name):
    return (control / name).exists()

def call():
    with (control / "calls").open("a") as out:
        out.write(json.dumps({"name": name, "pid": os.getpid(), "args": sys.argv[1:], "env": env}) + "\\n")

def hold(name):
    deadline = time.monotonic() + 30
    while has(name):
        if time.monotonic() > deadline:
            sys.exit("stand-in timeout")
        time.sleep(0.01)
""" % sys.executable

PROGRAMS = {
    "nvidia-smi": """
print("Stand-in GPU, 32607, " + ("9000" if has("busy-gpu") else "10"))
""",
    "vlean-gpu-plan": """
call()
if has("bad-initial"):
    print('{"event": "x"}')
    sys.exit("error: wrong keys")
_, export, initial, out, *bases = sys.argv[1:]
out = Path(out)
out.mkdir()
(out / "export.ndjson").write_text("export")
(out / "initial.vlean").write_text("initial")
(out / "units").write_text("0\\n1\\n5\\n")
""",
    "vlean-record": """
call()
Path(sys.argv[2]).write_bytes(b"VLEANPT1" if has("partitioned") else b"VLEANDG1")
hold("hold-recorder")
if has("bad-recorder"):
    sys.exit("error: a unit cannot be recorded")
""",
    "vlean-cuda-worker": """
if len(sys.argv) == 1:
    sys.exit(1 if has("no-cuda") else 2)
call()
work = Path(sys.argv[1])
(work / "kernel").mkdir(parents=True)
reused = Path(sys.argv[sys.argv.index("--reuse") + 1])
(control / "reused").write_text(json.dumps(sorted(p.name for p in reused.glob("kernel/*"))))
(work / "kernel/a.proof").write_text("a")
hold("hold-worker")
if has("bad-worker"):
    print('{"event": "x"}')
    sys.exit("error: one unit does not fit")
Path(sys.argv[-1]).write_text("extension")
""",
}


class ProveTest(unittest.TestCase):
    def setUp(self):
        self.temp = Path(tempfile.mkdtemp(prefix="vlean-gpu-prove-"))
        self.addCleanup(shutil.rmtree, self.temp, ignore_errors=True)
        root, self.home, self.control = [self.temp / n for n in ["root", "home", "control"]]
        install, release, tools = self.home / "vlean-gpu", root / "target/release", self.temp / "bin"
        for path in [root / "scripts/gpu", release, tools, install / "cuda/lib", self.control]:
            path.mkdir(parents=True)
        self.script = root / "scripts/gpu/prove.py"
        shutil.copy(HERE / "prove.py", self.script)
        shutil.copy(HERE.parent / "record-and-prove-cuda.py", root / "scripts")
        for name, code in PROGRAMS.items():
            path = (tools if name == "nvidia-smi" else release) / name
            path.write_text(COMMON + code)
            path.chmod(0o755)
        (install / "libjemalloc.so.2").symlink_to("/lib/x86_64-linux-gnu/libm.so.6")
        (install / "Mathlib.vlean").write_text('{"k":"header","after":"abcd"}\n')
        self.env = {**os.environ, "HOME": str(self.home), "STUB": str(self.control),
                    "PATH": f"{tools}:{os.environ['PATH']}"}
        self.export, self.initial = self.temp / "export.ndjson", self.temp / "from.vlean"
        self.export.write_text("an export")
        self.initial.write_text("a proof")
        self.work, self.output = self.temp / "job/work", self.temp / "job/new.vlean"
        self.work.parent.mkdir()

    def set(self, *names):
        for name in names:
            (self.control / name).touch()

    def clear(self, *names):
        for name in names:
            (self.control / name).unlink()

    def command(self, work=None, output=None):
        return [sys.executable, self.script, self.export, "--initial", self.initial, "--work-dir",
                work or self.work, "-o", output or self.output]

    def start(self, *args, **kwargs):
        child = subprocess.Popen(self.command(*args), env=self.env, stderr=subprocess.PIPE,
                                 text=True, **kwargs)
        self.addCleanup(child.stderr.close)
        self.addCleanup(child.wait)
        self.addCleanup(child.kill)
        return child

    def run_script(self, *args):
        return subprocess.run([sys.executable, self.script, *args], env=self.env, text=True,
                              capture_output=True, timeout=60)

    def prove(self):
        result = subprocess.run(self.command(), env=self.env, text=True, capture_output=True,
                                timeout=60)
        return result.returncode, result.stderr

    def calls(self, name=None):
        path = self.control / "calls"
        lines = path.read_text().splitlines() if path.exists() else []
        calls = [json.loads(line) for line in lines]
        return [call for call in calls if name in [None, call["name"]]]

    def wait_for(self, name, count=1):
        self.wait(lambda: len(self.calls(name)) >= count)

    def wait(self, condition):
        deadline = time.monotonic() + 30
        while not condition():
            self.assertLess(time.monotonic(), deadline, "timeout")
            time.sleep(0.01)

    def test_a_run_writes_the_extension_and_is_not_repeated(self):
        code, said = self.prove()
        self.assertEqual(code, 0, said)
        self.assertEqual(self.output.read_text(), "extension")
        self.assertIn("Recording and proving 3 new units\n", said)
        plan, record, worker = self.calls()
        self.assertEqual(plan["args"][-1], str(self.home / "vlean-gpu/Mathlib.vlean"))
        self.assertEqual(record["args"][-2:], ["--units", str(self.work / "inputs/units")])
        device, host = map(int, worker["args"][4:6])
        self.assertEqual(device, int(32607 * 0.92))
        self.assertGreater(host, 0)
        self.assertEqual(worker["env"]["VLEAN_GPU_INITIAL"], str(self.work / "inputs/initial.vlean"))
        self.assertEqual(worker["env"]["VLEAN_GPU_FOLLOW"], "0")
        self.assertEqual(self.prove(), (0, ""))
        self.assertEqual(len(self.calls()), 3)

    def test_proving_starts_while_several_partitions_are_recorded(self):
        self.set("partitioned", "hold-recorder")
        child = self.start()
        self.wait_for("vlean-cuda-worker")
        self.assertEqual(self.calls("vlean-cuda-worker")[0]["env"]["VLEAN_GPU_FOLLOW"], "1")
        self.clear("hold-recorder")
        self.assertEqual(child.wait(30), 0)

    def test_a_failed_run_goes_on_from_what_is_finished(self):
        self.set("bad-worker")
        code, said = self.prove()
        self.assertEqual(code, 1)
        self.assertTrue(said.endswith("error: proving failed:\nerror: one unit does not fit\n"), said)
        self.assertFalse(self.output.exists())
        self.clear("bad-worker")
        self.assertEqual(self.prove()[0], 0)
        self.assertEqual([call["name"] for call in self.calls()],
                         ["vlean-gpu-plan", "vlean-record", "vlean-cuda-worker", "vlean-cuda-worker"])
        self.assertEqual(json.loads((self.control / "reused").read_text()), ["a.proof"])
        first, second = self.calls("vlean-cuda-worker")
        self.assertEqual(first["args"], second["args"])

    def test_a_failed_recording_is_repeated_and_keeps_the_proofs(self):
        self.set("partitioned", "bad-recorder", "hold-recorder", "hold-worker")
        child = self.start()
        self.wait_for("vlean-cuda-worker")
        self.wait(lambda: (self.work / "attempt/kernel/a.proof").exists())
        self.clear("hold-recorder")
        _, said = child.communicate(timeout=30)
        self.assertEqual(child.returncode, 1)
        self.assertIn("a unit cannot be recorded", said)
        self.clear("bad-recorder", "hold-worker")
        self.assertEqual(self.prove()[0], 0)
        self.assertEqual(len(self.calls("vlean-record")), 2)
        self.assertEqual(json.loads((self.control / "reused").read_text()), ["a.proof"])

    def test_the_work_outlives_its_command_and_another_one_follows_it(self):
        self.set("hold-worker")
        first = self.start(start_new_session=True)
        self.wait_for("vlean-cuda-worker")
        os.killpg(first.pid, signal.SIGKILL)
        first.wait()
        second = self.start()
        self.assertIn("Checking", second.stderr.readline())
        self.clear("hold-worker")
        self.assertEqual(second.wait(30), 0)
        self.assertEqual(len(self.calls()), 3)

    def test_a_closed_connection_does_not_end_the_work(self):
        self.set("hold-worker")
        child = subprocess.Popen(self.command(), env=self.env, stderr=subprocess.PIPE)
        child.stderr.close()
        self.wait_for("vlean-cuda-worker")
        self.clear("hold-worker")
        self.assertEqual(child.wait(30), 1)
        self.wait(self.output.exists)

    def test_stop_ends_the_work_and_keeps_what_is_finished(self):
        self.set("hold-worker")
        child = self.start()
        self.wait_for("vlean-cuda-worker")
        self.wait(lambda: (self.work / "attempt/kernel/a.proof").exists())
        self.assertEqual(self.run_script("--stop", self.work).returncode, 0)
        _, said = child.communicate(timeout=30)
        self.assertEqual(child.returncode, 1)
        self.assertIn("error: stopped", said)
        with self.assertRaises(ProcessLookupError):
            os.kill(self.calls("vlean-cuda-worker")[0]["pid"], 0)
        self.assertEqual(self.run_script("--stop", self.work).returncode, 0)
        self.clear("hold-worker")
        self.assertEqual(self.prove()[0], 0)
        self.assertEqual(len(self.calls("vlean-record")), 1)

    def test_a_killed_supervisor_takes_its_programs_with_it(self):
        self.set("hold-worker")
        child = self.start()
        self.wait_for("vlean-cuda-worker")
        os.kill(int((self.work / "pid").read_text()), signal.SIGKILL)
        _, said = child.communicate(timeout=30)
        self.assertEqual(child.returncode, 1)
        self.assertIn("the work was killed", said)
        worker = Path(f"/proc/{self.calls('vlean-cuda-worker')[0]['pid']}")
        self.wait(lambda: not worker.exists() or ") Z " in (worker / "stat").read_text())

    def test_one_job_at_a_time_uses_the_gpu(self):
        self.set("hold-worker")
        first = self.start()
        self.wait_for("vlean-cuda-worker")
        second = self.start(self.temp / "job/work-2", self.temp / "job/new-2.vlean")
        self.assertIn("Waiting for it", second.stderr.readline())
        self.assertEqual(len(self.calls("vlean-gpu-plan")), 1)
        self.clear("hold-worker")
        self.assertEqual([first.wait(30), second.wait(30)], [0, 0])

    def test_refusals(self):
        self.set("bad-initial")
        code, said = self.prove()
        self.assertEqual(code, 1)
        self.assertTrue(said.endswith("error: reading the inputs failed:\nerror: wrong keys\n"), said)
        self.export.write_text("another export")
        code, said = self.prove()
        self.assertEqual(code, 1)
        self.assertIn("has the work of another job", said)
        self.export.unlink()
        self.assertIn("no file at", self.prove()[1])
        self.assertEqual(self.run_script("--ready", "--wrong").returncode, 1)

    def test_another_program_on_the_gpu_is_refused(self):
        self.set("busy-gpu")
        code, said = self.prove()
        self.assertEqual(code, 1)
        self.assertIn("another program uses 9000 MiB", said)

    def test_ready(self):
        result = self.run_script("--ready")
        self.assertEqual(json.loads(result.stdout), {"library": "abcd", "device": "Stand-in GPU"})
        self.set("no-cuda")
        self.assertIn("does not start", self.run_script("--ready").stderr)
        (self.home / "vlean-gpu/Mathlib.vlean").unlink()
        result = self.run_script("--ready")
        self.assertEqual(result.returncode, 1)
        self.assertIn("setup.sh", result.stderr)


if __name__ == "__main__":
    unittest.main()
