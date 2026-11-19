#!/usr/bin/env python3
"""Coverage supervisor regressions. Build vlean-coverage in release mode first."""
import json
import os
from pathlib import Path
import signal
import socket
import sqlite3
import subprocess
import tempfile
import threading
from concurrent.futures import ThreadPoolExecutor
import unittest

import coverage as scan


class SupervisorTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(dir=scan.ROOT / "target")
        self.addCleanup(self.temp.cleanup)
        self.work = Path(self.temp.name)

    def fixture(self, name, *options):
        out = self.work / name
        subprocess.run([scan.ROOT / "target/release/vlean-coverage",
                        scan.ROOT / f"tests/lean/{name}.ndjson", out, *options],
                       check=True, capture_output=True, text=True, timeout=120)
        return [json.loads(line) for line in (out / "units.ndjson").read_text().splitlines()]

    def test_shard_indices_keep_and_air(self):
        selection = self.work / "indices"
        selection.write_text("[0,3,4]")
        keep = self.work / "certificates"
        rows = self.fixture("PhaseA", "--jobs", "1", "--shard", "0/2", "--indices", selection,
                            "--air", "--keep", keep)
        self.assertEqual([r["index"] for r in rows], [0, 4])
        self.assertTrue(all(r["class"] == "ok" and r["phase"] == "air" for r in rows))
        self.assertEqual(sorted(f.name for f in keep.iterdir()), ["0.bin", "4.bin"])

    def test_memory_exit_and_replacement(self):
        rows = self.fixture("InitRecorderFailures", "--jobs", "2", "--private-mib", "1")
        self.assertEqual(len(rows), 338)
        self.assertTrue(any(r["sub_class"] == "private-mib" and r["observed_private_kib"] > 1024 for r in rows))
        self.assertTrue(all(r["class"] != "not-attempted" for r in rows))

    def test_timeout_and_worker_exit(self):
        for stall in (False, True):
            path = self.work / str(stall)
            with socket.socket(socket.AF_UNIX) as listener:
                listener.bind(str(path))
                listener.listen()
                child = os.fork()
                if child == 0:
                    sock, _ = listener.accept()
                    sock.sendall(f"{os.getpid()}\n".encode())
                    sock.recv(32)
                    if stall:
                        signal.pause()
                    os._exit(0)
                try:
                    row = scan.Worker().run({"index": 0}, path, .1, ({}, threading.Lock()), 768)
                    self.assertEqual(row["sub_class"], "wall-seconds" if stall else "worker-exit")
                finally:
                    try:
                        os.kill(child, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    os.waitpid(child, 0)

    def test_ordered_prefix_survives_a_later_failure(self):
        release = threading.Event()
        spool = self.work / "rows.sqlite"
        def process(unit):
            if unit["index"] == 4:
                if not release.wait(5):
                    raise RuntimeError("output blocked behind a later unit")
                raise ValueError("test worker failed")
            return unit
        with ThreadPoolExecutor(2) as pool:
            rows = scan.ordered_rows(pool, process, iter([{"index": 2}, {"index": 4}]), spool, 2)
            self.assertEqual(next(rows)["index"], 2)
            release.set()
            with self.assertRaisesRegex(ValueError, "test worker failed"):
                next(rows)
        with sqlite3.connect(spool) as db:
            self.assertEqual(db.execute("SELECT id FROM results").fetchall(), [(2,)])


if __name__ == "__main__":
    unittest.main()
