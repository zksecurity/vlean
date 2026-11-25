"""Negative tests for the saved judgment-split evidence. Operates on in-memory copies."""
import runpy
import unittest
from pathlib import Path
from unittest.mock import patch


count = runpy.run_path(str(Path(__file__).with_name("judgment-split-demo.py")))["count_strict"]
read = count.__globals__["read"]


class CountEvidenceTests(unittest.TestCase):
    def reject(self, filename, mutation, error):
        def read_mutated(path):
            result = read(path)
            if path.name == filename:
                mutation(result)
            return result

        with patch.dict(count.__globals__, read=read_mutated), self.assertRaises(error):
            count(check=True)

    def test_incorrect_prefix_export_core(self):
        def change(records):
            records[0]["measured"]["export_cores"][0][0] ^= 1

        self.reject("prefix.json", change, ValueError)

    def test_incorrect_sample_import_address(self):
        def change(sample):
            native = next(unit["native"] for unit in sample["units"].values()
                          if unit.get("native", {}).get("imports"))
            native["imports"][0][0] ^= 1

        self.reject("sample.json.gz", change, ValueError)

    def test_over_budget_prefix_piece(self):
        def change(records):
            records[0]["measured"]["pieces"][0]["cost"]["rows"] = 250001

        self.reject("prefix.json", change, AssertionError)


if __name__ == "__main__":
    unittest.main()
