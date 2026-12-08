"""List nested blocks in an existing export without loading its expression DAG.

This is census preparation, not a certificate check or an accepted-prefix proof.
Only name records and inductive headers are decoded. Byte spans identify the
unchanged header lines for later dependency-closure extraction.
"""

import argparse
import json
import time
from pathlib import Path


def inventory(source: Path, destination: Path):
    before = source.stat()
    names = {0: ""}
    blocks = []
    offset = 0
    last_progress = time.monotonic()
    started = last_progress
    with source.open("rb") as stream:
        for line_number, line in enumerate(stream, 1):
            if line.startswith(b'{"in":'):
                row = json.loads(line)
                part = row.get("str", row.get("num"))
                suffix = part["str"] if "str" in part else str(part["i"])
                prefix = names[part["pre"]]
                names[row["in"]] = prefix + ("." if prefix else "") + suffix
            elif b'"numNested":' in line:
                row = json.loads(line)
                block = row["inductive"]
                if any(t.get("numNested", 0) > 0 for t in block["types"]):
                    item = {
                        "ordinal": len(blocks),
                        "names": [names[t["name"]] for t in block["types"]],
                        "name_ids": [t["name"] for t in block["types"]],
                        "numNested": [t.get("numNested", 0) for t in block["types"]],
                        "constructors": len(block["ctors"]),
                        "recursors": len(block["recs"]),
                        "line": line_number,
                        "offset": offset,
                        "length": len(line),
                    }
                    blocks.append(item)
                    print(json.dumps(item), flush=True)
            offset += len(line)
            if time.monotonic() - last_progress >= 60:
                print(json.dumps({"progress_bytes": offset, "lines": line_number,
                                  "nested_blocks": len(blocks)}), flush=True)
                last_progress = time.monotonic()
    after = source.stat()
    if (before.st_size, before.st_mtime_ns) != (after.st_size, after.st_mtime_ns):
        raise RuntimeError("export changed during inventory")
    result = {"source": str(source), "size": offset, "lines": line_number,
              "source_mtime_ns": after.st_mtime_ns,
              "elapsed_seconds": time.monotonic() - started, "complete": True,
              "nested_blocks": len(blocks), "blocks": blocks}
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: value for key, value in result.items() if key != "blocks"}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    inventory(args.source, args.destination)
