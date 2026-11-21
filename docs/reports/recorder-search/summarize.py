"""Summarize G6 x86-64 stack samples, using nm -nCS --defined-only output."""
from bisect import bisect_right
from collections import Counter
import argparse
import json
from pathlib import Path
import struct
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("folder", type=Path)
parser.add_argument("scans", nargs="+", type=Path)
parser.add_argument("--last", type=int, help="summarize only the final N CPU samples")
args = parser.parse_args()
folder = args.folder
symbols = []
for line in (folder / "symbols").read_text().splitlines():
    fields = line.split(None, 3)
    if len(fields) == 4 and fields[2] in ("t", "T", "w", "W"):
        start, size = (int(x, 16) for x in fields[:2])
        symbols.append((start, start + size, fields[3]))
symbols.sort()
starts = [s[0] for s in symbols]


def symbol(pc):
    idx = bisect_right(starts, pc) - 1
    if idx >= 0 and pc < symbols[idx][1]:
        return symbols[idx][2]
    return None


for scan in args.scans:
    for line in scan.read_text().splitlines():
        row = json.loads(line)
        inclusive, leaves = Counter(), Counter()
        samples = (folder / "stacks" / f"{row['pid']}.pcs").read_bytes()
        if args.last is not None:
            if args.last < 1:
                parser.error("--last requires a positive sample count")
            samples = samples[-520 * args.last:]
        for pcs in struct.iter_unpack("=65Q", samples):
            names = [s for pc in pcs if pc and (s := symbol(pc))]
            inclusive.update(set(names))
            leaves.update(names[:1])
        print(json.dumps(dict(index=row["index"], port_ms=row.get("port_ms"),
                              load=row["load"], seconds=row["wall_seconds"],
                              phase=row.get("phase"), samples=len(samples)//520,
                              inclusive=sorted(inclusive.items(), key=lambda item: (-item[1], item[0]))[:45], leaves=leaves.most_common(15))))
