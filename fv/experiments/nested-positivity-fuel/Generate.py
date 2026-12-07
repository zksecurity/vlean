#!/usr/bin/env python3
"""Generate a small-source nested block with a long inherited positivity walk."""

import argparse

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("arrows", type=int)
parser.add_argument("--pad", type=int, default=0, help="inert lets in the new constructor")
args = parser.parse_args()
if args.arrows < 0 or args.pad < 0:
    parser.error("arrows and --pad must be nonnegative")

field = "C T"
if args.pad:
    field = "(" + "".join(f"let _pad{i} : A := A.a; " for i in range(args.pad)) + field + ")"

print(f"""set_option genSizeOf false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

inductive A : Type where
  | a

inductive C (α : Type) : Type where
  | mk : ({"A → " * args.arrows}α) → C α

inductive T : Type where
  | mk : {field} → T""")
