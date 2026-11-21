# Dispositions for independent verification of G6

The independent build reproduced recording, replay and core equivalence, the
30 controls, all eight serialized keys, seven mutation results and both count
checks at 4bd48d9. [Unedited verifier report](g6-independent-verification.md).

**F1.** Row 92 matches the parent of 1f11523. At introduction in 1636b92,
its decision included a drafter’s supersession sentence. Row 100 now records
the supersession under the coordinator’s name. Row 94 entered as a drafting
row at 1636b92. Its first User version at d03ec85 and the version at aa80188
included drafter interpretations. At 05e387e only the owner’s words remained.
The coordinator confirmed these two exceptions to comparison against the
introducing commit. Row 95 matches 1539bd4, which placed the owner’s two
sentences in Appendix A. The G5 disposition now identifies row 100.

**F2.** With raised limits the verifier recorded unit 3679 in 50 s. The
2,455,939 retained rows and 6.39 GB peak exceed the standard live-row and
private-memory budgets. Replay matched the importer and the cutter exceeded
its separate 8 GiB scope. Section 10.24 and the results table identify this
as a size limit. The count still uses the standard-budget outcome.

**F3.** The cost report now calculates the verifier’s bootstrap using seeds
1 through 30. It holds the projected population, measured inputs, nine
packed-only donors and additional planning allowance fixed. Within each
stratum it resamples successful cost donors with replacement, then assigns
those costs to unmeasured units and repeats placement. All 30 proof counts
and proof-hour results match the independent run. End-to-end hours add the
archived planning allowance to each replicate’s pipeline hours. The range
is conditional on this population and timing model. Every pre-existing field
of count.json matches 4bd48d9 after excluding the added bootstrap object.
[Costs, seeds and replicate results](../judgment-split/count.json).

**D-a and timing.** The results table identifies the cutter screen. The
verifier’s 108 s cut for 18394 left 12 s before the deadline. Section 10.24
records the sensitivity to load. ROADMAP lists the four follow-ups as unstarted.

**W1, N1 and N2.** The row-local mutation tests exercise the registered
constraint programs using test lookup tables. The unsealed-stage case
exercises the full trace debugger. The append-only oracle arena assumption
and the verifier’s inert mutation hooks are documented in the independent
report. The verifier regenerated keys and ran the suites from clean archives.

## History audit

Run from the repository root. This compares complete row bytes, including
the line ending. It includes source cells such as `User` and `User; revised`,
which the earlier comma-only count missed.

```sh
python3 - <<'PYTHON'
import hashlib, re, subprocess

def git(*args):
    return subprocess.check_output(["git", *args])

def design(rev):
    return git("show", rev + ":DESIGN.md")

def user_rows(rev):
    appendix = design(rev).split(b"## Appendix A.", 1)[1].split(b"## Appendix B.", 1)[0]
    rows = {}
    for line in appendix.splitlines(keepends=True):
        cells = line.rstrip().split(b"|")
        if re.match(rb"^\| \d+ \|", line) and cells[-2].strip().startswith(b"User"):
            rows[int(cells[1])] = line
    return rows

base, current = user_rows("3c49b83"), user_rows("HEAD")
assert base.items() <= current.items()
print(f"{len(base)} baseline User rows match 3c49b83")
later = current.keys() - base.keys()
assert later == {92, 94, 95}
for n, rev in [(92, "1f11523^"), (94, "05e387e"), (95, "1539bd4")]:
    assert current[n] == user_rows(rev)[n]
    if n == 95:
        assert n not in user_rows(rev + "^")
    print(f"row {n} matches {rev}")
def section(rev):
    return design(rev).split(b"### 7.3 ", 1)[1].split(b"### 7.4 ", 1)[0]
assert section("3c49b83") == section("HEAD")
print("section 7.3 matches 3c49b83, SHA-256",
      hashlib.sha256(b"### 7.3 " + section("HEAD")).hexdigest())
PYTHON
```

```text
42 baseline User rows match 3c49b83
row 92 matches 1f11523^
row 94 matches 05e387e
row 95 matches 1539bd4
section 7.3 matches 3c49b83, SHA-256 d49544407a501a26f161d30ece00a1f77c07fa937d590b7fad2b1a07643fbace
```

## Acceptance

Both commands exited successfully. The strict check reproduced the regenerated
count and evidence index. The historical G4 recalibration also reproduced.

```sh
python3 scripts/judgment-split-demo.py --count-strict --check
python3 scripts/judgment-split-demo.py --calibrate-g4 --check
```

The updated count.json SHA-256 is `baf39d02996e4f59d2a1669c830251075516846a48a46bc49b02e2718701c03d`.
The earlier regression receipt identifies the count before the cost supplement.
