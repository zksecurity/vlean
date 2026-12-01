#!/usr/bin/env python3
"""Comment ratchet for the Rust sources under crates/.

  scripts/check-comments.py           fail if a file has more or fewer comment lines than its baseline
  scripts/check-comments.py --update  lower the baseline in scripts/comment-baseline.tsv to the tree
  scripts/check-comments.py --list F  print the comment lines of file F
"""

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BASELINE = ROOT / "scripts" / "comment-baseline.tsv"
HINT = (
    "Comments are banned in crates/: record decisions in docs/adr/ and follow-up work in issues "
    "(see .claude/skills/delete-comment/SKILL.md)."
)


def comment_lines(text):
    lines = set()
    i, n, line = 0, len(text), 1

    def advance_to(j):
        nonlocal i, line
        j = min(j, n)
        line += text.count("\n", i, j)
        i = j

    while i < n:
        c = text[i]
        if text.startswith("//", i):
            lines.add(line)
            end = text.find("\n", i)
            advance_to(n if end < 0 else end)
        elif text.startswith("/*", i):
            start, depth, j = line, 1, i + 2
            while j < n and depth:
                if text.startswith("/*", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("*/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            advance_to(j)
            lines.update(range(start, line + 1))
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            advance_to(j + 1)
        elif c == "'":
            if text.startswith("\\", i + 1):
                advance_to(text.find("'", i + 3) + 1)
            elif i + 2 < n and text[i + 2] == "'":
                advance_to(i + 3)
            else:
                advance_to(i + 1)
        elif c.isalnum() or c == "_":
            j = i
            while j < n and (text[j].isalnum() or text[j] == "_"):
                j += 1
            k = j
            while k < n and text[k] == "#":
                k += 1
            if text[i:j] in ("r", "br", "cr") and k < n and text[k] == '"':
                close = '"' + "#" * (k - j)
                end = text.find(close, k + 1)
                advance_to(n if end < 0 else end + len(close))
            else:
                advance_to(j)
        else:
            advance_to(i + 1)
    return lines


def sources():
    out = subprocess.run(
        ["git", "ls-files", "-z", "--", "crates/*.rs"],
        cwd=ROOT,
        check=True,
        capture_output=True,
        text=True,
    ).stdout
    return sorted(p for p in out.split("\0") if p)


def counts():
    result = {}
    for path in sources():
        n = len(comment_lines((ROOT / path).read_text()))
        if n:
            result[path] = n
    return result


def read_baseline():
    baseline = {}
    if BASELINE.exists():
        for row in BASELINE.read_text().splitlines():
            n, path = row.split("\t")
            baseline[path] = int(n)
    return baseline


def main(argv):
    if argv[:1] == ["--list"]:
        text = (ROOT / argv[1]).read_text()
        rows = text.splitlines()
        for number in sorted(comment_lines(text)):
            print(f"{argv[1]}:{number}: {rows[number - 1].strip()}")
        return 0

    current, baseline = counts(), read_baseline()
    grown = {p: n for p, n in current.items() if n > baseline.get(p, 0)}
    shrunk = {p: n for p, n in baseline.items() if current.get(p, 0) < n}

    for path, n in sorted(grown.items()):
        print(f"{path}: {n} comment lines, baseline allows {baseline.get(path, 0)}")
    if grown:
        print(HINT)
        return 1

    if argv[:1] == ["--update"]:
        BASELINE.write_text("".join(f"{n}\t{p}\n" for p, n in sorted(current.items())))
        print(f"baseline: {sum(current.values())} comment lines in {len(current)} files")
        return 0

    for path in sorted(shrunk):
        print(f"{path}: {current.get(path, 0)} comment lines, below the baseline of {baseline[path]}")
    if shrunk:
        print("Lock in the deletions: scripts/check-comments.py --update")
        return 1

    print(f"comments: {sum(current.values())} lines in {len(current)} files, matching the baseline")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
