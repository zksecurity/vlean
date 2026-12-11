#!/usr/bin/env python3
"""Shares repeated subterms of a corpus: every form or list of at least MIN characters that occurs
at least twice becomes one `(def h<n> …)` line, emitted before its first use, and each occurrence
becomes `(ref h<n>)`. A line's own form, a case's `(args …)` form and a definition's value stay in
place. Reads the corpus on stdin, writes the shared corpus on stdout; deterministic."""
import sys
from collections import Counter

MIN = 40


def parse(text):
    toks = text.replace("(", " ( ").replace(")", " ) ").replace("[", " [ ").replace("]", " ] ").split()
    pos = 0

    def go():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t in ("(", "["):
            close = ")" if t == "(" else "]"
            out = []
            while toks[pos] != close:
                out.append(go())
            pos += 1
            return (t, out)
        return t

    s = go()
    assert pos == len(toks), text[:200]
    return s


def show(s):
    if isinstance(s, str):
        return s
    t, xs = s
    close = ")" if t == "(" else "]"
    return t + " ".join(show(x) for x in xs) + close


def count(s, counts):
    if isinstance(s, str):
        return
    text = show(s)
    if len(text) >= MIN:
        counts[text] += 1
    for x in s[1]:
        count(x, counts)


def main():
    lines = [parse(l) for l in sys.stdin.read().splitlines() if l.strip()]
    counts = Counter()
    for l in lines:
        for x in l[1][1:]:
            if isinstance(x, tuple) and x[1] and x[1][0] == "args":
                for y in x[1][1:]:
                    count(y, counts)
            else:
                count(x, counts)
    names = {}
    out = []

    def share(s, pending):
        if isinstance(s, str):
            return s
        text = show(s)
        if counts.get(text, 0) >= 2:
            if text not in names:
                body = (s[0], [share(x, pending) for x in s[1]])
                names[text] = "h%d" % len(names)
                pending.append("(def %s %s)" % (names[text], show(body)))
            return ("(", ["ref", names[text]])
        return (s[0], [share(x, pending) for x in s[1]])

    for l in lines:
        pending = []
        t, xs = l
        kind = xs[0]
        if kind == "def":
            new = [xs[0], xs[1], (xs[2][0], [share(y, pending) for y in xs[2][1]]) if isinstance(xs[2], tuple) else xs[2]]
        else:
            new = [xs[0], xs[1], xs[2]]
            for x in xs[3:]:
                if isinstance(x, tuple) and x[1] and x[1][0] == "args":
                    new.append((x[0], [x[1][0]] + [share(y, pending) for y in x[1][1:]]))
                else:
                    new.append(share(x, pending))
        out.extend(pending)
        out.append(show((t, new)))
    sys.stdout.write("\n".join(out) + "\n")


main()
