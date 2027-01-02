#!/usr/bin/env python3
"""Check source citations in Rust and Lean comments and the nested public bus contract.

A citation is `path:a`, `path:a–b` or a bare `:a` (which cites the
file named last before it in the same comment block), with any further comma-separated
ranges. It reports every citation whose file cannot be found or whose range lies outside the
file, and, where the citing text names one declaration just before the citation
(`` `name` (`path:a–b`) `` or `` (`name`, `path:a–b`) ``) and that name occurs in the cited
Lean file, every citation whose range neither contains the name nor lies inside one declaration
whose first line has it.

con-leche citations (`CL:` paths and the con-leche files named without a directory) are checked
against a con-leche checkout passed with `--con-leche PATH`, which must be at the revision pinned
in `fv/lake-manifest.json`; without it they are skipped and counted. A `<rev>:path` citation is
checked against that revision of this repository, and skipped when the clone lacks it.
"""
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SPEC_FAMILIES = ROOT / "fv/Spec/Rules/Families"
NESTED = ROOT / "crates/vlean-circuit/src/rule/nested_public"
RC = "fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean"
CON_LECHE_DIRS = ["Kernel", "Kernel/Inductives", "Verify", "Verify/Inductives", "Complete"]
RUST_DIRS = ["crates/vlean-circuit/src", "crates/vlean-circuit/src/rule", "crates", ""]
RANGES = r"\d+(?:[–-]\d+)?(?:\s*,\s*(?:and\s+)?\d+(?:[–-]\d+)?)*"
PATH = r"(?:[0-9a-f]{8,40}:)?(?:CL:)?(?:…/)?[\w./-]*\w\.(?:lean|rs|tsv|md)|RC|CL:[\w./]+|[A-Z][A-Za-z]+"
CITATION = re.compile(r"(?<![\w/.:])(?P<path>" + PATH + r")?:(?P<ranges>" + RANGES + r")(?!\w|\.\w)")
MENTION = re.compile(r"(?<![\w/.])(?:CL:)?[\w/-]*\w\.lean\b(?!:\d)")
NAMED = re.compile(r"`([A-Za-z_][\w.?!']*)`\s*[(,]?\s*`?\(?$")
LISTED = re.compile(r"`[^`]+`,\s*`[A-Za-z_][\w.?!']*`\s*[(,]?\s*`?\(?$")
DECL = re.compile(r"^(?:@\[|private |protected |noncomputable |partial |unsafe )*"
                  r"(?:def|theorem|lemma|inductive|structure|abbrev|instance|class|mutual|opaque)\b")


def con_leche_rev():
    manifest = json.loads((ROOT / "fv/lake-manifest.json").read_text())
    return next(p["rev"] for p in manifest["packages"] if p["name"].strip("«»") == "con-leche")


def comment_lines(path):
    """(line number, comment text) for every line of `path` that carries comment text."""
    text = path.read_text()
    if not re.search(r":\d", text):
        return []
    lines = text.split("\n")
    if path.suffix == ".rs":
        out = []
        for i, l in enumerate(lines):
            if l.strip().startswith("//"):
                out.append((i + 1, l))
            else:
                out.append((i + 1, None))
        return out
    if path.suffix == ".tsv":
        out = []
        for i, l in enumerate(lines):
            cells = l.split("\t")
            if l.startswith("#"):
                out.append((i + 1, l))
            elif len(cells) > 4:
                out.append((i + 1, cells[4]))
            out.append((i + 1, None))
        return out
    if path.suffix == ".lean":
        kept, depth, i = [], 0, 0
        mask = [False] * len(text)
        while i < len(text):
            if depth == 0 and text.startswith("--", i):
                j = text.find("\n", i)
                j = len(text) if j < 0 else j
                for k in range(i, j):
                    mask[k] = True
                i = j
            elif text.startswith("/-", i):
                depth += 1
                mask[i] = mask[i + 1] = True
                i += 2
            elif depth and text.startswith("-/", i):
                depth -= 1
                mask[i] = mask[i + 1] = True
                i += 2
            else:
                mask[i] = depth > 0
                i += 1
        line, start = 1, 0
        for k, ch in enumerate(text + "\n"):
            if k == len(text) or ch == "\n":
                seg = "".join(c if mask[start + n] else " " for n, c in enumerate(text[start:k]))
                kept.append((line, seg if seg.strip() else None))
                line, start = line + 1, k + 1
        return kept
    return [(i, l if l.strip() else None) for i, l in enumerate(lines, 1)]


class Resolver:
    def __init__(self, con_leche, lean_src):
        self.con_leche = con_leche
        self.lean_src = lean_src
        self.cache = {}

    def has(self, rev):
        """Whether this clone has revision `rev` (a shallow clone may not)."""
        r = subprocess.run(["git", "cat-file", "-e", f"{rev}^{{commit}}"], cwd=ROOT,
                           capture_output=True)
        return r.returncode == 0

    def lines(self, key):
        """The lines of the resolved file `key`, or None."""
        if key in self.cache:
            return self.cache[key]
        kind, rev, rel = key
        out = None
        if kind == "repo":
            if rev:
                r = subprocess.run(["git", "show", f"{rev}:{rel}"], cwd=ROOT,
                                   capture_output=True, text=True)
                out = r.stdout.split("\n") if r.returncode == 0 else None
            elif (ROOT / rel).is_file():
                out = (ROOT / rel).read_text().split("\n")
        elif kind == "cl":
            p = self.con_leche / "ConLeche" / rel
            out = p.read_text().split("\n") if p.is_file() else None
        elif kind == "core":
            p = self.lean_src / rel
            out = p.read_text().split("\n") if p.is_file() else None
        self.cache[key] = out
        return out

    def resolve(self, token):
        """('repo', rev, path) | ('cl', None, path) | ('skip', reason, token) | None."""
        m = re.match(r"([0-9a-f]{8,40}):(.*)", token)
        if m:
            return self.resolve_at(m.group(1), m.group(2).replace("…/", ""))
        rev = None
        token = token.replace("…/", "")
        if token == "RC":
            return ("repo", rev, RC)
        if token.startswith("Init/"):
            if self.lean_src:
                return ("core", None, token)
            return ("skip", "Lean core", token)
        if token.startswith("CL:"):
            return ("cl", None, token[3:])
        if "." not in token.rsplit("/", 1)[-1]:
            token += ".lean"
        name = token.rsplit("/", 1)[-1]
        if token.endswith(".lean"):
            if "/" in token and (ROOT / token).is_file():
                return ("repo", rev, token)
            hits = sorted(str(p.relative_to(ROOT)) for p in (ROOT / "fv/Spec").rglob(name))
            if not hits and (SPEC_FAMILIES / ("NestedPublic" + name)).is_file():
                hits = [f"fv/Spec/Rules/Families/NestedPublic{name}"]
            hits = [h for h in hits if h.endswith(token)]
            if hits:
                return ("repo", rev, hits[0])
            if "/" in token:
                return ("cl", None, token)
            for d in CON_LECHE_DIRS:
                rel = f"{d}/{name}"
                if self.con_leche is None or (self.con_leche / "ConLeche" / rel).is_file():
                    if self.con_leche is None:
                        return ("cl", None, f"?/{name}")
                    return ("cl", None, rel)
            return None
        for d in RUST_DIRS:
            rel = f"{d}/{token}".lstrip("/")
            if (ROOT / rel).is_file():
                return ("repo", None, rel)
        hits = sorted(str(p.relative_to(ROOT)) for p in (ROOT / "crates").rglob(name)
                      if str(p).endswith(token))
        return ("repo", None, hits[0]) if len(hits) == 1 else None

    def resolve_at(self, rev, token):
        """A `<rev>:path` citation, resolved in that revision's tree only: ('repo', rev, path),
        None when that tree has no such file, or a skip when this clone lacks the revision (a
        shallow clone), whatever the path names at `HEAD`."""
        if not self.has(rev):
            return ("skip", "absent revision", token)
        tree = self.tree(rev)
        for d in RUST_DIRS + ["fv/Spec", "fv/Spec/Rules/Families"]:
            rel = f"{d}/{token}".lstrip("/")
            if rel in tree:
                return ("repo", rev, rel)
        hits = [path for path in tree if path.endswith("/" + token)]
        return ("repo", rev, hits[0]) if len(hits) == 1 else None

    def tree(self, rev):
        """The paths of revision `rev`'s tree."""
        if ("tree", rev) not in self.cache:
            r = subprocess.run(["git", "ls-tree", "-r", "--name-only", rev], cwd=ROOT,
                               capture_output=True, text=True)
            self.cache[("tree", rev)] = set(r.stdout.split("\n")) if r.returncode == 0 else set()
        return self.cache[("tree", rev)]


def decl(body, a):
    """The first line of the top-level declaration that contains line `a`."""
    i = a
    while i > 1 and not DECL.match(body[i - 1]):
        i -= 1
    return i


def named_in(body, name, a, b):
    """Lines `a..b` contain `name`, or lie in one declaration whose header line names it."""
    if any(name in body[i - 1] for i in range(a, b + 1)):
        return True
    d = decl(body, a)
    return d == decl(body, b) and name in body[d - 1]


def ranges(text):
    for part in re.split(r"\s*,\s*(?:and\s+)?", text):
        a, _, b = part.replace("-", "–").partition("–")
        yield int(a), int(b or a)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--con-leche", type=Path)
    parser.add_argument("--strict", action="store_true",
                        help="read Lean core from the pinned toolchain and reject skipped citations")
    args = parser.parse_args()
    con_leche = args.con_leche
    if con_leche:
        r = subprocess.run(["git", "rev-parse", "HEAD"], cwd=con_leche, capture_output=True,
                           text=True)
        if r.stdout.strip() != con_leche_rev():
            sys.exit(f"{con_leche} is not at the pinned con-leche revision {con_leche_rev()}")
    lean_src = None
    if args.strict:
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT / "fv", text=True)
        lean_src = Path(prefix.strip()) / "src/lean"
    resolver = Resolver(con_leche, lean_src)
    absent = "0" * 40
    assert resolver.resolve(f"{absent}:crates/vlean-circuit/src/rule/nested.rs") == (
        "skip", "absent revision", "crates/vlean-circuit/src/rule/nested.rs"
    ), "a citation at a revision this clone lacks is skipped, even of a file deleted since"
    files = [NESTED / "contract.tsv", ROOT / "docs/nested-public/contract.md"]
    files += sorted((ROOT / "fv/Spec").rglob("*.lean"))
    files += sorted((ROOT / "fv/Proof").rglob("*.lean"))
    files += sorted((ROOT / "crates").rglob("*.rs"))
    # The generated contract modules repeat the TSV citations.
    files = [f for f in files if f.name != "contract.rs"]
    total = skipped = 0
    failures = []
    for f in files:
        last = None
        for n, text in comment_lines(f):
            if text is None:
                last = None
                continue
            events = sorted([(m.start(), m) for m in CITATION.finditer(text)]
                            + [(m.start(), m) for m in MENTION.finditer(text)],
                            key=lambda e: e[0])
            for _, m in events:
                if m.re is MENTION:
                    last = resolver.resolve(m.group(0)) or last
                    continue
                token = m.group("path")
                if token:
                    key = resolver.resolve(token)
                    if token and re.fullmatch(r"[A-Z][A-Za-z]+", token) and key is None:
                        continue
                    last = key = key or ("missing", None, token)
                else:
                    key = last
                where = f"{f.relative_to(ROOT)}:{n}"
                cite = m.group(0)
                total += 1
                if key is None:
                    failures.append(f"{where}: `{cite}` cites no file named before it")
                    continue
                kind, extra, rel = key
                if kind == "missing":
                    failures.append(f"{where}: `{cite}`: no file {rel}")
                    continue
                if kind == "skip" or (kind == "cl" and con_leche is None):
                    if args.strict:
                        failures.append(f"{where}: cannot check `{cite}` ({extra or 'missing con-leche'})")
                    else:
                        skipped += 1
                    continue
                body = resolver.lines(key)
                if body is None:
                    failures.append(f"{where}: `{cite}`: no file {rel}")
                    continue
                size = len(body) - (1 if body and body[-1] == "" else 0)
                named = NAMED.search(text[:m.start()])
                if LISTED.search(text[:m.start()]) or not rel.endswith(".lean"):
                    named = None
                name = named.group(1).rsplit(".", 1)[-1] if named else None
                if name and not any(name in line for line in body):
                    name = None  # a label of the citing text, not a declaration of the file
                if name and (re.match(r"(Np|Cl)[A-Z]", name) or name in ("none", "some")):
                    name = None
                for a, b in ranges(m.group("ranges")):
                    if not 1 <= a <= b <= size:
                        failures.append(f"{where}: `{cite}`: {rel} has {size} lines")
                    elif name and not named_in(body, name, a, b):
                        failures.append(f"{where}: `{cite}`: `{name}` is not in {rel}:{a}–{b}")
    for line in failures:
        print(line)
    note = f", {skipped} skipped (con-leche, an absent revision, or Lean core)" if skipped else ""
    print(f"{total} citations, {len(failures)} failing{note}")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
