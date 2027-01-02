#!/usr/bin/env python3
"""Check local Markdown links and references to numbered sections."""
from functools import cache
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
LINK = re.compile(r"\[[^\]\n]*\]\(([^\s)]+)\)")
SECTION = re.compile(
    r"\b(DESIGN(?:\.md)?|docs/(?:rules|hashing|nested-public/contract)\.md)"
    r"`?\s+(?:section\s+|§\s*)?(\d+(?:\.\d+)*)\b"
)
HEADINGS = re.compile(r"^#{1,6} +(.+)$", re.M)
DESIGN_REF = re.compile(r"\b(decision|question)s? (\d+(?:(?:, | and )\d+)*)\b", re.I)


@cache
def anchors(path):
    headings = HEADINGS.findall(path.read_text())
    return {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") for h in headings}


def resolves(source, url):
    link = urlsplit(url)
    if link.scheme or link.netloc:
        return True
    target = (source.parent / unquote(link.path)).resolve() if link.path else source
    if not target.is_relative_to(ROOT) or not target.exists():
        return False
    fragment = unquote(link.fragment)
    if not fragment:
        return True
    if target.suffix == ".md" and fragment in anchors(target):
        return True
    if target.is_file() and (match := re.fullmatch(r"L(\d+)(?:-L(\d+))?", fragment)):
        start, end = match.groups()
        return 1 <= int(start) <= int(end or start) <= len(target.read_bytes().splitlines())
    return False


def report(path, text, match, message):
    line = text.count("\n", 0, match.start()) + 1
    print(f"{path}:{line}: {message}")


@cache
def sections(name):
    path = ROOT / ("DESIGN.md" if name == "DESIGN" else name)
    return set(re.findall(r"^#{2,} (\d+(?:\.\d+)*)\b", path.read_text(), re.M))


def missing_design_refs(text):
    log = text.partition("## Appendix A.")[2].partition("### A.2")[0]
    ids = {
        "decision": set(re.findall(r"^\| (\d+) \|", log, re.M)),
        "question": set(re.findall(r"^- \*\*(\d+)\. ", text, re.M)),
    }
    for ref in DESIGN_REF.finditer(text):
        kind = ref[1].lower()
        for number in re.findall(r"\d+", ref[2]):
            if number not in ids[kind]:
                yield ref, f"unknown {kind} {number}"


def main():
    files = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "*.md", "*.rs", "*.lean", "*.py", "*.toml"],
        cwd=ROOT, text=True,
    )
    failed = False
    for name in files.split("\0"):
        path = ROOT / name
        if not path.is_file():
            continue
        text = path.read_text()
        if name == "DESIGN.md":
            for ref, message in missing_design_refs(text):
                report(name, text, ref, message)
                failed = True
        if path.suffix == ".md":
            for link in LINK.finditer(text):
                if not resolves(path, link[1]):
                    report(name, text, link, f"broken link {link[1]}")
                    failed = True
        if "docs/" in text or "DESIGN" in text:
            for ref in SECTION.finditer(text):
                if ref[2] not in sections(ref[1]):
                    report(name, text, ref, f"unknown section {ref[2]} in {ref[1]}")
                    failed = True
    return failed


if __name__ == "__main__":
    sys.exit(main())
