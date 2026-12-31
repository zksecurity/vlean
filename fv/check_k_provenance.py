#!/usr/bin/env python3
"""Check K's source-to-VK setup correspondence using disposable tagged rebuilds."""

from __future__ import annotations

import argparse
import hashlib
import random
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
K = REPO / "fv" / "Proof" / "K"
AUDIT = REPO / "fv" / "k_provenance"
TARGET = REPO / "target" / "k-provenance"
MODULUS = 2013265921

# Closed inventory for manual inspection of coefficient-producing code, group
# construction and keygen. Cargo.lock pins the external lowering under review.
INSPECTED = (
    "crates/vlean-circuit/src",
    "crates/vlean-hash/src",
    "crates/vlean-circuit/Cargo.toml",
    "crates/vlean-hash/Cargo.toml",
    "crates/vlean-cert/src/schema.rs",
    "docs/rule-fields.json",
    "docs/nested-public",
    "Cargo.lock",
)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def check_source_pin() -> None:
    for name in INSPECTED:
        root = REPO / name
        files = sorted(f for f in root.rglob("*") if f.suffix in {".rs", ".json"}) if root.is_dir() else [root]
        digest = hashlib.sha256()
        for file in files:
            digest.update(str(file.relative_to(REPO)).encode())
            digest.update(b"\0")
            digest.update(hashlib.sha256(file.read_bytes()).digest())
        line = f"{digest.hexdigest()}  {name}"
        require(line in (AUDIT / "source.sha256").read_text().splitlines(),
                f"reinspect K setup coefficient paths before refreshing source pin: {line}")


def cargo(repo: Path, *args: str, tags: Path | None = None) -> None:
    env = [f"CARGO_TARGET_DIR={TARGET}", "CARGO_BUILD_JOBS=2", "RAYON_NUM_THREADS=2"]
    if tags is not None:
        env.append(f"VLEAN_K_PROVENANCE_TAGS={tags}")
    subprocess.run(
        ["systemd-run", "--user", "--scope", "--quiet",
         "-p", "MemoryMax=4G", "-p", "MemorySwapMax=0",
         "--", "env", *env, "cargo", "run", "--offline", "--locked", "--release", "--quiet", *args],
        cwd=repo, check=True,
    )


def compare_file(generated: Path, committed: Path) -> None:
    require(generated.read_bytes() == committed.read_bytes(), f"export differs: {committed}")


def read_setup() -> tuple[list[tuple[str, tuple[int, ...], int]], list[tuple[int, int, int, int]]]:
    slots_lean = (K / "CandidateSlots.lean").read_text()
    digests = re.findall(r'^  \("([^"]+)", #v\[([0-9, ]+)\]\),$', slots_lean, re.M)
    roots_text = (K / "SetupData.lean").read_text().split("def roots : Array Nat := #[\n")[1]
    roots = re.findall(r"^  (\d+), -- (.+)$", roots_text.split("\n]")[0], re.M)
    require(len(digests) == len(roots) == 125, "expected 125 ordered setup digests")
    quotient = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
    aliases = {
        f"quotient {i} {part}": f"reserved {part} {name}"
        for i, name in enumerate(quotient) for part in ("name", "address")
    }
    digests_by_label = {label: tuple(map(int, words.split(", "))) for label, words in digests}
    roots_by_label = {label: int(root) for root, label in roots}
    require(len(digests_by_label) == len(roots_by_label) == 125, "duplicate setup labels")
    entries = []
    labels_by_root: dict[int, str] = {}
    roots_by_digest: dict[tuple[int, ...], int] = {}
    for (label, _), (root, root_label) in zip(digests, roots):
        words = digests_by_label[label]
        root = int(root)
        require(label == root_label and len(words) == 8 and all(0 <= w < MODULUS for w in words),
                f"bad setup digest or root: {label}")
        canonical = aliases.get(label, label)
        require(words == digests_by_label[canonical] and root == roots_by_label[canonical],
                f"alias {label} does not share the full digest and setup root of {canonical}")
        require(labels_by_root.setdefault(root, canonical) == canonical,
                f"undocumented setup root alias: {label}")
        require(roots_by_digest.setdefault(words, root) == root,
                f"equal digest from different setup roots: {label}")
        entries.append((label, words, root))

    signed = [value for _, words, _ in entries for word in words for value in (word, -word % MODULUS)]
    require(len(signed) == 2000, "expected 2000 signed setup parameters")
    slots = []
    for air, body in re.findall(r"^private def slots(\d+) : Array SetupSlot := #\[\n(.*?)\n\]",
                               slots_lean, re.M | re.S):
        for node, concrete, param in re.findall(r"⟨(\d+), (\d+), (\d+)⟩", body):
            index, word, pid = int(node), int(concrete), int(param)
            require(pid < len(signed) and signed[pid] == word, f"invalid signed slot AIR {air} node {index}")
            slots.append((int(air), index, word, pid))
    require(len(slots) == len({(air, node) for air, node, _, _ in slots}) == 3016,
            "expected 3016 distinct setup slots")
    return entries, slots


def write_tags(directory: Path, entries: list, slots: list, seed: int) -> tuple[Path, Path]:
    tags = directory / "tags.tsv"
    substitutions = directory / "substitutions.txt"
    rng = random.Random(seed)
    used = {0, 1, MODULUS - 1}
    for _, words, _ in entries:
        used.update(words)
        used.update(-word % MODULUS for word in words)

    by_root = {}
    signed = []
    with tags.open("w") as out:
        for label, words, root in entries:
            if root not in by_root:
                fresh = []
                while len(fresh) < 8:
                    word = rng.randrange(2, MODULUS - 1)
                    if word not in used:
                        fresh.append(word)
                        used.update((word, -word % MODULUS))
                by_root[root] = fresh
            tagged = by_root[root]
            signed.extend(value for word in tagged for value in (word, -word % MODULUS))
            print(label, " ".join(map(str, (*words, *tagged))), sep="\t", file=out)
    with substitutions.open("w") as out:
        for air, node, concrete, param in slots:
            print(air, node, concrete, signed[param], file=out)
    return tags, substitutions


def copy_workspace(destination: Path) -> None:
    tracked = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "Cargo.toml", "Cargo.lock", "rust-toolchain.toml",
         ".cargo", "crates", "docs/nested-public", "docs/rule-fields.json",
         "third_party", "tests", "zk-wrapper"],
        cwd=REPO,
    )
    for name in tracked.decode().split("\0"):
        if name:
            path = destination / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(REPO / name, path)
    binary = destination / "crates/vlean-join/src/bin/compare_vk.rs"
    binary.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(AUDIT / "compare_vk.rs", binary)


def instrument(repo: Path) -> None:
    src = repo / "crates/vlean-circuit/src"
    for file in src.rglob("*.rs"):
        text = file.read_text()
        if file == src / "air/group.rs":
            # Preserve the actual compression when evaluating a padding witness.
            require(text.count("vlean_hash::compress") == 1, "review group padding compression")
            continue
        if file == src / "air.rs":
            site = "return vlean_hash::compress(&vlean_hash::ZERO, &header.map(|limb| limb.offset))"
            require(text.count(site) == 1, "review static header fold")
            text = text.replace(site, site.replace("::compress", "::fold_header"))
        # No wildcard forwarding: an unknown hash API used by a K AIR fails the offline build.
        updated = re.sub(r"\bvlean_hash\b", "crate::audit_hash", text)
        if file == src / "lib.rs":
            updated += "\nmod audit_hash;\n"
        if updated != file.read_text():
            file.write_text(updated)
    shutil.copyfile(AUDIT / "hash_sources.rs", src / "audit_hash.rs")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs-only", action="store_true",
                        help="check the reviewed sources, aliases and signed slots without rebuilding")
    args = parser.parse_args()
    check_source_pin()
    entries, slots = read_setup()
    if args.inputs_only:
        print(f"Checked reviewed K sources, {len(entries)} setup digests and {len(slots)} signed slots")
        return
    TARGET.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="run-", dir=TARGET) as tmp:
        directory = Path(tmp)
        concrete = directory / "production-export"
        cargo(REPO, "-p", "vlean-join", "--example", "export_j0_vk", "--", "--kernel", str(concrete))
        expected_files = {"CandidateSlots.lean", "Generated.lean", "LiteralInventory.md",
                          *(f"Data{i}.lean" for i in range(16))}
        require({f.name for f in concrete.iterdir()} == expected_files, "K export inventory changed")
        for name in sorted(expected_files):
            compare_file(concrete / name, K / name)
        setup_data = directory / "SetupData.lean"
        cargo(REPO, "-p", "vlean-verify", "--features", "setup-trace", "--example", "export_k_setup",
              "--", str(setup_data))
        compare_file(setup_data, K / "SetupData.lean")
        print("Matched the committed production K and setup exports", flush=True)

        checkout = directory / "workspace"
        copy_workspace(checkout)
        snapshot = directory / "production.vk"
        binary = ("-p", "vlean-join", "--bin", "compare_vk", "--")
        cargo(checkout, *binary, "record", str(snapshot))
        instrument(checkout)
        for seed in (0x4B01, 0x4B02, 0x4B03):
            tags, substitutions = write_tags(directory, entries, slots, seed)
            print(f"Comparing source tags with seed {seed:#06x}", flush=True)
            cargo(checkout, *binary, "compare", str(snapshot), str(substitutions), tags=tags)


if __name__ == "__main__":
    main()
