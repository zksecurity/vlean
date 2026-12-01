---
name: delete-comment
description: Classify every comment in a set of vlean Rust files as Tautology, Stale, Excuse or Decision Record, delete it, file an issue for each excused hack, move each decision into docs/adr/, and lower the comment ratchet. Use when asked to delete, purge or triage comments, or when scripts/check-comments.py reports comments.
---

# Delete comments

Code in `crates/` carries no comments. `scripts/check-comments.py` enforces a per-file ratchet against `scripts/comment-baseline.tsv`: a file may never gain comment lines, and a file that loses some must have its baseline lowered in the same commit.

## Scope

Use the files or crates the caller names. Otherwise use every file listed in `scripts/comment-baseline.tsv`, plus any file the check reports as over its baseline.

`scripts/check-comments.py --list <file>` prints each comment line of a file. A run of consecutive comment lines is one comment.

## Classify

Read enough surrounding code, and the `DESIGN.md` or `docs/rules.md` section a comment cites, to judge it. Then pick exactly one category:

- **Tautology**: repeats what the code, names or types already show.
- **Stale**: refers to code, files, sections, findings or behaviour that no longer exist or no longer match. Check every reference. Change-log narration ("now", "previously", "after the fix") is stale.
- **Excuse**: lets questionable code stay, such as a workaround, magic number, special case, duplicated logic, caller obligation or knowing divergence from the kernel ("for now", "good enough", "intentionally", "the caller must"). Do not take the justification at face value.
- **Decision Record**: an important, non-obvious decision. Examples are a design choice over an alternative, a soundness argument, an invariant other code relies on, or a constraint from Lean, OpenVM, Plonky3 or the OS.

When torn, Stale beats everything, Excuse beats Decision Record, and a Decision Record must be non-obvious and important; otherwise it is a Tautology.

Only these may stay:

- doc comments clap turns into CLI help (`#[derive(Parser|Subcommand|Args)]`)
- `// SAFETY:` on `unsafe` blocks
- `# Safety` sections that clippy requires on public `unsafe fn`
- headers that a generator reproduces

## Act

- **Tautology / Stale**: delete.
- **Excuse**: delete, then file one issue per distinct hack with `gh issue create`. The issue gives the path and symbol (no line numbers), what is wrong and why it matters, the deleted comment quoted verbatim, and a concrete fix. Link each new issue to the thread if a link tool is available.
- **Decision Record**: delete. If `DESIGN.md`, `docs/rules.md` or `docs/hashing.md` already states the decision fully and accurately, nothing else is needed. Otherwise add `docs/adr/NNNN-<slug>.md` with the next free number, using the template in `docs/adr/README.md`, and add it to the index there. Group related comments into one ADR, write prose a reader can follow without the code open, and cite issues by number.

Delete whole lines for full-line comments and only the ` // ...` part of trailing comments. Leave no double blank lines and no blank line after `{` or before `}`. Never touch `//` inside string literals.

## Large scopes

For more than about 400 comment lines, split the files into disjoint slices and give each slice to one subagent. Each subagent:

- edits only its own files
- runs no cargo and no git
- writes its issue and ADR drafts to the scratchpad

Then the coordinator numbers the ADRs, files the issues and commits slice by slice.

## Finish

1. `cargo fmt --all --check` and `cargo clippy --workspace --all-targets --locked -- -D warnings`.
2. `scripts/check-comments.py --update`, then `scripts/check-comments.py`. The update refuses to raise any file's baseline.
3. Commit the deletions, the ADRs and the lowered baseline together.
4. Report the counts per category, the lines deleted, the comments kept and why, and the ADRs and issues created.
