# Staged piece pruning keeps the original base, and judgment entries are transient

Status: Accepted

## Context

A cut declaration is published as a sequence of piece links followed by a Rearrange that removes
the temporary judgment entries (DESIGN.md §7.8, §10.18). When the Rearrange's item or path tables
exceed their budget, the logical append is rebuilt in several stages. Each stage must still be able
to authenticate the remaining left siblings against the original base. Separately, the transient
tree builder needs an `Entry` for every leaf, including judgment occurrences that have no
declaration name or axiom set.

## Decision

- Pruning extracts the declaration and rebuilds the logical append bottom-up. In a staged job the
  left child keeps the original base, so a later stage can still authenticate every remaining left
  sibling; only the final stage drops that extra copy.
- Judgment occurrences get a placeholder `Entry` (empty name, empty axiom list) used only by the
  transient tree builder. The durable representation of judgment occurrences is the typed checked
  opening records and their certified preimages, never these placeholder entries.

## Consequences

Staged pruning proves a few more path rows than a single-stage prune. Code must not read names or
axiom sets from judgment entries in the manifest batches.

## Code
- `crates/vlean-plan/src/pieces.rs` `pruning_jobs`
- `crates/vlean-plan/src/pieces.rs` refinement of `CheckedOpening::Judgment` into `Entry`
