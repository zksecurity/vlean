# Counting an admission keeps the search but discards row bodies

Status: Accepted

## Context
The planner needs to know how many witness rows a simple admission produces (`certificate::count_simple`), without paying for full certificate materialization.

## Decision
Counting runs the ordinary recorder search with its usual fact, rank and judgment indexes, so the derivation it counts is the one an emission would produce. After a row is inserted successfully, only the field references needed for scope checks and materialization openings are kept (scopes, field ids, slots, unfolded constants, rule right-hand sides, constructor parents). Each row's rule kind is stored as a `u16`: the catalogue has fewer than 65,536 rules, so two bytes per row are enough to undo the per-kind totals at any enclosing checkpoint. The count also tracks the peak number of live rows, speculative ones included.

## Consequences
Counts match emission as long as both modes share the search. If the catalogue ever grows past `u16::MAX` rules, `Counts::kinds` must be widened.

## Code
- `crates/vlean-trace/src/emission/count.rs` module, `Counts`
- `crates/vlean-trace/src/certificate.rs` `count_simple`, `CountedAdmission`
