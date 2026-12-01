# Wire inputs are checked as regular files and proof lines are streamed

Status: Accepted

## Context

Publications can carry very large base64 proofs and paths given on the command line may name FIFOs
or devices.

## Decision

- `open_input` checks that a path is a regular file using its metadata before opening it, so the
  reader never blocks opening a pipe.
- The writer places the base64 `data` field last on the proof line. When reading an initial
  publication the reader recognizes that exact prefix and streams the base64 with bounded memory,
  validating it without materializing proof bytes. If the line does not end exactly as written
  (reordered fields, escapes, whitespace), the reader seeks back and parses it with the ordinary wire
  grammar, so the fast path never changes which files are accepted.

## Consequences

Large initial publications can be inspected cheaply; the fast path is an optimization only.

## Code
- `crates/vlean-verify/src/wire/mod.rs` `open_input`, `Document::read_initial`
