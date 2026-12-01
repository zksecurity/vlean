# The CLI checks its environment before expensive work and keeps startup failures distinct

Status: Accepted

## Context

`vlean` commands can run for a long time (Lake builds, planning, proving), and the exit code
contract separates an unusable environment or input (exit 2) from a refusal or a failed check
(exit 1). Several environment problems are only discovered late, or are reported by external tools
in a way that is indistinguishable from a genuine failure.

## Decision

- Before proving, `check_output` probes the output directory by actually creating (and removing)
  a uniquely named file as the effective user. Permission bits are not consulted: only a real
  create shows whether the process can write there under ACLs, read-only mounts, or a different
  effective user. A failure is a startup error (exit 2), raised before any proving time is spent.
- `export_module` checks that the toolchain's bundled `leanexport` exists and is executable before
  running `lake build`. Lake reports a missing bundled tool exactly like a failed export, so
  without this check a broken toolchain would surface as an export failure (exit 1) instead of an
  unusable environment (exit 2).
- When parsing of the `leanexport` stream stops at an invalid row, the parser thread keeps reading
  and discards the rest of stdout. The exporter then finishes normally instead of dying on a broken
  pipe, so its exit status and stderr still describe the export, and the parse error is reported
  as the cause.

## Consequences

Failures caused by the host (unwritable output, missing exporter) are reported early and with
exit 2, which scripts can tell apart from rejections. A parse failure costs the time to drain the
exporter's remaining output.

## Code
- `crates/vlean-cli/src/main.rs` `check_output`
- `crates/vlean-cli/src/lib.rs` `export_module`
