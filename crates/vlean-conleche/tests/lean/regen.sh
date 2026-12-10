#!/usr/bin/env bash
# Regenerates the differential corpus from the real con-leche and fails if it differs from the
# committed fixture. With --write, replaces the fixture instead.
#
# Needs con-leche's modules built in fv/.lake (any `lake build` in fv/ builds them).
set -euo pipefail
root="$(cd "$(dirname "$0")/../../../.." && pwd)"
fixture="$root/crates/vlean-conleche/tests/fixtures/corpus.sexp"
out="$(mktemp)"
trap 'rm -f "$out"' EXIT
(cd "$root/fv" && lake env lean --run ../crates/vlean-conleche/tests/lean/Corpus.lean) > "$out"
if [ "${1:-}" = "--write" ]; then
  cp "$out" "$fixture"
elif ! cmp -s "$out" "$fixture"; then
  echo "corpus.sexp is stale: run crates/vlean-conleche/tests/lean/regen.sh --write" >&2
  diff <(head -c 100000 "$fixture") <(head -c 100000 "$out") | head -20 >&2 || true
  exit 1
fi
