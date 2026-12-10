#!/usr/bin/env bash
# Regenerates the differential corpora from the real con-leche and the nested rule's Lean
# definitions, and fails if one differs from its committed fixture. With --write, replaces the
# fixtures instead.
#
# Needs con-leche's modules and the nested examples built in fv/.lake (`lake build` in fv/).
set -euo pipefail
root="$(cd "$(dirname "$0")/../../../.." && pwd)"
out="$(mktemp)"
trap 'rm -f "$out"' EXIT
status=0
for pair in Corpus:corpus Nested:nested; do
  src="${pair%%:*}"
  fixture="$root/crates/vlean-conleche/tests/fixtures/${pair##*:}.sexp"
  (cd "$root/fv" && lake env lean --run "../crates/vlean-conleche/tests/lean/$src.lean") > "$out"
  if [ "${1:-}" = "--write" ]; then
    cp "$out" "$fixture"
  elif ! cmp -s "$out" "$fixture"; then
    echo "${pair##*:}.sexp is stale: run crates/vlean-conleche/tests/lean/regen.sh --write" >&2
    diff <(head -c 100000 "$fixture") <(head -c 100000 "$out") | head -20 >&2 || true
    status=1
  fi
done
exit "$status"
