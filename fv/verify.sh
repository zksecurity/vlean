#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shopt -s globstar nullglob dotglob

for file in Spec/**/*.lean; do
  imports=$(LEAN_SRC_PATH=. lean --src-deps "$file")
  if grep -Eq '^\./Proof(/|\.lean$)' <<< "$imports"; then
    echo "$file imports Proof" >&2
    exit 1
  fi
done

configs=(challenges/*)
if (( ${#configs[@]} == 0 )); then
  echo "No comparator challenges found" >&2
  exit 1
fi
for config in "${configs[@]}"; do
  lake comparator --config "$config"
done
