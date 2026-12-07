# Positivity fuel depends on the public constructor syntax

Pinned con-leche accepts the prefixes of all three exports in this
experiment. With the same already installed container family and the
same three declaration names, its verified-mode checker rejects the
deep nested declaration but accepts the padded one.

| Constructor's function field in `C` | Field of `T.mk` | Result at `T` |
|---|---|---|
| 32 arrows | `C T` | accepted |
| 1,026 arrows | `C T` | `notImplemented "nested positivity: fuel"` |
| 1,026 arrows | sixteen inert `let` binders around `C T` | accepted |

Lean 4.36.0 elaborates and exports all three. The padding increases the
depth of the source constructor without changing the type of its field
up to zeta reduction. It is important to regenerate the recursors from
the padded source. Changing just the constructor record and leaving
the unpadded recursors in place fails the later minor-premise check.

`nestRoot` in con-leche's `Kernel/Inductives/Positivity.lean` supplies
`whnfWalkFuel crest`, the constructor expression's depth plus 1,024.
`nestPos` decrements this fuel through Pi binders and into external
container frames instead of giving each copied constructor its own
budget. `T.mk` has a short type, even though its inherited visit to
`C.mk` peels a long function telescope. The error happens before the
K.53′ class agreement stage. That hypothesis is conditional on a
successful pass, so it cannot make such a pass succeed.

This is executable evidence about exact public records, not a proof
that these declarations lack a model. It does not show that padding
preserves the history invariant for arbitrary blocks. A capped run of
the Rust `prove_closure` example for the 1,026-arrow case reached the
14-minute limit without reporting acceptance or rejection. The raw
compiler reading predicts one auxiliary and a reflexive function
field in the private copy, but this experiment does not claim
completed Rust verification or a Lean `Admits` witness for the case.

## Reproduce locally

Use the Lean 4.36.0 toolchain and a lean4export executable built with
that toolchain. Starting from `fv/`, set `exporter` to that executable.

```sh
out=.lake/nested-positivity-fuel
mkdir -p "$out"
python3 experiments/nested-positivity-fuel/Generate.py 32 > "$out/Control.lean"
python3 experiments/nested-positivity-fuel/Generate.py 1026 > "$out/Deep.lean"
python3 experiments/nested-positivity-fuel/Generate.py 1026 --pad 16 > "$out/Padded.lean"
for module in Control Deep Padded; do
  lean -o "$out/$module.olean" "$out/$module.lean"
  LEAN_PATH="$PWD/$out" "$exporter" "$module" -- T > "$out/$module.ndjson"
done
native=$(lake query con-leche/ConLecheNative:shared)
lake env lean --load-dynlib="$native" --run experiments/nested-positivity-fuel/Check.lean \
  "$out/Control.ndjson" "$out/Deep.ndjson" "$out/Padded.ndjson"
```

The checker script is outside both libraries and does not add a premise,
axiom, or comparator claim.
