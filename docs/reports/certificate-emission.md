# A2 certificate emission, 2026-11-17

## Historical v1 completed Init result

All four partitions completed and cover indices 0 through 59,978 exactly once. The combined
manifest is `target/init-certificates-v1/manifest.json`, SHA-256
`5de2556762352f3668cbadcd43ef84a1ff936c0e2b62a91702904fd116b39d0e`.
The reproducible transport/schema inspection summary is checked in as
[init-certificate-scan.json](init-certificate-scan.json). Every emitted file was read back and
its rule/import field shapes checked. Results:

- 16,866 independent conditional certificates, 6,188,206,117 encoded bytes.
- 10,870,371 expression rows, 29,351,348 rule rows, 207,915 import openings across those files.
- 1,298 attempts hit the 10,000-recorded-row cap; these are resource-limited, not declared invalid.
- 2,037 block members have no base-calculus admission; 4 quotient declarations are also excluded.
- Other excluded paths include projection/literal typing (21,722), iota/quotient reduction (1,194),
  excluded local literal/projection nodes (215), quotient import interfaces (8), and LInst outside
  the base calculus (1).
- Other failures included level reconstruction, mismatched inferred types and structural instantiation.

## Match-helper closure proofs, Lean 4.36.0

| Requested theorem | First failing dependency | Accepted Lean step | Recorded derivation |
|---|---|---|---|
| `Nat.add_comm` | `_private.Init.Data.Nat.Basic.0.Nat.add_comm.match_1_1` | `is_def_eq_offset` accepts the natural literal zero and `Nat.zero`. | `red-nat-zero` followed by `defeq-red`. |
| `Array.extract_append` | `Nat.mul.match_1` | The same comparison of literal zero with `Nat.zero`. | The same two rules. |
| `Sum.getLeft_inl` | `Sum.getLeft.match_1` | In the impossible right branch, the majors of `Nat.rec` are `Bool.ctorIdx Bool.true` and `Bool.ctorIdx Bool.false`. They reduce to literals 1 and 0. Lean exposes these as `Nat.succ` of literal 0 and `Nat.zero` to select the recursor equations. | `red-nat-succ` and `red-nat-zero` supply the major-premise reductions to `red-iota`. |

Both Nat helpers apply `Nat.casesOn x_1` to the base case `h_1 x`, whose type is `motive x 0`. The recursor expects `motive x Nat.zero`.

The original catalogue had no literal-to-constructor rule. Both new rules pin the constructor's
address. The successor witness uses the existing digit-addition relation to check the predecessor.
The Array closure also uses `Nat.ble` in `isValidChar_UInt32` to compare character bounds with
2³². Its certificate checks the ordered difference using the same relation. Reusing addend
reduction ranks lets the recorder derive the value of `Nat.pow 2 32` by unfolding and addition.

`Nat.add_comm`, `Sum.getLeft_inl`, and the intermediate `Nat.mul.match_1` verified with zero
imports from exports containing 52, 54, and 11 declarations respectively. The 1,834-declaration
`Array.extract_append` export next reached `Quot` and failed quotient admission.
One dependency path is `Array.extract_append → Classical.byContradiction →
Classical.propDecidable → Classical.propDecidable._proof_1 → Classical.em → funext → Quot`.
