The commit holds up. I found no soundness, constraint or indexing defects. There are two small non-blocking issues and a few notes. I read the code only: nothing was built, tested or proved, and no files were edited.

# Review: Step 2 change 2 (a2bcb3e), compared with 6a7f043 and spec 9f9a3a9

## Verdict
**Approve.** Range12 matches the §11.10 two-lookup specification constraint by constraint. Both range AIRs are required at indices 0 and 1, Poseidon2 is registered last, and the public-value AIR indices 2 and 3 are unchanged. Every 28-bit consumer moved over, and every Range16 use the spec meant to keep still uses Range16.

## Range12 provider (`vlean-spike/src/kernel/airs.rs`, `vlean-circuit/src/lib.rs`)
- `RangeAir` now takes its bus as a field and its constraints are unchanged:
  - the first value is 0;
  - each transition adds 1;
  - the last value is `2^bits − 1`;
  - it provides `[value]` with count `mult`.
- With `bits: 12` this is the provider the spec asks for: the count for value `i` sits in row `i`, and the table holds 0 through 4095.
- Trace heights are powers of two well below p, so `n − 1 ≡ 4095` forces the height to be exactly 4096, as the spec argues.
- `Bus::Range12` is a new final variant of `Bus`, so its index is implicit and unique. It does not collide with spike bus 1 or with Compress (2). `Bus::Range` is still index 0, matching `vlean_spike::kernel::bus::RANGE`, which the vlean-join pin test relies on.
- The spike's own `KernelCircuit` (10-bit table, bus `RANGE`) behaves as before.

## Consumer (`air.rs`, `Spec::range`)
- The `split` witness and equation are unchanged: gate·(value − lo − 65536·hi) = 0, with `Low = v & 0xffff` and `High = v >> 16`.
- `lo` goes to Range16 and `hi` to Range12, both under the same gate. `Spec::lookup` adds `boolean(count)` for each lookup, so the gate's booleanity is still checked.
- Soundness: lo < 2^16 and hi < 2^12 give value ≤ 2^28 − 1 < p. There is no wraparound, and every integer below 2^28 has a split.
- Uses that correctly stay on Range16, as the spec requires:
  - `canonical_split`, which keeps `hi` and `max_hi − hi` on Range16;
  - the `digest_lt` differences;
  - the digit lookups in `rule/nested/publish.rs`.
- No hand-rolled `lo, hi, 16·hi` split remains outside the test mirror, which was updated (checked with grep).

## AIR order, required flags and public-value indices
- `airs()` order is range16 (0), range12 (1), then the tables from index 2, so imports stay at 2 and exports at 3, then poseidon2 (`tables.len() + 2`).
- `keygen` requires AIRs 0, 1, 2 and 3. The vlean-join pin test uses the same set and still swaps only AIR 0 to a 17-bit table, so its "frame preserved" premise still holds.
- `Witness::collect` adds a trailing `None` slot. `build_with_owned` fills `RANGE16_AIR`, `RANGE12_AIR`, and Poseidon via `last_mut()`.
- `assign_multiplicities`: for both range AIRs and for Poseidon, `checked_sub(2).and_then(tables.get)` returns `None`, so they count as always enabled, exactly as before.
- `air_name` handles 0 and 1 before reaching `index − 2`, so it cannot underflow. `locate` and `group_members` keep their `+2`/`−2` offsets, which is still correct because the tables still start at 2.
- No other `KernelCircuit` keygen path exists. All `add_required_air` call sites were checked.
- `floor.rs` now counts both range tables. The figures in DESIGN.md agree:
  - columns rise from 27,559 to 27,561 (+2, one range12 AIR of width 2);
  - constraints rise from 10,309 to 10,312 (+3, the first, transition and last constraints);
  - the AIR count rises from 224 to 225.

## Group oracle and inventories
- `tests/groups/quotient_string.rs` mirrors the new encoding as `lo` on Range and `hi` on Range12.
- The member inventories each fall by k in both constraints and interactions, one boolean-count constraint per removed lookup. That fits k range calls per member.
- At the group level, constraints are unchanged (556 and 139) because keygen deduplicates them, and interactions fall from 317 to 285 and from 280 to 237.
- The `quotient.rs` label indices move from 48/36 to 45/34. That fits three and two fewer boolean constraints ahead of the `slot.kind` equations.

## Raw pins (`judgment-field-probes.txt`)
- Across all 27 lines, column 1 (equations) and column 3 (residual) are identical. Only the message counts and sums change.
- Each message count falls by exactly the number of range calls, for example slot-store by 10 and group-nested-seal by 50. This matches the DESIGN.md claim.

## Negative tests
- `range_limbs_reject_out_of_table_values_even_with_a_consistent_split` covers lo = 65536, hi = 4096, and hi = 65535 (a value the old table accepted alone, before the 16·hi lookup). Each time `x` is rebuilt so every polynomial constraint is satisfied and only the lookups reject. The column layout it assumes, [valid, x, lo, hi], matches `Spec`.
- `range12_provider_rejects_changed_values_and_multiplicity`:
  - asserts the trace shape (2 × 4096);
  - mutates the first value, the second value and the last value, each expected to fail the range12 AIR;
  - mutates a multiplicity, expected to unbalance the Range12 bus.
- The direct judgment-boundary probes now find the port on Range12 with message 3 for `3<<16`, and reject `1<<28` there.
- All expected-bus reclassifications from Range to Range12 are correct. With the canonical split, an over-range or wrapped value has lo < 2^16 and fails only on hi, which the old encoding caught on the 16·hi lookup. Checked in `judgment_boundary.rs`, `negative_nat_certificates.rs`, `nested.rs` and `tests.rs:824`.
- In `string.rs`, the range12 check gets the alternative-witness argument, and every Range16 message is asserted below 2^16. The variable `lows` also picks up any `canonical_split` and `digest_lt` messages, but the assertion is still valid.

## Findings
1. **Nit: cost metric drift in `crates/vlean-plan/src/cut.rs:70`.** The `i >= 2` guard was meant to restrict small-table padding to Spec tables. Poseidon2 now sits at index `tables.len() + 2`, so when its trace has 16 rows or fewer it is counted under `small_padding_cells`. Its rows are judged by "column 0 is zero", which assumes a Spec `valid` column that Poseidon does not have. This affects planning statistics only, not soundness. A fix is `(2..2 + tables.len()).contains(&i)` or a check on `air_name`.
2. **Nit: DESIGN.md wording.** "Originally a single 16-bit table checked…" (around line 8250) and "since Phase D" (around line 9467) are history narration, and DESIGN.md is meant to describe only the current design. Suggested wording: "A 16-bit table checks the low limb and a 12-bit table checks the high limb."

## Notes (not defects in this commit)
- **Key pins were already stale before this commit.** `docs/reports/g3-keys.json` and the K/L table at DESIGN.md line 6583 were last regenerated at ece0041, and K already changed at 3a52dd9. This commit also changes the AIR count, so the L pre-hash will probably move as well. `judgment_boundary_production_key_pins` will fail until the pins are regenerated in a later step.
- **No test drops the range12 trace** to show the required-AIR rejection. Keygen enforces it, so this is optional coverage.
- **`Expect::Air`/`Expect::Bus` only check membership**, not exclusivity. This is how the harness already worked.
