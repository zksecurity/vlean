# Review: committed G1 native code f139d6a..0390ac4

**Verdict: I found no soundness bug in the native code.** Every trusted boundary check I inspected matches DESIGN 8.14 and rules.md 4.1. Two prior findings are now closed in code: the typed openings (84f0793) and the data-based block exclusion (84f0793). Several negative fixtures that 8.14 requires are still missing, chiefly the admitted-slot rank checks.

On the separate paper finding: under the numeric reading, the PUnit fact is a false instance of directed reachability at u = 0. It is not a false instance of the typed claim that DESIGN 5.1 makes for `Red`.

This was a read-only review. I did not build, run, edit or commit anything, so all test results below are by inspection only. Commit c7c4ab5 only archives a report, and I read it only for cross-reference.

## Trusted boundary checks

| Check | Where | Meets 8.14? |
|---|---|---|
| Hash encodings: tag 27 is `hash(H(27,d); open(A))`, tag 90 is `hash(H(90,k,kl,kr); L,R)`, tag 57 is `hash(H(57); F)`, tag 73 is `hash(H(73); empty)`, axiom field is the empty AXSET | `vlean-hash/src/lib.rs` `expr_fvar`, `judgment` | Yes. The header guard accepts only kinds 1–4 with zero offsets, or kind 5. |
| Free variables only in judgment mode; `Member` refused in judgment mode | `term.rs` `digest_in` | Yes. `check.py` matches the Rust. This helper is not trusted for operand scope (see nit 5 below). |
| Carried type must be closed (`lbr(A) = 0`) and in scope (`fvb(A) ≤ d`) | `stores.rs:303-310` | Yes. |
| Open and closed digests kept apart | `digest.rs`: `OpenExpr` is a separate cache key; closed `Expr` still rejects `Fvar`; nothing writes an open digest back to the closed domain | Yes. Import type and value binding, export binding and block hashing all use the closed path, so they refuse open terms. |
| Top-level operand has no loose bound variables | `judgment_operand` requires `lbr == 0` | Yes. |
| Slot availability for every reached constant, projection owner and carried type, on every occurrence | `judgment_operand` (fresh walk, stops at `Address`) | Yes. At rank 0, only an imported slot qualifies, because `q < 0` is impossible for an admitted slot. On export, an admitted slot needs a completed admission at some `q < provider_rank`. Every imported slot must have an opening (`Boundary::new`), so an unauthenticated slot cannot reach this walk. |
| Exact ranked provider for an export | `ranked.rs` `derived_judgment` | Yes. It needs `rank > 0` and the exact tuple, keyed by `(l, kl, r, kr)` for LvlLeq. Rank-0 facts come only from `import_judgment`, so a rank-0 provider cannot be re-exported. |
| Import core is recomputed, compared and folded | `bind_imports`, `finish` | Yes. The canonical transported core is compared with the computed one, and the computed triple is folded. |
| Mixed order and multiplicity | `finish` | Yes. The original occurrence sequences are iterated, and repeated judgments occupy distinct positions. `import_openings` and `export_openings` are index-aligned with the cores. |
| Typed occurrences kept in `CheckedBatch` | `CheckedOpening` (84f0793) | Yes for the native side. Each judgment carries its opening, both operand digests, and its index in the import or export sequence. The certificate reference is left to the caller. Publication (7.8) still has to consume this; that is G2/G3 work. |
| No judgment boundary in a batch that admits an inductive block | `boundary.rs:20-46` | Yes, and hardened. Any `Admitted` slot of kind Inductive, Constructor or Recursor triggers the refusal, as do the `adm-family-block` and `adm-nested-block` rows. The check does not depend on planner flags. Quotient kinds are separate slot kinds, so 9.4 point admissions stay eligible, as do imported members. |
| Certificate transport | `vlean-cert` | Yes. The binary extended format has a magic prefix, and legacy decoding uses the 5-tuple. `deny_unknown_fields` is set on the J records. A boundary alongside non-empty legacy lists is refused on read, on write and in `validate_widths`. Provider rank and offsets are range-checked. |
| K intake guard | `vlean-circuit/src/lib.rs:176` | Yes. `traces` refuses every `boundary: Some`, including declaration-only extended spellings, and does so before `validate_widths`. `witness::build` is `pub(crate)`, so only crate tests reach it directly. `vlean-trace` always emits `boundary: None`. The non-test refcheck consumers (plan, coverage, examples) feed certificates to K or come from the tracer. |

## Coverage

### Covered by the new fixtures in `tests/replay/judgment_boundary.rs`

- **Round trips:** each of the five kinds across a split. The test checks the import and export cores and openings, and the unchanged declaration export root.
- **Legacy vs extended spelling:** a declaration-only certificate gives the same `CheckedBatch` in both spellings, in both formats.
- **Export provider:** rank 0, rank + 1, swapped kind, swapped operands.
- **Import:** swapped kind, swapped operands, a non-zero offset on an expression fact, a flipped core limb, a non-canonical limb.
- **Order and repetition:** mixed order, a repeated import, an export tree that puts judgments on both sides of a declaration.
- **Local identity:**
  - duplicate type rows and fresh local ids on the consuming side pass;
  - one variable used twice passes;
  - distinct same-level locals with different types pass;
  - a mutated carried type reached through another local is rejected;
  - a different level for one variable is rejected.
- **Malformed operands:** a loose `bvar` on an import, and LvlLeq `kl`/`kr` mutations.
- **Domain separation:** a declaration core substituted for a judgment import, and a judgment info substituted into a declaration import.
- **Block exclusion:** one direct block (`NatBox`), with the judgment on the import side and on the export side.

### Still outstanding, natively

1. **Admitted-slot rank checks (high).** The fixtures say they "never refer to the admitted slot", and `split` drops every admitted slot. So the `Admitted` branch of `judgment_operand` is untested. Three cases are missing:
   - an import whose operand names an admitted slot (must fail);
   - an export whose operand names an admitted slot at `q ≥ N` (must fail);
   - the same at `q < N` (must pass).
2. **Open term at each closed-digest use (medium).** None of the five required sites has a refcheck fixture: declaration import type and value binding, export binding, BlockHash, a REC_RULE right-hand side, and nested recipe hashes (abstracted, matched and TemplateAbsent). Only the hash-level mode test exists.
3. **Block exclusion breadth (medium).** Only a direct block is tested. Still missing:
   - constructor-free, family, nested and private-shadow cases;
   - a block admission importing a judgment about its own type;
   - the positive cases: imported inductive members and a quotient point admission alongside a judgment;
   - a test that tells the slot-data check apart from the rule-name check.
4. **Axioms with a judgment import (medium).** No fixture checks that a judgment import cannot stand in for a missing proof value, and none checks a false empty axiom bound on a theorem whose proof mentions an axiom while part of it is discharged by a judgment import.
5. **Re-exporting an import (low).** No fixture re-exports a rank-0 import under a positive provider rank with no local provider. Variant 1 of the provider test only bumps the rank of a local provider.
6. **Loose index on exports (low).** The loose-index refusal is tested on an import only.
7. **Not native, deferred:**
   - G2 (AIR): an EXPR_FVAR header or payload that disagrees with its store row, which native replay cannot express; and the range and multiplicity checks.
   - Link and publication: mutual assumption from E, a removed occurrence or before-root path, opening against the after root, leftover or relabeled judgments in the layout, an assumed judgment in a recomputed base.
   - Gates: the corpus comparison, the release workspace regression, the mutation gate and the key pins.

### Nits carried over

- The reference term hasher still does not check the carried type's `lbr` and `fvb` or the top-level `lbr` (prior nit 5). That is acceptable because Stores and `judgment_operand` are the trusted checks.
- Open hashing re-walks closed subtrees. This costs time only.

## Paper finding: PUnit.rec at u = 0

The term is `e = PUnit.rec.{2,u} (motive := fun _ => Type) Nat x`, with `x : PUnit.{u}`. At symbolic u the catalog derives `Red(e, Nat)` locally, with no import and no boundary:

- `infer-const` gives `Infer(PUnit.{u}, Sort u)`;
- `zero(u) = 0`, so `eta-data` gives `EtaData`;
- `eta-major` gives `EtaMajor(x, PUnit.unit)` (zero fields);
- `red-iota-eta` applies the rule for `PUnit.unit`.

This is the step the C++ kernel itself takes when it checks a declaration at symbolic u, because `to_cnstr_when_structure` sees `Sort u ≠ Prop`.

**Directed reachability: yes, it is a false instance at u = 0** if rules.md section 4's "reached by head steps" is read per numeric assignment as kernel head reduction of the instantiated term. At u = 0:

- PUnit.rec has no K bit. The flag is fixed at declaration, and the result level `u` is not zero, so no `RecK` fact exists.
- `to_cnstr_when_structure` declines, because the major's type now has sort Prop, which is what `EtaData` is meant to exclude.
- `x` is not a constructor application, so whnf is stuck and `Nat` is not reached.

Kernel whnf is not stable under universe instantiation. So reachability holds only for the symbolic derivation and should not be part of the per-assignment opening.

**Typed definitional equality: no, it is not a false instance.** 5.1's `Red` clause asserts only `Γ ⊢ t : A` and `Γ ⊢ e ≡ t : A`. Both hold at u = 0:

- `PUnit.{0}` is a proposition, so proof irrelevance gives `x ≡ PUnit.unit : PUnit.{0}`.
- Congruence and the iota equation then give `e ≡ Nat`.
- The types match: `e : (fun _ => Type) x ≡ Type`, and `Nat : Type`.

The same equality also follows by instantiating the parametric (u-variable) equality at u = 0. Typed defeq is stable under level instantiation; reachability is not. At u ≥ 1, structure eta and iota give the equality, as the kernel computes. The C++ kernel's algorithmic `is_def_eq(e, Nat)` would fail at u = 0, but that is incompleteness, not falsity.

So this example does not break 5.1. The reduct has no projections, so nothing ill-typed appears at the Prop assignment.

### Related variant with fields

A variant with fields does break 5.1's typed `Red` clause. Take a Prop structure with a data field, imported with the 8.14.1 `Infer(F(u), Sort u)`. For example, the family is `Nonempty.{1} (Sort u)`. At u = 0 the eta target contains a data projection of a proof, so `Γ ⊢ t : A` fails.

This needs the conditional import, not a local derivation. It was already recorded in `docs/reports/reviews/g0-independent-verification.md` section X.2 and is covered by 8.14.1's closing sentence.

### Recommendations

- Reword rules.md section 4's `Red` reading so that "reached by head steps" describes the catalog derivation over symbolic parameters rather than a per-assignment claim.
- Clarify 5.1's "the catalog reduction yields" the same way.
- Record that no consumer may use `Red` as evidence of per-assignment kernel reachability or of a stuck or normal form. Section 11 already restricts uses to positive shapes, and section 7's soundness argument relies only on typing and defeq.
