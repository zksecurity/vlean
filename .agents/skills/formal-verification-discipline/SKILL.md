---
name: formal-verification-discipline
description: Rules for formally verifying parts of this codebase in Lean — the trusted/untrusted split, comparator challenges, and the CI links between Lean and the Rust code. Use it whenever you write, review or repair Lean models, specs, theorem statements or proofs about this repository, add or change a comparator challenge, touch anything under `fv/`, or change Rust code, exporters or fixtures that a formalization refers to (including when the formal CI check fails after a code change).
---

# Formal verification discipline

We prove properties of this codebase in Lean. A proof is worth exactly what its statement says, so the work is split into two parts held to opposite standards.

- **Trusted**: everything that determines *what is claimed*. Definitions, models, theorem statements, comparator configurations, and whatever ties them to the real code (exporters, generated files, fixtures, pins, the CI checks). A mistake here makes a green check meaningless, and no tool catches it. Keep it minimal, readable and unambiguous.
- **Untrusted**: proofs and lemmas. The kernel checks them, so nobody has to read them. Any tactic, automation, dependency or style is fine.

A property is **verified** when `lake comparator` accepts the untrusted solution against the trusted challenge. Nothing else counts: `lake build` also passes with a `sorry`, or with a solution that proves a different statement. The comparator is the highest level of assurance and runs locally: at least once before a statement is reported as verified, and whenever the trusted text changes. CI and day-to-day work run the verify script's quick mode, which builds the proofs and checks their axioms but not that they prove the challenge's statements. Report each result with the level it was checked at.

## Layout

```
fv/                               one Lake project; lean-toolchain and lake-manifest.json committed
  Spec/<Property>/*.lean          trusted    definitions and models
  Spec/<Property>/Challenge.lean  trusted    the theorem statements, each closed by `sorry`
  Proof/<Property>/*.lean         untrusted  lemmas and proofs
  Proof/<Property>/Solution.lean  untrusted  the same theorems under the same names, proved
  challenges/<property>.json      trusted    comparator configuration
  verify.py                       trusted    runs every check in this document; CI runs its quick mode
```

`Spec` and `Proof` are separate `lean_lib`s on the toolchain the rest of the repository uses.

- `Spec` never imports `Proof`. The import closure of a challenge is the trusted part, so one such import silently makes proofs trusted.
- `Solution.lean` imports the `Spec` definitions and restates each theorem. It cannot import `Challenge.lean` (the names would clash) and must not copy or redefine a `Spec` definition.
- Trusted code that lives outside `fv/` (a Rust exporter, a test harness) is named in the header of the challenge it serves.

## Challenges

One challenge per property:

```json
{
  "challenge_module": "Spec.<Property>.Challenge",
  "solution_module": "Proof.<Property>.Solution",
  "theorem_names": ["<every theorem in the challenge>"],
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]
}
```

```sh
cd fv && lake comparator --config challenges/<property>.json   # exit 0 = accepted
```

Comparator accepts when every named theorem in the solution has the challenge's statement (with every definition the statement depends on identical in both), uses only permitted axioms, and passes the kernel.

- Start `Challenge.lean` with a comment a reviewer can audit against: the claim in plain language, the code it is about, the kind of link and where it is checked, and the trusted files outside `fv/`.
- `permitted_axioms` is those three and nothing else. This is also what rejects `sorry` and `native_decide`.
- No `definition_names`: a definition hole lets the solver choose what gets proved.
- One kernel is enough. Do not add `--paranoid` or `external_kernels`.
- The sandbox needs `bwrap`. Where it is missing, `--inadvisably-no-sandbox` is fine for iterating locally; it never appears in the verify script or CI.
- This is Lean's `lake comparator`. `vlean comparator` checks vlean claims and is itself code under verification.

## Writing the trusted part

Write it for a reader who will check every line and has no context.

- Definitions and statements only. No lemmas, and no proofs beyond what a definition needs to be accepted (termination, decidability).
- A reader must see the statement the kernel sees: explicit binders and hypotheses on each theorem, `autoImplicit` off, no custom notation, macros or elaborators, no hypotheses carried by `variable`, no surprising coercions or instances.
- No `axiom`, `opaque`, `unsafe`, `partial`, `@[extern]` or `@[implemented_by]`. An assumption about the world is a hypothesis in the theorem statement, where it is visible.
- Every import is trusted too. Keep dependencies few and pinned by the manifest.
- Guard against vacuity. When a statement rests on hypotheses or on a structure with constraints, add a challenge theorem that they are satisfiable; a contradictory hypothesis proves anything.
- Prefer the simplest formulation over the most general or the easiest to prove. Convenient reformulations belong in `Proof`, with an equivalence lemma.

## Linking to the code

A theorem about a Lean object says nothing about the Rust code until something ties the two together. Every such tie is checked by CI on every pull request, with no path filter, so that a change to the code fails CI until the formalization is brought back in line.

| Link | What the statements are about | Trusted | CI check |
|---|---|---|---|
| **Mirror** | A Lean reimplementation of the Rust code | The Lean model and the inspection that it matches | Differential tests run both on the same inputs (edge cases and random ones); a pinned hash of the inspected Rust source |
| **Export** | A data structure exported from the code and referenced in Lean | The exporter and the generated file | Regenerate; fail on any diff with the committed file |
| **Fixture** | A Lean reimplementation that emits the same canonical fixture as the code | The exporters on both sides and the comparison; not the reimplementation's fidelity | Regenerate on both sides; both equal the committed fixture |

- **Mirror**: shape the model like the Rust, cite the Rust path, and keep the mirrored code in small dedicated files so the pin is not noisy. The pin makes any edit force a new inspection instead of slipping past the tests; update it only after redoing the inspection.
- **Export**: the generated file is never edited by hand.
- **Fixture**: the fixture must determine the object completely (a full canonical serialization, not samples); with samples it is a Mirror. A reimplementation that statements mention still sits in the challenge's import closure, as comparator requires, but the fixture replaces the audit of its body. One used only inside proofs needs no link at all.

If the user has not said which link to use, ask.

## When something breaks

A code change that turns the formal check red is the system working. Repair in this order, stopping at the first step that suffices:

1. Fix proofs in `Proof/` only.
2. Regenerate exports and fixtures, when the change to the code is intended.
3. Change `Spec/`, a challenge configuration or the glue. This changes what is claimed.

Never weaken the claim to get to green: adding a hypothesis, narrowing a model, permitting an axiom, dropping a theorem from `theorem_names`, loosening a link check, or refreshing a pin without re-inspecting. If step 3 looks necessary, stop and ask the user first.

Commit trusted and untrusted changes separately, and list every trusted change with its reason in the pull request description. Reviewers read those and skip the proofs.

## The verify script

The single entry point, for CI and for people. One file in one language: a shell script while it only chains commands, a script in another language (here `fv/verify.py`) once it needs real logic. No shell wrapper around an embedded program.

1. Fail if any file under `Spec/` imports a `Proof` module.
2. Run `lake comparator --config` on every file in `challenges/`.
3. Run the link checks, unless the Rust test suite in CI already runs them.

By default the script runs all of this. Its quick mode, for CI and development, replaces step 2 by building `Spec` and `Proof` and checking that every theorem the challenges name has a proof in the solution that depends only on the permitted axioms.

To run the comparator on GitHub's Ubuntu runners, install `bubblewrap`; if `bwrap` cannot create a user namespace, run `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0` first.

## Ask the user

- Which property to state, when more than one faithful formulation exists.
- Which link to use.
- Any axiom beyond the three, any definition hole, any trusted escape hatch.
- Any change that weakens or reshapes an existing claim.
