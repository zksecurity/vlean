/-
Everything the circuit's term rules admit has a model in set theory.

`Admitted Γ` (Spec/TermAdmission/Admitted.lean) is a history of declarations
that the term-level rules of the proof-checking circuit (crates/vlean-circuit)
accept one after another, from the empty context to Γ: axioms, definitions,
theorems and opaque declarations, the four quotient entries, inductive families
and nested inductive blocks. `soundness` says that the history, translated to
con-leche declarations, has a model in every `V` satisfying con-leche's
`SetTheory` interface (ZF⁻ with an ω-chain of Grothendieck universes; neither
con-leche nor this project constructs an instance). The model
(`ConLeche.IsModel`, the form of con-leche's own main theorem) gives one set per
constant and universe instance such that every declared constant, in
particular every admitted theorem, is an element of what its type denotes and
every definition equals what its value denotes. A recursor rule holds where
con-leche's reader produces its equation (`ConLeche.iotaEqOf`; `RuleHolds` is
vacuous otherwise), and the equation is read through Eq, so the recursor
computes when the history declares the prelude's Eq (ConLeche.DeclaresEq).
The proof reads each stored rule's parts for every admitted family and nested
block (`FamilyIotaReads` in Proof/TermAdmission/PublicFamilyModel.lean,
`NestedIotaReads` in PublicNestedModel.lean), but this theorem does not itself
state that every rule is readable; `recursorWitness` below exhibits rules that
are read and compute.

The theorem has two hypotheses. `ax` asks nothing when the only axioms are the
three standard ones (propext, Classical.choice and Quot.sound at their exact
types, with their canonical prerequisites). For every other axiom it asks for a
value of the axiom's type in every model of the earlier declarations that
agrees with the values chosen for earlier axioms, and the choice must allow the
later choices (Spec/TermAdmission/PublicAxioms.lean). This is stronger than
consistency: after an opaque `o : Bool`, an axiom `o = true` is consistent but
has no value in the models where `o` denotes false. `accepted` is a closed
computation: con-leche's checker accepts the generated Lean v4.36 prelude of
Nat, Char and String declarations (Spec/StringCertificate/Accepted.lean).
fv/verify.py establishes it by compiled evaluation, not by the kernel, so it
also trusts the Lean compiler and runtime and con-leche's runtime escapes (its
tests/trust-surface.sh and native/nat_hash.c). If `accepted` were false, the
three theorems below would say nothing. The gaps to the circuit as it stands:

* The nested arm of `Admits` is a public certificate
  (Spec/Rules/Families/NestedPublicRelaxedCertificate.lean). The circuit
  implements it as a port that follows the rule case by case, one circuit rule
  per Lean derivation rule and per case of each con-leche function the
  premises use, except for the departures listed in docs/rules.md section
  9.5: 865 rules in 18 families in crates/vlean-circuit/src/rule/nested_public/,
  each naming in a comment the declaration and case it implements. The private
  compile/check/restore pipeline is removed, so the circuit admits a nested
  block only through these rules, and the theorem covers such a block to the
  extent that they mirror the Lean rule (last item). The port is stricter than
  the rule, which costs completeness, not soundness: at most 99 auxiliary
  recursors per block (`auxNames` has no bound), every natural number in the
  certificate's facts and every packed code below 2^28, level-comparison
  offsets below 2^20, positive equality read as equality of store ids, so
  the recorder must intern terms, and every recursor type and rule right-hand
  side inside the block's axiom set. The wrapper comparison can read a
  monomorphic type alias with a rigid body, as in OptRose in
  tests/lean/NestedProducerShapes.lean. The six shift shortcuts use store
  bounds to apply the identities in Proof/Families/NestedShiftBounds.lean.
  Proof/Families/NestedOccurrenceBounds.lean justifies the occurrence shortcuts
  on encoded expressions. Proof/Families/NestedTelescopeRules.lean and
  NestedTelescope.lean derive range abstraction, telescope closing, pending
  substitutions and lambda-chain inference from the original judgments.
  The correspondence of the circuit to these lemmas, including its use of
  store bounds, is checked by inspection and tests.
  A block that Lean's kernel treats as
  nested, such as one with a field `Ignores (VecLike E 0)` where
  `def Ignores (_ : Type) := Nat`, can still be admitted as an ordinary family,
  with a family recursor, through the erased-field case that the family rules
  also have (RecursiveFields.erased in Spec/Rules/Families/Recursive.lean).
* `Admitted` starts from the empty context and has no import step. The
  circuit installs an imported declaration at rank 0 without re-running any
  admission premise (crates/vlean-circuit/src/boundary.rs: import_opening
  provides its type, value, address and inductive, constructor and recursor
  data; recursor_chain provides its recursor rules). In judgment mode it also
  provides imported Check, Infer, Red, DefEq and Leq facts at rank 0 with no
  derivation (judgment.rs, judgment-import-*), and point and quotient
  admission can read them; an imported Leq fact may carry nonzero offsets
  (judgment-import-5, judgment.rs:82–95), which no local level rule concludes
  (LevelOrder.lean). Family admission, nested admission and admitted
  inductive, constructor and recursor slots require the other mode
  (rule.rs:44–46, rule/nested_public/seal.rs:797, store.rs:547–551); imported
  ones are allowed in judgment mode. `Admitted` also requires every new name
  to differ from every earlier one in the whole history (NewNames), while the
  circuit checks name freshness only within one proof (public-slot-names,
  store.rs:559–571, over the proof's admitted and imported public slots): two
  proofs that do not import each other can admit the same unreserved name.
  So the theorem covers one proof's admissions. It covers a history built
  from several proofs only when every imported declaration and judgment (and
  every imported Leq fact, with zero offsets) was itself derived by these
  rules in an earlier proof, the proofs are matched by vlean-link and combined
  by vlean-join, and the combined history has globally fresh names. That
  composition is neither stated nor proved here.
* The Lean rules mirror the Rust by inspection. Nothing mechanically links
  the Lean rule text to the circuit rows (see the end of this header).

The nested arm's premises are in part equations on pure functions of con-leche:
its class reader, recursor type and rule generators, large-elimination and K
checks, recursor firing data and positivity-walk helpers. For those steps the
rule is what con-leche computes, so the trusted meaning of the nested rule
includes those con-leche functions. The circuit computes them by the ported
cases. Only crates/vlean-conleche, a Rust mirror of them and an executable
checker of the certificate, is compared with the real con-leche and with the
Lean definitions of the nested rule (its tests/lean/Corpus.lean and
Nested.lean, whose fixtures tests/lean/regen.sh regenerates locally; CI replays
the committed fixtures). Twelve of the eighteen family test suites
(crates/vlean-circuit/tests/kernel/tests/nested_public/np_*.rs: shift, apps,
occur, tele, level, header, walk, classes, generator, recursor, iota, tables)
compare the circuit rules with that Rust mirror; the other six (view, infer,
compare, select, apart, seal) have hand-built accepted and rejected rows, and
those families meet the mirror's checker only through the blocks the recorder
emits. The circuit rules are not themselves compared with Lean. All 48
nested blocks of the eight test inputs, including OptRose, are recorded,
replay in the reference checker with nothing assumed and pass the constraint
debugger. Lean.Syntax is recorded and passes too. Production kernel tests
prove and verify ApLevels, OptRose and Lean.Syntax.
Outside the test suite, the 46 distinct
safe nested blocks of Lean 4.36.0's Init, Std and Lean and of Mathlib v4.36.0
are all certified by the rule's checker and accepted by con-leche. All 46
record, replay with nothing assumed and pass the constraint debugger,
including Lean.Meta.Grind.Arith.Cutsat.EqCnstr.
The ignored test tests::nested::export_nested_blocks_full_path reproduces the
runs. See fv/README.md for the constraint debugger coverage and proving limits.

`soundnessStandard` is the same conclusion for a history whose only axioms are
standard. `noFalseType` is consistency in con-leche's sense: such a history
that declares the canonical False (its recursor at its prelude type) has no
declared constant of type False.

The conclusion is about declarations, not about individual Check, Infer,
DefEq or Red derivations on open terms, and the model need not interpret
families as least fixed points. The translation
(Spec/TermAdmission/Translation.lean) keeps the declared names and uses
positional universe names. The model reads declarations as con-leche does:
theorems and opaque declarations contribute their types, not their values.
sorryAx is not protected; an axiom with that name still requires a choice
although con-leche's reader omits its record, and a definition whose value
mentions it is read only at its type.

The first five witnesses below are admitted histories from the empty context
on which `ax` holds; `accepted` is established only by fv/verify.py, as above.
Four have standard axioms only and together use every arm of `Admits`: the
three standard axioms with Eq, Iff, Nonempty and the four quotient entries; a
nested block over a preceding family, the authenticated autoParam over it, and
an ordinary family whose constructor consumes the wrapper; the exact library
declarations Nat.div, Char, String and String.ofList with their exported
dependencies, no axiom point at all (the statement pins the declarations'
names, the history and the absence of axioms; a theorem's identity binds only
its type, so it does not pin the proofs); and the canonical False followed by
a theorem and a definition whose translated records are in the history. The
fifth, an axiom P : Prop followed by an axiom of type P, satisfies the branch
of `ax` for nonstandard axioms with a choice that allows the later one.
`recursorWitness` admits canonical Eq and a two-constructor enumeration; both
rules of its translated recursor are read by `iotaEqOf`, its translated
history has a model, and in every model the recursor applied to a constructor
evaluates to the corresponding minor.

The premises marked `-- added:` in Spec were added to the Rust by pull
request #66. Where each rule states it, and where the circuit enforces it:

* Read canonical Quot.mk: QuotientStep for Quot.lift; rule/quotient.rs:19–29.
* Authenticate the full standard Quot.sound axiom: Admits.point through
  Reserved.pointMatches; the reserved-name address pin in store.rs:513–527,
  with the address in crates/vlean-hash/src/reserved_pins.rs:220–226.
* Check the stripped annotation is a type: Opens.pi.typed, when changed;
  rule.rs:926–928,978–986.
* Check opened index domains are types: IndexedFormerOpening.indexDomainSorts;
  rule.rs:929–936, with index_start set by the former caller,
  rule/family.rs:535.
* Separate recursive fields from later domains and indices:
  RecursiveConstructor.shape (RecursiveSeparation); rule/family.rs:1068–1069
  and 1110–1199, through LocalsArrayAbsent (rule/separation.rs).

The mutual arm has the same opened-index and recursive-separation premises,
in MutualFormerOpening.indexDomainSorts and MutualConstructor.separation,
enforced by the same rows.
Equation closure is already enforced by the constructor's CloseLam and
RecursorRuleCheck reads (rule/family.rs:920–931,1101–1107).

The term rules mirror rule.rs, rule/{family,inductive,quotient,separation}.rs and
store.rs::slot_air in crates/vlean-circuit by inspection at
1c75dc83a7f77f1c51035f0cab3f3c6b8bbd29e4. Two independent audits per rule
group (reduction and level rules, typing, declaration admission) re-inspected
the non-nested rules at that revision; that is still inspection, not a
differential test. Since then the mirrored files changed only by the removal
of the nested pipeline, the dispatch of the nested public rules and the
restored block-spec-prefix AIR, the move of three helpers of the removed
nested module (binder_tail, array_reverse, nested_stage) to
rule/inductive.rs, and the removal of BlockDone's completion kind, which only
the removed nested seal could provide (rule/family.rs); among the other pinned
files, a comment in rule/order.rs was corrected. Line citations in Spec refer
to the current sources. The nested arm is mirrored by
crates/vlean-circuit/src/rule/nested_public/, which was inspected against the
Lean rule family by family; the review reports are not part of the
repository, and that too is inspection. The
direct and empty paths are the
cases in rule/inductive.rs; its field axiom-set checks are outside the
term-level abstraction. fv/nested-rule-sources.json pins the shared Rust rule
sources, including every file the term rules mirror and, for the nested arm,
the eighteen family files with their dispatch (nested_public/mod.rs), bus
contract (contract.tsv), the bus builders generated from it (both
nested_public/contract.rs files) and the rule schemas
(docs/nested-public/<family>.json); a change to one fails fv/verify.py until
the mirror is re-inspected and the pin refreshed. Other files that shape what
the circuit accepts are not pinned, and a change to one does not fail
fv/verify.py: docs/rule-fields.json and crates/vlean-cert/src/schema.rs (the
fields, rank and kind of every other rule), crates/vlean-circuit/src/air.rs
(the constraint builders and the Bus enum), crates/vlean-circuit/src/lib.rs
(which leaves reference-only rules out of the key), literal.rs and
hash_air.rs in crates/vlean-circuit/src (literal support, the digest AIRs and
block-spec-prefix) and crates/vlean-hash/src/quotient.rs (the quotient
templates). None was pinned before the nested port.

Trusted files outside fv/: crates/vlean-hash/src/reserved_pins.rs supplies the
protected spellings. fv/verify.py compares the explicit point records and
family identities against tests/lean/*.ndjson and checks Eq, Nat and
Quot.sound against con-leche's kernel pins. fv/GenerateReserved.lean renders
the arithmetic and string identity closures (ReservedNatData.lean,
ReservedStringData.lean) and fv/GenerateCertificatePrelude.lean the checked
prelude (ArithmeticCertificate/Data.lean, StringCertificate/Data.lean) from
tests/lean/NatArithmetic.ndjson and LiteralAdmission.ndjson; verify.py
regenerates all four and compares them byte for byte. The Rust test
cli_hash_matches_all_reserved_pins (vlean-cli/tests/workflow.rs) hashes the
same exports against the circuit's pin table. Theorem identities bind their
types, not their proofs (vlean-hash/src/lib.rs:346–349). autoParam is
authenticated separately over exactly the preceding nested blocks: its
identity body and a nullary Lean.Syntax.missing inhabitant must match.
-/
import Spec.TermAdmission.PublicAxioms
import Spec.StringCertificate.Accepted

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission

theorem soundness (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (ax : AxiomHypothesis V h.declarations) (accepted : StringCertificate.Accepted) :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by sorry

theorem soundnessStandard (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (standard : StandardAxiomsOnly h.declarations) (accepted : StringCertificate.Accepted) :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by sorry

theorem noFalseType (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (standard : StandardAxiomsOnly h.declarations) (accepted : StringCertificate.Accepted)
    (hasFalse : ConLeche.DeclaresFalse (· ∈ ConLeche.constantsOf (translate h.declarations)))
    {c : ConLeche.ConstantInfo} (declared : c ∈ ConLeche.constantsOf (translate h.declarations)) :
    c.type ≠ .const ConLeche.falseName [] := by sorry

/-- The three standard axioms, the four quotient entries and their prerequisites. -/
theorem standardAxiomsWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ),
      StandardAxiomsOnly h.declarations ∧ AxiomHypothesis V h.declarations ∧
      (∀ name ∈ [ConLeche.propextName, ConLeche.choiceName, ConLeche.quotSoundName],
        ∃ p : Point, Declaration.point p ∈ h.declarations ∧ p.name = name ∧ p.value = .axiomDecl) ∧
      ∀ k : QuotientPackage.Part, ∃ q : QuotientEntry,
        Declaration.quotient q ∈ h.declarations ∧ q.part = k := by sorry

/-- A nested block `Syntax` over a preceding `UserList` family (`missing : Syntax` and
`node : UserList Syntax → Syntax`, with one auxiliary recursor for `UserList Syntax`), the
authenticated autoParam over it, and an ordinary family whose constructor field is a saturated
autoParam, stripped to Syntax. -/
theorem nestedAutoParamWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (list b : Families.Block) (syn : Families.Nested.PublicBlock)
      (wrapper : Point),
      let xs : List Declaration := [.family b,.point wrapper,.nested syn,.family list]
      let wrapped : Expr := Families.apps (.const 9 [.succ .zero]) [.const 4 [],.const 5 []]
      Admits xs Γ ∧ StandardAxiomsOnly xs ∧ AxiomHypothesis V xs ∧
      let parameter : Expr := .sort (.succ (.param 0))
      let listAt (i : Nat) : Expr := .app (.const 0 [.param 0]) (.bvar i)
      list.members.map (fun m => (m.former.index,m.former.name,m.former.type,m.ctors.map (·.type))) =
        [(0,.str .anonymous "UserList",.pi parameter parameter,
          [.pi parameter (listAt 0),.pi parameter (.pi (.bvar 0) (.pi (listAt 1) (listAt 2)))])] ∧
      syn.original.members.map (fun m => (m.former.index,m.former.type,m.ctors.map (·.type))) =
        [(4,.sort (.succ .zero),[.const 4 [],
          .pi (.app (.const 0 [.zero]) (.const 4 [])) (.const 4 [])])] ∧
      syn.auxiliary.length = 1 ∧
      wrapper = ⟨9,ConLeche.autoParamName,1,Reserved.autoParamType 4,
        .definition (Reserved.autoParamBody 4)⟩ ∧
      canonical xs 9 = some ConLeche.autoParamName ∧
      b.members.map (fun m => (m.former.index,m.former.type,m.ctors.map (·.type))) =
        [(10,.sort (.succ .zero),[.pi wrapped (.const 10 [])])] ∧
      Families.Strips (Reserved.annotations (canonical [.point wrapper,.nested syn,.family list]))
        wrapped (.const 4 []) := by sorry

/-- The exact library declarations Nat.div, Char, String and String.ofList with their exported
dependencies and no axiom point. Their reserved names are authenticated. The statement pins
names, the history and the absence of axioms, not the proofs. -/
theorem libraryWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (div ofList : Point) (s c : Families.Block)
      (sm cm : Families.Member),
      StandardAxiomsOnly h.declarations ∧ AxiomHypothesis V h.declarations ∧
      (∀ p : Point, Declaration.point p ∈ h.declarations → p.value ≠ .axiomDecl) ∧
      Declaration.point div ∈ h.declarations ∧ div.name = ConLeche.natDivName ∧
      canonical h.declarations div.index = some ConLeche.natDivName ∧
      Declaration.family c ∈ h.declarations ∧ c.members = [cm] ∧ cm.former.name = ConLeche.charName ∧
      canonical h.declarations cm.former.index = some ConLeche.charName ∧
      Declaration.family s ∈ h.declarations ∧ s.members = [sm] ∧ sm.former.name = ConLeche.stringName ∧
      canonical h.declarations sm.former.index = some ConLeche.stringName ∧
      Declaration.point ofList ∈ h.declarations ∧ ofList.name = ConLeche.stringOfListName ∧
      canonical h.declarations ofList.index = some ConLeche.stringOfListName := by sorry

/-- An axiom `P : Prop` and then an axiom of type `P`: the choice for `P` must allow the later one. -/
theorem dependentAxiomsWitness (V : Type _) [ConLeche.SetTheory V] :
    let P : Point := ⟨0,.str .anonymous "P",0,.sort .zero,.axiomDecl⟩
    let h : Point := ⟨1,.str .anonymous "h",0,.const 0 [],.axiomDecl⟩
    ∃ (Γ : Families.Context) (run : Admitted Γ), run.declarations = [.point h,.point P] ∧
      AxiomHypothesis V run.declarations := by sorry

/-- The empty family named False at `Prop` reaches canonical False; a theorem `False → False` and
a definition `Prop : Sort 1` follow, and their records are in the translated history. -/
theorem falseWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member) (thm dfn : Point),
      h.declarations = [.point dfn,.point thm,.family b] ∧ b.members = [m] ∧
      m.former.name = ConLeche.falseName ∧ m.former.type = .sort .zero ∧ m.ctors = [] ∧
      thm.value = .theoremDecl (.lam (.const m.former.index []) (.bvar 0)) ∧
      thm.type = .pi (.const m.former.index []) (.const m.former.index []) ∧
      dfn.value = .definition (.sort .zero) ∧ dfn.type = .sort (.succ .zero) ∧
      StandardAxiomsOnly h.declarations ∧ AxiomHypothesis V h.declarations ∧
      let C (c : ConLeche.ConstantInfo) := c ∈ ConLeche.constantsOf (translate h.declarations)
      ConLeche.DeclaresFalse C ∧
      (∃ cv : ConLeche.ConstantVal, C (.thmInfo cv) ∧ cv.name = thm.name ∧
        cv.type = .forallE (.const ConLeche.falseName []) (.const ConLeche.falseName [])) ∧
      ∃ (cv : ConLeche.ConstantVal) (v : ConLeche.Expr) (hint : ConLeche.ReducibilityHint),
        C (.defnInfo cv v hint) ∧ cv.name = dfn.name ∧ cv.type = .sort (.succ .zero) ∧ v = .sort .zero := by sorry

/-- After canonical Eq, a user enumeration `Choice` with constructors `left` and `right`. Both rules of
its translated recursor are read by `iotaEqOf`; its history has a model; and in every model the two
constructors differ and `Choice.rec (fun _ => Choice) right left` sends each constructor to the
minor of its rule. -/
theorem recursorWitness (V : Type _) [ConLeche.SetTheory V] :
    let name : ConLeche.Name := .str .anonymous "Choice"
    let ch : ConLeche.Expr := .const name []
    let lf : ConLeche.Expr := .const (name.str "left") []
    let rt : ConLeche.Expr := .const (name.str "right") []
    let recExpr : ConLeche.Expr := .const (name.str "rec") [.succ .zero]
    let call (major : ConLeche.Expr) : ConLeche.Expr := .app (.app (.app (.app recExpr (.lam ch ch)) rt) lf) major
    ∃ (Γ : Families.Context) (h : Admitted Γ) (eqB choiceB : Families.Block),
      h.declarations = [.family choiceB,.family eqB] ∧
      let C (c : ConLeche.ConstantInfo) := c ∈ ConLeche.constantsOf (translate h.declarations)
      ConLeche.DeclaresEq C ∧
      (∃ caps, C (.indInfo ⟨name,[],.sort (.succ .zero)⟩ caps)) ∧
      C (.ctorInfo ⟨name.str "left",[],ch⟩ 0 0 name) ∧
      C (.ctorInfo ⟨name.str "right",[],ch⟩ 0 0 name) ∧
      (∃ type k rules, rules.length = 2 ∧
        C (.recInfo ⟨name.str "rec",[.num .anonymous 0],type⟩ 3 3 k rules) ∧
        ∀ i rl, rules[i]? = some rl →
          ∃ e, ConLeche.iotaEqOf ⟨name.str "rec",[.num .anonymous 0],type⟩ 3 3 i rl = some e) ∧
      (∃ model, ConLeche.IsModel V model C) ∧
      ∀ model, ConLeche.IsModel V model C →
        ∀ φ, ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ lf ≠
              ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ rt ∧
            ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ (call lf) =
              ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ rt ∧
            ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ (call rt) =
              ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ lf := by sorry

end VLean.TermAdmission
