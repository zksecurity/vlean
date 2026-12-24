import Proof.K.Nested.Typing.Judgments
import Proof.K.Nested.Typing.Encoding
import Proof.K.Judgment.Batch

/-! Typing and comparison at the five stage bundles of a nested certificate,
from the unit requests of a checked production batch
(`docs/nested-public/contract.md` §1.8 and §1.9).

| `b` | bundle | theorem |
| --- | --- | --- |
| 0 | `beforeBundle` | `typed_stages` |
| 1 | `formerBundle` | `typed_stages` |
| 2 | `ctorRowBundle` | `typed_stages` |
| 3 | `ctorRecBundle` | `typed_stages` |
| 4 | `rulesBundle`, `streamBundle` | `typed_rules` |

The last bundle is separate. Its view holds the generated recursor types,
whose universe scope is a check of the certificate at an earlier bundle.

These premises remain. `Normalization` holds the four relations `NpHN`,
`NpHR`, `NpRigid` and `NpNonProof`. `BatchFacts` holds the history before the
block, the opened certificate tables and the choice of the source list. -/

set_option autoImplicit false
namespace VLean.K.Nested.Typing
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment (EntryMeaning LocalTypes)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {refs : References} {log : Log} {arena : Nat → Vector F 8} {block first : F}
  {before : Context} {groups : List SourceGroup} {src : Sources before groups}
  {p : PublicBlock} {w : RelaxedWitness} {roles : Roles}

/-- The premises about the prefix `before` and the certificate `(block, first)`
that a batch does not establish by itself. The first group is the state of the
judgment and declaration induction at the block's first rank. The last two
fields are the certificate's opened tables and the coverage of the source list. -/
structure BatchFacts (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (refs : References) (log : Log)
    (block first : F) (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness) : Prop where
  imports : ImportsBacked log (EntryMeaning before refs log) events
  types : LocalTypes key params pvs traces events d before log first.val
  values : Judgment.Delta.LocalValues key params pvs traces events d before first.val
  below : Point.Below key params pvs traces events (d.reading traces) before first.val
  pins : Judgment.LiteralTyping.Pins params refs before.1
  slotTypes : Judgment.LiteralTyping.ReadsSlotType before.1 d traces events
  primitivePins : NatOp.Pins params
  primitives : NatOp.AddressAgrees params refs.slot before.1 traces
  definition : ∀ {i : F} {tail : List F} {n : Nat} {t : VLean.Expr} {q : Nat},
    Request events 7 (i :: 1 :: tail) → before.1.constType (d.slot i) n t q →
    before.1.kind (d.slot i) = .definition
  tables : View.BlockTables events d traces block first p w
  requests : SourceRequests events d traces block first src

/-- The stores and comparison helpers of a checked batch. -/
theorem setting_of_batch (inv : Judgment.Inventory key) (checks : Checks key)
    (batch : Batch key params pvs heights traces events)
    (store : Judgment.StoreFacts d refs log traces events) :
    Compare.Setting key params pvs heights traces events d :=
  ⟨⟨batch, inv.expressions, inv.arrays, store.agrees⟩, checks.comparison, store.level, store.levels⟩

/-- The View premises of a certificate. The literal bound, the literal roles,
the primitive classes, and the imported types and values come from the batch. -/
theorem viewFacts_of_batch (inv : Judgment.Inventory key)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (store : Judgment.StoreFacts d refs log traces events)
    (facts : BatchFacts key params pvs traces events d refs log block first src p w) :
    ViewFacts key params pvs traces events d block first src p w where
  history := {
    ranks := (Bool.and_eq_true_iff.mp inv.delta).2
    types := Judgment.readsConstType_of_local inv.declarations batch replay compress good facts.imports
      store.external store.slots facts.types
    below := facts.below }
  values := Judgment.readsConstValue_of_local inv.declarations batch replay compress good facts.imports
    store.external store.slots facts.values
  slots := ⟨facts.definition, NatOp.readsNatOp_of_addresses batch inv.primitives facts.primitivePins
    (fun i => congrFun store.slots i) facts.primitives⟩
  literals := .of_pins store.external.address facts.pins facts.slotTypes store.bounded
  tables := facts.tables
  requests := facts.requests

/-- The judgments of the four bundles before the generated recursors. -/
structure StagesTyped (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (roles : Roles) (src : Sources before groups) (p : PublicBlock) : Prop where
  atBefore : Typed events d traces block first 0 before.1 p.original.large (beforeBundle src p)
  atFormer : Typed events d traces block first 1 before.1 p.original.large (formerBundle roles src p)
  atCtorRow : Typed events d traces block first 2 before.1 p.original.large (ctorRowBundle roles src p)
  atCtorRec : Typed events d traces block first 3 before.1 p.original.large (ctorRecBundle roles src p)

/-- Every typing and comparison request at the bundles 0 to 3. -/
theorem typed_stages (inv : Judgment.Inventory key) (checks : Checks key)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (store : Judgment.StoreFacts d refs log traces events)
    (facts : BatchFacts key params pvs traces events d refs log block first src p w)
    (scope : BlockScope before p)
    (normal : ∀ b : F, b.val ≤ 3 →
      Normalization events d traces block first b p.original.large (bundleAt roles src p w b.val)) :
    StagesTyped events d traces block first roles src p := by
  have all (b : F) (small : b.val ≤ 3) :=
    typed_of_view (setting_of_batch inv checks batch store) checks
      (viewFacts_of_batch inv batch replay compress good store facts) scope
      (fun last => by
        rcases Nat.lt_or_ge 2 b.val with high | low
        · have := (stageCode_high high).1
          omega
        · have := (stageCode_low low).1
          omega) (normal b small)
  exact ⟨all 0 (by decide), all 1 (by decide), all 2 (by decide), all 3 (by decide)⟩

/-- Every typing and comparison request at the bundle of the generated rules.
`streamBundle` is the same bundle. -/
theorem typed_rules (inv : Judgment.Inventory key) (checks : Checks key)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (store : Judgment.StoreFacts d refs log traces events)
    (facts : BatchFacts key params pvs traces events d refs log block first src p w)
    (scope : BlockScope before p) (generated : GeneratedScope p w)
    (normal : Normalization events d traces block first 4 p.original.large (rulesBundle roles src p w)) :
    Typed events d traces block first 4 before.1 p.original.large (rulesBundle roles src p w) :=
  typed_of_view (b := 4) (roles := roles) (setting_of_batch inv checks batch store) checks
    (viewFacts_of_batch inv batch replay compress good store facts) scope (fun _ => generated) normal

/-! ### Reading a certificate check -/

/-- A typing request on a term stored in the level representation is a typing
judgment of the certificate on its encoding. -/
theorem Typed.infer_encoded {b : F} {S : StageBundle}
    (typed : Typed events d traces block first b before.1 p.original.large S) {h depth e ty : F}
    (small : Core.exprLpb (readExpr d traces e) ≤ p.original.numUniverses + p.original.large.toNat)
    (sent : Request events 253 [block, first, b, h, depth, e, ty]) :
    S.infer before.1 depth.val (encode (recursorFormals p.original) (readExpr d traces e))
      (Shift.readTerm (levelNames p.original.large) d traces ty) := by
  rw [← term_recursorFormals p.original small]
  exact typed.infer sent

/-- The same for a former or constructor type, which enters shifted past the
motive parameter. -/
theorem Typed.infer_shifted {b : F} {S : StageBundle}
    (typed : Typed events d traces block first b before.1 p.original.large S) {h depth e ty : F}
    {us : List Level} {raw : VLean.Expr}
    (shift : us = (List.range p.original.numUniverses).map fun i => .param (i + p.original.large.toNat))
    (small : Core.exprLpb raw ≤ p.original.numUniverses)
    (shifted : readExpr d traces e = Substitution.substExpr (Substitution.positionalLookup us) raw)
    (sent : Request events 253 [block, first, b, h, depth, e, ty]) :
    S.infer before.1 depth.val (encode (formals p.original.numUniverses) raw)
      (Shift.readTerm (levelNames p.original.large) d traces ty) := by
  have read := typed.infer sent
  rwa [Shift.readTerm, shifted, term_shifted shift small] at read

end VLean.K.Nested.Typing
