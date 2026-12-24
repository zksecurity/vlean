import Proof.K.Point.Quotient.Setup
import Proof.K.Judgment.Fact

/-! The declaration slot and import meaning of an AIR 211 CORE export. -/

set_option autoImplicit false
namespace VLean.K.Point.Quotient

open Swirl J0 Expressions ExportCore Judgment Core.Families
open private staticLayout from Proof.K.ExportCore.Static

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {route : Route} {a : Air} {r : Frame} {bus : Nat} {index : F} {core : Digest}
  {arena : Nat → Vector F 8} {log : Log} {d : Decoders} {refs : References} {Γ : Context}

/-- The quotient provider reads the slot whose address appears in its CORE entry. -/
theorem slot_of_provider (inventory : checkInventory key = true)
    (judgments : JudgmentRouting.checkInventory key = true)
    (ranks : Ranks.checkProviderInventory key = true)
    (declarations : Constants.checkDeclarationRanks key = true)
    (batch : Batch key params pvs heights traces events)
    (replay : SetupReplay arena params log) (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus index core)
    (air : route.air = 211) :
    ∃ kind rest,
      ((7, cell r.cur route.occurrence :: kind :: cell r.cur 21 :: cell r.cur 22 :: rest),
        (1 : F)) ∈ events ∧ rest.drop 12 = (route.entry params r).address := by
  obtain ⟨i, rfl⟩ := route_cases provider.listed air
  have premises := premises_of_provider inventory declarations batch
    (Routing.of_batch batch judgments ranks) member provider.active
  refine ⟨cell r.cur 20, L.cols r.cur 23 20, premises.own, ?_⟩
  have address : (L.cols r.cur 23 20).drop 12 = (Limbs.row 35).read params r := by
    rw [read_row]
    rfl
  rw [address, premises.address, member_address replay, entry_address]

private theorem entry_info (i : Fin 4) :
    ((admissionRoute i).entry params r).info = paramDigest params (1728 + 80 * i.val) := by
  fin_cases i <;> rfl

attribute [local irreducible] SetupData.literals SetupData.steps SetupData.roots

-- A type opening alone does not determine the tag or payload length.
private theorem setup_info (replay : SetupReplay arena params log) (i : Fin 4) :
    ∃ ty, Absorb log zero [Point.header 72 (Slot.Interface.quotientArity i.val), ty]
      (paramDigest params (1728 + 80 * i.val)) := by
  obtain ⟨size, z, _, one, two, _, h1, h2, q0, q1, q2, q3, _, r0, r1, r2, r3⟩ := staticLayout
  have header1 := replay.step _ _ _ h1
  have header2 := replay.step _ _ _ h2
  rw [size, replay.literal _ _ z, replay.literal _ _ one] at header1
  rw [size, replay.literal _ _ z, replay.literal _ _ two] at header2
  have step0 := replay.step _ _ _ q0
  have step1 := replay.step _ _ _ q1
  have step2 := replay.step _ _ _ q2
  have step3 := replay.step _ _ _ q3
  rw [size] at step0 step1 step2 step3
  fin_cases i
  · change ∃ ty, Absorb log zero [Point.header 72 1, ty] (paramDigest params (16 * 108))
    rw [root_digest replay r0]
    exact ⟨_, .step header1 (.step step0 .done)⟩
  · change ∃ ty, Absorb log zero [Point.header 72 1, ty] (paramDigest params (16 * 113))
    rw [root_digest replay r1]
    exact ⟨_, .step header1 (.step step1 .done)⟩
  · change ∃ ty, Absorb log zero [Point.header 72 2, ty] (paramDigest params (16 * 118))
    rw [root_digest replay r2]
    exact ⟨_, .step header2 (.step step2 .done)⟩
  · change ∃ ty, Absorb log zero [Point.header 72 1, ty] (paramDigest params (16 * 123))
    rw [root_digest replay r3]
    exact ⟨_, .step header1 (.step step3 .done)⟩

/-- The setup INFO and the row's unit expression request transport its
rank-zero type to an importing batch. -/
theorem entryMeaning_of_provider (inventory : checkInventory key = true)
    (judgments : JudgmentRouting.checkInventory key = true)
    (ranks : Ranks.checkProviderInventory key = true)
    (declarations : Constants.checkDeclarationRanks key = true)
    (batch : Batch key params pvs heights traces events)
    (replay : SetupReplay arena params log) (good : ¬Bad log)
    (external : OpenExpr.ExternalReads d refs log traces events)
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus index core)
    (air : route.air = 211)
    (ty : Γ.1.constType (refs.slot (route.entry params r).address)
      (cell r.cur 21).val (readExpr d traces (cell r.cur 22)) 0) :
    Judgment.EntryMeaning Γ refs log (route.entry params r) := by
  obtain ⟨i, rfl⟩ := route_cases provider.listed air
  have premises := premises_of_provider inventory declarations batch
    (Routing.of_batch batch judgments ranks) member provider.active
  have opening : Slot.TypeOpening log ((admissionRoute i).entry params r).info
      (cell r.cur 21) (paramDigest params (memberTypePin i)) := by
    rw [entry_info, premises.ownArity]
    exact Slot.Interface.quotient_type replay i.isLt
  constructor
  · intro fact
    exact (fact_has_no_type good fact opening).elim
  · intro arity digest imported
    obtain ⟨rfl, rfl⟩ := imported.unique good opening
    rw [(external.closed premises.typeHash).eq]
    exact ty
  · intro arity type value definition
    obtain ⟨_, setup⟩ := setup_info replay i
    rw [entry_info] at definition
    have same := (blocks_of_absorb good setup).symm.trans (blocks_of_absorb good definition)
    cases (List.cons.inj (List.cons.inj same).2).2

end VLean.K.Point.Quotient

#print axioms VLean.K.Point.Quotient.slot_of_provider
#print axioms VLean.K.Point.Quotient.entryMeaning_of_provider
