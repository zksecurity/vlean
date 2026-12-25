import Proof.K.History.Stage.Judgments
import Proof.K.History.Stage.Masked
import Proof.K.History.Stage.Pins
import Proof.K.History.Installation

/-! Instantiate the intermediate judgment induction with the prefix
preceding an ordinary or direct family. The first stage sees no type
from this span. The later stages see precisely the entries they install. -/

set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl Core Core.Families Core.Admission
open Stage (base)
open Judgment (masked)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {B : Core.Families.Block} {limit n : Nat}
  {first last tag owner : F} {h : Reserved.History} {b : Batch key params log}

local notation "prior" => (base Γ ids params log (b.counts ids))
local notation "roles" => (Reserved.roles h)

def TypesAt (b : Batch key params log) (ids : Assignment) (Γ : Context)
    (es : List Core.Families.Entry) (cut : Nat) : Prop :=
  ∀ Δ : Context,
    (∀ i u t q, Γ.1.constType i u t q → Δ.1.constType i u t q) →
    (∀ e ∈ es, ∀ q, Δ.1.constType e.constant.index e.universes e.constant.type q) →
    Judgment.LocalTypes key params b.w.publicValues b.w.traces b.events (b.localReader ids)
      Δ log cut (fun i => i ∈ [211,212,213,214,242])

/-- The selected types are the only varying input to judgment replay. The
reserved history `h` determines the roles of the entries, and `allow` selects
the implicit addresses of the earlier history that the rows may observe. -/
def MaskedStages (b : Batch key params log) (ids : Assignment) (h : Reserved.History)
    (Γ : Context) (B : Core.Families.Block) (allow : Nat → Bool) (first last : F) : Prop :=
  Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids)
    (withColumns (masked (base Γ ids params log (b.counts ids)) allow) B (Reserved.roles h)) first.val ∧
  ∀ es : List Core.Families.Entry, (∀ e ∈ es, e ∈ B.entries) → ∀ cut ≤ last.val,
    b.TypesAt ids Γ es cut →
    Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids)
      (withTypes (withColumns (masked (base Γ ids params log (b.counts ids)) allow) B
        (Reserved.roles h)) B (Reserved.roles h) es) cut

/-- The stages at which every implicit address is visible. -/
abbrev Stages (b : Batch key params log) (ids : Assignment) (h : Reserved.History)
    (Γ : Context) (B : Core.Families.Block) (first last : F) : Prop :=
  b.MaskedStages ids h Γ B (fun _ => true) first last

theorem masked_stages_of_span {allow : Nat → Bool} (layout : Layout key) (setup : Setup params log) (checks : PackageChecks key)
    (retain : Retains key params ids log) (named : EndToEnd.Pins.Named params ids)
    (backed : Backing key params log b.events) (front : b.Prefix ids ds Γ limit n)
    (span : ((59, [tag, owner, first, last]), (1 : F)) ∈ b.events)
    (le : first.val ≤ last.val) (small : last.val < 2 ^ 28) (finish : last.val ≤ n)
    (fresh : ∀ e ∈ B.entries, Fresh Γ e.constant.index)
    (indices : (B.entries.map (·.constant.index)).Nodup)
    (bound : Point.BoundFamily log (Judgment.references log ids.slot) B)
    (slots : Reuse.Slots b ids ⟨B, []⟩)
    (labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name)
    (auth : ∀ e ∈ B.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches h B = true)
    (eligible : Judgment.Eligible params b.events (b.localReader ids) allow last.val)
    (own : ∀ e ∈ B.entries, allow e.constant.index = true)
    (imports : ∀ {Ω}, Agrees Γ Ω → ImportsBacked log
      (Judgment.EntryMeaning (masked Ω allow) (Judgment.references log ids.slot) log) b.events) :
    b.MaskedStages ids h Γ B allow first last := by
  have families : b.FamilyIds := b.familyIds layout setup checks.nested.identity.names checks.interfaces
  have inj : Function.Injective (b.localReader ids).slot := b.local_injective ids layout setup checks.nested.identity families
  have fields := b.metadata_of_history ids layout setup checks named retain backed front.valid front.imports
  have pending := b.pending_of_observed ids inj (b.observed_of_evidence ids layout setup checks.interfaces
    checks.nested.arities checks.recFields.blocks.requests checks.nested.ranks front.valid
    (front.valid.evidence retain) fields)
  have past : b.Members ids ds last.val := front.past.before small finish
  have endLe : n ≤ limit := front.reaches.elim Nat.le_of_lt (fun h => h.2.le)
  have points : b.Earlier ids ds last.val := earlier_at_start front.before (finish.trans endLe)
  have pins (es : List Core.Families.Entry) (inside : ∀ e ∈ es, e ∈ B.entries) :
      Stage.Pinned params log ids prior (withTypes prior B roles es) := by
    have sub : es ⊆ B.entries := fun {_} h => inside _ h
    exact ⟨Stage.literalPins setup named front.valid bound labels auth fresh sub,
      Stage.arithmeticPins setup named front.valid bound labels auth fresh sub,
      Stage.quotientPins setup named front.valid bound labels auth fresh sub,
      Stage.natOpClass setup named bound labels auth fresh⟩
  have atStage (es : List Core.Families.Entry) (inside : ∀ e ∈ es, e ∈ B.entries)
      (cut : Nat) (lt : cut ≤ last.val)
      (types : Judgment.LocalTypes key params b.w.publicValues b.w.traces b.events (b.localReader ids)
        (withTypes prior B roles es) log cut (fun i => i ∈ [211,212,213,214,242])) :=
    Stage.below_masked layout setup checks.nested.arities checks.recFields.blocks.requests
      checks.nested.ranks front.valid front.imports points past pending fresh indices inside
      (Stage.columns b layout setup front.valid inj bound slots fresh roles es) (pins es inside) lt
      types (eligible.mono lt) (imports (Stage.agrees fresh))
  constructor
  · have early : b.Blocks ids Γ first.val := front.past.blocks checks.nested.members front.valid span (le.trans finish)
    rw [Stage.masked_columns own, ← emptyStage]
    exact atStage [] (by simp) _ le (early (by rw [emptyStage]; rfl))
  · intro es inside cut lt types
    rw [columnsStage, Stage.masked_types own]
    exact atStage es inside cut lt (types (withTypes prior B roles es)
      (fun _ _ _ _ h => .inl h)
      fun e mem _ => .inr ⟨e, mem, rfl, rfl, rfl⟩)

theorem stages_of_span (layout : Layout key) (setup : Setup params log) (checks : PackageChecks key)
    (retain : Retains key params ids log) (named : EndToEnd.Pins.Named params ids)
    (backed : Backing key params log b.events) (front : b.Prefix ids ds Γ limit n)
    (span : ((59, [tag, owner, first, last]), (1 : F)) ∈ b.events)
    (le : first.val ≤ last.val) (small : last.val < 2 ^ 28) (finish : last.val ≤ n)
    (fresh : ∀ e ∈ B.entries, Fresh Γ e.constant.index)
    (indices : (B.entries.map (·.constant.index)).Nodup)
    (bound : Point.BoundFamily log (Judgment.references log ids.slot) B)
    (slots : Reuse.Slots b ids ⟨B, []⟩)
    (labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name)
    (auth : ∀ e ∈ B.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches h B = true) :
    b.Stages ids h Γ B first last :=
  masked_stages_of_span layout setup checks retain named backed front span le small finish fresh
    indices bound slots labels auth (.all _ _ _ _) (fun _ _ => rfl)
    (front.imports (List.suffix_refl _) front.valid)

theorem MaskedStages.seal {allow : Nat → Bool} {r : Frame}
    (stages : b.MaskedStages ids h Γ B allow (cell r.cur 26) (cell r.cur 90))
    (ready : (cell r.cur 74).val < (cell r.cur 90).val)
    (formers : b.TypesAt ids Γ B.formers ((cell r.cur 74).val + 1))
    (entries : b.TypesAt ids Γ B.entries (cell r.cur 90).val) :
    Family.Singleton.Staged key params b.w.publicValues b.w.traces b.events (b.localReader ids)
      roles (withColumns (masked prior allow) B roles) B r :=
  ⟨stages.1, stages.2 _ (by simp [Block.entries]; grind) _ ready formers,
    stages.2 _ (fun _ h => h) _ le_rfl entries⟩

theorem MaskedStages.singleton {allow : Nat → Bool} {s : Direct.Decoded b ids}
    (stages : b.MaskedStages ids h Γ s.block allow s.first s.last)
    (entries : b.TypesAt ids Γ s.block.entries s.last.val) :
    s.Staged roles (masked prior allow) :=
  Direct.Decoded.Staged.of_below stages.1 (stages.2 _ (fun _ h => h) _ le_rfl entries)

theorem Stages.seal {r : Frame}
    (stages : b.Stages ids h Γ B (cell r.cur 26) (cell r.cur 90))
    (ready : (cell r.cur 74).val < (cell r.cur 90).val)
    (formers : b.TypesAt ids Γ B.formers ((cell r.cur 74).val + 1))
    (entries : b.TypesAt ids Γ B.entries (cell r.cur 90).val) :
    Family.Singleton.Staged key params b.w.publicValues b.w.traces b.events (b.localReader ids)
      roles (withColumns prior B roles) B r := by
  rw [← Stage.masked_all prior]
  exact MaskedStages.seal stages ready formers entries

theorem Stages.singleton {s : Direct.Decoded b ids}
    (stages : b.Stages ids h Γ s.block s.first s.last)
    (entries : b.TypesAt ids Γ s.block.entries s.last.val) :
    s.Staged roles prior := by
  rw [← Stage.masked_all prior]
  exact MaskedStages.singleton stages entries

end VLean.K.History.Batch
