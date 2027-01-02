import Proof.K.History.Stage.Canonical
import Proof.TermAdmission.StringCharWitnessFamilies

/-! The condition on the earlier declarations cannot be dropped from
`Batch.authentic_of_step`. An admitted history can declare axioms named
UInt32 and UInt32.isValidChar. The Char block over these axioms passes the
family step and matches the reserved identity under the assigned names, but
not under the canonical names, which exclude both axioms. The assignment here
is not the one built from the setup, which ties the two names to the
addresses of the genuine declarations. -/
set_option autoImplicit false
namespace VLean.K.History.Stage.Canonical.Counterexample

open Swirl J0 Core Core.Admission Core.Families CoreSoundness TermAdmission
open Core.Families.Example (bind plug)
open NatLeFamily (constAt sortChecked)
open WitnessStringFamilies (block member)
open Expressions (Reads)

private abbrev root := ConLeche.Name.str .anonymous
private abbrev one : Level := .succ .zero

def data : Point := ⟨214, root "UInt32", 0, .sort one, .axiomDecl⟩
def valid : Point :=
  ⟨215, (root "UInt32").str "isValidChar", 0, .pi (.const 214 []) (.sort .zero), .axiomDecl⟩

def ds : List Declaration := [.point valid, .point data]
def first : Context := publishPoint empty data
def Γ : Context := publishPoint first valid
def B : Block := block true

private theorem axiomStep {prior : List Declaration} {before : Context}
    (prev : Admits prior before) (p : Point) (kind : p.value = .axiomDecl)
    (names : NewNames prior (.point p)) (fresh : Fresh before p.index)
    (ordinary : p.name ∉ Reserved.protectedNames) (closed : Families.Closed p.universes p.type)
    {u : Level} (formed : HasSort before p.type u) :
    Admits (.point p :: prior) (publishPoint before p) :=
  .point prev names (.admit fresh (fun h => (ordinary h).elim) closed u formed
    (by intro v h; simp [kind, PointValue.body?] at h) (by intro _ h; simp [kind] at h))

private theorem reachesData : Admits [.point data] first :=
  axiomStep .empty data rfl (by simp [NewNames]) (fun _ _ _ h => h.elim) (by decide)
    ⟨rfl, rfl, by decide⟩ ⟨_, sortChecked _, .inl rfl⟩

theorem reaches : Admits ds Γ := by
  refine axiomStep reachesData valid rfl ?_ ?_ (by decide) ⟨rfl, rfl, by decide⟩ (u := one) ?_
  · exact NatAddWitness.freshName (by decide)
  · exact NatAddWitness.freshIndex reachesData (by decide)
  · have dom : Core.Check first.1 first.2 (.const 214 []) (.sort one) :=
      constAt (.inr ⟨rfl, rfl, rfl⟩) rfl rfl rfl
    exact ⟨_, NatAddWitness.PProdBlock.piAt (Γ := first) (d := 0) (B := .sort .zero) dom
      (sortChecked _) (.limax_same _) (by decide) (by decide) rfl rfl, .inl rfl⟩

def after : Context := published (Reserved.roles (canonical ds)) Γ B

theorem step : FamilyStep (Reserved.roles (canonical ds)) (Reserved.annotations (canonical ds)) Γ B after :=
  WitnessStringFamilies.familyStep _ _ (ch := true)
    ⟨.inl (.inr ⟨rfl, rfl, rfl⟩), .inr ⟨rfl, rfl, rfl⟩⟩ (by decide) (by decide)

/-! One-limb digests below 1000 stand for the slots of the same number. -/

def slot : Digest → Nat
  | [k] => if k.val < 1000 then k.val else 1000 + Encodable.encode [k]
  | d => 1000 + Encodable.encode d

private theorem slot_cases (d : Digest) :
    (∃ k, d = [k] ∧ k.val < 1000 ∧ slot d = k.val) ∨ slot d = 1000 + Encodable.encode d := by
  unfold slot
  split
  · split
    · exact .inl ⟨_, rfl, ‹_›, rfl⟩
    · exact .inr rfl
  · exact .inr rfl

theorem slot_injective : Function.Injective slot := by
  intro d e eq
  rcases slot_cases d with ⟨k, rfl, lt, hk⟩ | hd <;> rcases slot_cases e with ⟨l, rfl, lt', hl⟩ | he
  · rw [Fin.ext (hk.symm.trans (eq.trans hl))]
  · omega
  · omega
  · exact Encodable.encode_injective (by omega)

def name (i : Nat) : ConLeche.Name :=
  if i = 201 then ConLeche.charName else if i = 212 then ConLeche.charName.str "mk"
  else if i = 213 then ConLeche.charName.str "rec" else if i = 214 then root "UInt32"
  else if i = 215 then (root "UInt32").str "isValidChar" else .num .anonymous i

theorem name_injective : Function.Injective name := by
  intro i j eq
  unfold name at eq
  split_ifs at eq <;> first
    | omega
    | exact absurd eq (by decide)
    | exact (ConLeche.Name.num.inj eq).2
    | cases eq

def ids : Assignment := ⟨slot, name, slot_injective, name_injective, fun _ _ => True⟩

private def head (tag : F) : Digest := tag :: List.replicate 7 0

/-- The openings of the two axioms, of their types, and of the block's members. -/
def log : Log := [
  ⟨zero, head 1, [1001]⟩,
  ⟨zero, head 2, [1002]⟩, ⟨[1002], [1001], [1003]⟩,
  ⟨zero, head 6, [1004]⟩,
  ⟨zero, head 17, [1005]⟩, ⟨[1005], [1003], [1006]⟩, ⟨[1005], [1001], [1007]⟩,
  ⟨zero, head 18, [1008]⟩, ⟨[1008], [214], [1009]⟩, ⟨[1009], [1004], [1010]⟩,
  ⟨zero, head 21, [1011]⟩, ⟨[1011], [1010], [1012]⟩, ⟨[1012], [1007], [1013]⟩,
  ⟨zero, address![48, 0, 0, 0], [1014]⟩, ⟨[1014], [0], [1015]⟩,
  ⟨[1015], [1006], [214]⟩, ⟨[1015], [1013], [215]⟩,
  ⟨zero, address![54, 0 | []], [201]⟩, ⟨zero, address![54, 1 | []], [212]⟩,
  ⟨zero, address![54, 2 | []], [213]⟩]

set_option maxRecDepth 10000 in
theorem good : ¬Bad log := by
  unfold Bad
  decide

private noncomputable abbrev refs := Judgment.references log ids.slot

private theorem levelZero : LevelHash.readLevel log [1001] = .zero :=
  (LevelHash.Reads.zero good (.step (by decide) .done)).eq

private theorem levelOne : LevelHash.readLevel log [1003] = one :=
  (LevelHash.Reads.succ (x := [1001]) good (.step (next := [1002]) (by decide) (.step (by decide) .done))
    (LevelHash.Reads.zero good (.step (by decide) .done))).eq

private theorem noLevels : LevelHash.readLevels log [1004] = [] :=
  LevelHash.ListOpening.eq (total := 0) good ⟨[], .step (by decide) .done, rfl⟩

private theorem readsData : Reads log refs [1006] data.type := by
  have h := Reads.sort (refs := refs) (x := [1003]) (d := [1006]) good
    (.step (next := [1005]) (by decide) (.step (by decide) .done))
  rwa [show refs.level [1003] = one from levelOne] at h

private theorem readsProp : Reads log refs [1007] (.sort .zero) := by
  have h := Reads.sort (refs := refs) (x := [1001]) (d := [1007]) good
    (.step (next := [1005]) (by decide) (.step (by decide) .done))
  rwa [show refs.level [1001] = .zero from levelZero] at h

private theorem readsConst : Reads log refs [1010] (.const 214 []) := by
  have h := Reads.const (refs := refs) (x := [214]) (y := [1004]) (d := [1010]) good
    (.step (next := [1008]) (by decide) (.step (next := [1009]) (by decide) (.step (by decide) .done)))
  rwa [show refs.levels [1004] = [] from noLevels, show refs.slot [214] = 214 from rfl] at h

private theorem readsValid : Reads log refs [1013] valid.type :=
  Reads.pi good
    (.step (next := [1011]) (by decide) (.step (next := [1012]) (by decide) (.step (by decide) .done)))
    readsConst readsProp

private theorem bindsData : K.Point.Binding log refs [214] data :=
  ⟨rfl, 0, [0], [1006], [], .step (next := [1014]) (by decide) (.step (next := [1015]) (by decide)
    (.step (by decide) .done)), rfl, readsData.eq.symm, rfl⟩

private theorem bindsValid : K.Point.Binding log refs [215] valid :=
  ⟨rfl, 0, [0], [1013], [], .step (next := [1014]) (by decide) (.step (next := [1015]) (by decide)
    (.step (by decide) .done)), rfl, readsValid.eq.symm, rfl⟩

theorem admitted : Admitted ids log ds Γ where
  reaches := reaches
  recorded := by
    constructor
    · intro i n mem
      change (i, n) ∈ [(215, valid.name), (214, data.name)] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro d mem
      simp only [ds, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, bindsValid⟩
      · exact ⟨_, bindsData⟩
  invariant := trivial

theorem bound : K.Point.BoundFamily log refs B := by
  intro e mem
  change e ∈ [⟨(member true).former, .former 0, 0⟩, ⟨(WitnessStringFamilies.ctor true).toConstant, .ctor 0 0, 0⟩,
    ⟨(member true).recursor, .recursor 0, 1⟩] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨[201], rfl, [], [], .step (by decide) .done⟩
  · exact ⟨[212], rfl, [], [], .step (by decide) .done⟩
  · exact ⟨[213], rfl, [], [], .step (by decide) .done⟩

theorem labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name := by decide

theorem suffix : ∀ m ∈ B.members, m.recursor.name = .str m.former.name "rec" := by decide

theorem matched : Reserved.blockMatches (fun i => some (ids.name i)) B = true := by decide

theorem not_authentic : ¬Batch.Authentic ds B := by
  intro auth
  obtain ⟨e, he, eq⟩ := Closure.formerEntry (b := B) (m := member true) (.head _)
  have := auth e he (by rw [eq]; decide)
  exact absurd this (by decide)

/-- Every condition of `Batch.authentic_of_step` except the one on the earlier
declarations holds here, and so do the suffix and address conditions. The
conclusion fails, with the roles and annotations of the history itself. -/
theorem external_needed :
    ∃ (ids : Assignment) (log : Log) (ds : List Declaration) (Γ after : Context) (B : Block),
      ¬Bad log ∧ Admitted ids log ds Γ ∧
      FamilyStep (Reserved.roles (canonical ds)) (Reserved.annotations (canonical ds)) Γ B after ∧
      (∀ e ∈ B.entries, Fresh Γ e.constant.index) ∧
      (∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name) ∧
      (∀ m ∈ B.members, m.recursor.name = .str m.former.name "rec") ∧
      K.Point.BoundFamily log (Judgment.references log ids.slot) B ∧
      Reserved.blockMatches (fun i => some (ids.name i)) B = true ∧ ¬Batch.Authentic ds B :=
  ⟨ids, log, ds, Γ, after, B, good, admitted, step,
    fun e he => NatAddWitness.freshIndex reaches
      ((by decide : ∀ e ∈ B.entries, e.constant.index ∉ (historyEntries ds).map Prod.fst) e he),
    labels, suffix, bound, matched, not_authentic⟩

end VLean.K.History.Stage.Canonical.Counterexample
