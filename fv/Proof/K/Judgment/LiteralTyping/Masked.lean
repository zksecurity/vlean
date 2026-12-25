import Proof.K.Judgment.LiteralTyping
import Proof.K.Judgment.LiteralTyping.Masked.Rows
import Batteries.Tactic.OpenPrivate

/-! The literal typing rows with restricted implicit pins. The pin reads are
those of the original environment. Each row pays for the pins that it uses,
so the same rows derive the judgments whose rules see only eligible
primitive addresses. -/

set_option autoImplicit false
namespace VLean.K.Judgment.LiteralTyping
open Swirl Core Core.Families Expressions JudgmentRouting
open CoreSoundness.Locality (pinSource)
open Application (Store)
open private listed_134 listed_135 listed_144 listed_145 from Proof.K.Judgment.LiteralTyping

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {allow : Nat → Bool} {Γ : Context} {s : Environment}
  {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
  {x y rank : F}

private theorem natPin (read : ReadsNatPin params d s events)
    (enabled : Enabled params events d allow 528) :
    ReadsNatPin params d (pinSource s allow) events :=
  read.masked enabled fun i on eq => by simp [pinSource, on, eq]

private theorem ctorPins (read : ReadsNatCtorPins params d s events)
    (zero : Enabled params events d allow 560) (succ : Enabled params events d allow 592) :
    ReadsNatCtorPins params d (pinSource s allow) events where
  zero := read.zero.masked zero fun i on eq => by simp [pinSource, on, eq]
  succ := read.succ.masked succ fun i on eq => by simp [pinSource, on, eq]

private theorem stringPins (read : ReadsStringPins params d s events)
    (string : Enabled params events d allow 688) (ofList : Enabled params events d allow 720)
    (charOfNat : Enabled params events d allow 784) (listNil : Enabled params events d allow 816)
    (listCons : Enabled params events d allow 848) :
    ReadsStringPins params d (pinSource s allow) events where
  string := read.string.masked string fun i on eq => by simp [pinSource, on, eq]
  ofList := read.ofList.masked ofList fun i on eq => by simp [pinSource, on, eq]
  charOfNat := read.charOfNat.masked charOfNat fun i on eq => by simp [pinSource, on, eq]
  listNil := read.listNil.masked listNil fun i on eq => by simp [pinSource, on, eq]
  listCons := read.listCons.masked listCons fun i on eq => by simp [pinSource, on, eq]

/-- What the members of a string row enable. -/
private theorem maskedString
    (enabled : ∀ m ∈ stringShape.members, Enabled params events d allow m.pin)
    (reads : Reads params d s traces events) :
    ReadsNatCtorPins params d (pinSource s allow) events ∧
      ReadsStringPins params d (pinSource s allow) events :=
  ⟨ctorPins reads.ctors (enabled stringZero (by decide)) (enabled stringSucc (by decide)),
    stringPins reads.strings (enabled stringType (by decide)) (enabled stringOfList (by decide))
      (enabled stringCharOfNat (by decide)) (enabled stringListNil (by decide))
      (enabled stringListCons (by decide))⟩

/-- What the members of a natural number row enable. -/
private theorem maskedNat
    (enabled : ∀ m ∈ natShape.members, Enabled params events d allow m.pin)
    (reads : Reads params d s traces events) :
    ReadsNatPin params d (pinSource s allow) events ∧
      ReadsNatCtorPins params d (pinSource s allow) events :=
  ⟨natPin reads.nat (enabled natType (by decide)),
    ctorPins reads.ctors (enabled natZero (by decide)) (enabled natSucc (by decide))⟩

/-- AIRs 134 and 135 on the Check bus. The rows compare with the positive
limbs of the empty digest, so the signed form of that digest is not used. -/
theorem check_literal_masked (inventory : checkInventory key = true)
    (empty : checkEmptySets key = true) (declared : Slot.checkTypes key = true)
    (ranks : Constants.checkDeclarationRanks key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (reads : Reads params d Γ.1 traces events)
    (eligible : Eligible params events d allow rank.val)
    (_signed : AxiomSets.Union.EmptySigned params)
    (decl : Constants.ReadsConstType key params pvs traces events d (masked Γ allow) rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 18 [x,y,rank])
    (selected : route.air = 134 ∨ route.air = 135)
    (ih : Point.Below key params pvs traces events (d.reading traces) (masked Γ allow) rank.val) :
    Check (masked Γ allow).1 (masked Γ allow).2
      ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  have layouts := inventory
  simp only [checkInventory, Bool.and_eq_true] at layouts
  simp only [checkEmptySets, Bool.and_eq_true] at empty
  rcases selected with string | nat
  · obtain ⟨active, _, _, parent⟩ :=
      of_provider layouts.1.1.1 routing provider string (by decide) listed_134
    obtain ⟨ctors, pins⟩ := maskedString (fun _ mem {_} => Shape.enabled empty.1.1.1 ranks declared
      store.batch provider string active (parent ▸ eligible) mem) reads
    exact check_string_row (Γ := masked Γ allow) inventory ranks routing store levels ctors pins
      reads.types decl provider string ih
  · obtain ⟨active, _, _, parent⟩ :=
      of_provider layouts.1.1.2 routing provider nat (by decide) listed_135
    obtain ⟨pin, ctors⟩ := maskedNat (fun _ mem {_} => Shape.enabled empty.1.1.2 ranks declared
      store.batch provider nat active (parent ▸ eligible) mem) reads
    exact check_nat_row (Γ := masked Γ allow) inventory ranks routing store levels reads.bounded
      pin ctors decl provider nat ih

/-- AIRs 144 and 145 on the Infer bus. -/
theorem infer_literal_masked (inventory : checkInventory key = true)
    (empty : checkEmptySets key = true) (declared : Slot.checkTypes key = true)
    (ranks : Constants.checkDeclarationRanks key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (reads : Reads params d Γ.1 traces events)
    (eligible : Eligible params events d allow rank.val)
    (_signed : AxiomSets.Union.EmptySigned params)
    (decl : Constants.ReadsConstType key params pvs traces events d (masked Γ allow) rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 19 [x,y,rank])
    (selected : route.air = 144 ∨ route.air = 145)
    (ih : Point.Below key params pvs traces events (d.reading traces) (masked Γ allow) rank.val) :
    Infer (masked Γ allow).1 (masked Γ allow).2
      ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  have layouts := inventory
  simp only [checkInventory, Bool.and_eq_true] at layouts
  simp only [checkEmptySets, Bool.and_eq_true] at empty
  rcases selected with string | nat
  · obtain ⟨active, _, _, parent⟩ :=
      of_provider layouts.1.2 routing provider string (by decide) listed_144
    obtain ⟨ctors, pins⟩ := maskedString (fun _ mem {_} => Shape.enabled empty.1.2 ranks declared
      store.batch provider string active (parent ▸ eligible) mem) reads
    exact infer_string_row (Γ := masked Γ allow) inventory ranks routing store levels ctors pins
      reads.types decl provider string ih
  · obtain ⟨active, _, _, parent⟩ :=
      of_provider layouts.2 routing provider nat (by decide) listed_145
    obtain ⟨pin, ctors⟩ := maskedNat (fun _ mem {_} => Shape.enabled empty.2 ranks declared
      store.batch provider nat active (parent ▸ eligible) mem) reads
    exact infer_nat_row (Γ := masked Γ allow) inventory ranks routing store levels reads.bounded
      pin ctors decl provider nat ih

end VLean.K.Judgment.LiteralTyping
