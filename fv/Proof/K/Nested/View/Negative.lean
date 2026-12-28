import Proof.K.Nested.View.Stage
import Proof.K.Slot.Owner

set_option autoImplicit false
namespace VLean.K.Nested.View
open Swirl Expressions Core Core.Families Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (record)
open LevelNorm (need on eq)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- Certificate tags for the three source records tested by ViewNot.
The type-only entry has no specialized view test. -/
def sourceTag : SourceEntry → Option Nat
  | .former .. => some 0
  | .ctor .. => some 2
  | .alias .. | .definition .. => some 3
  | .typeOnly .. => none

/-- Reverse tag agreement at the unit slot request. The late case needs the
rank check only for entries selected into this particular source view. -/
structure NegativeReads (d : Decoders) (events : List Event) (before : Context) (first : Nat)
    (entries : List SourceEntry) : Prop where
  ind : ∀ {i code tail np ni nc flag}, ((7, i :: code :: tail), (1 : F)) ∈ events →
    before.2.indData (d.slot i) np ni nc flag → code = 4
  ctor : ∀ {i code tail parent j}, ((7, i :: code :: tail), (1 : F)) ∈ events →
    before.2.ctorOf (d.slot i) parent j → code = 5
  defn : ∀ {i code tail}, ((7, i :: code :: tail), (1 : F)) ∈ events →
    before.1.kind (d.slot i) = .definition → code = 1
  published : ∀ {i kind u ty v hasValue ax rank tail n t q},
    ((7, i :: kind :: u :: ty :: v :: hasValue :: ax :: rank :: tail), (1 : F)) ∈ events →
    before.1.constType (d.slot i) n t q →
    ∀ e ∈ entries, e.index = d.slot i → rank.val < first

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

private theorem testMiss {row : LevelNorm.Member} {r : Frame}
    (live : Judgment.Normal.Active params events row r) {value : Swirl.Expr} {flag inverse : Nat}
    (inverseEq : on row.selector
      ((value *ₑ c inverse) -ₑ (k 1 +ₑ (c flag *ₑ k (-1)))) ∈ row.zeros)
    (clear : on row.selector (c flag) ∈ row.zeros) :
    total params r value ≠ 0 := by
  intro zero
  have inv := live.poly inverseEq
  have fl : cell r.cur flag = 0 := live.poly clear
  change total params r value * cell r.cur inverse - (1 + cell r.cur flag * (-1)) = 0 at inv
  rw [zero, fl] at inv
  exact (by decide : (0 : F) - (1 + 0 * (-1)) ≠ 0) (by simpa only [Fin.zero_mul] using inv)

theorem viewNot_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true)
    {b first i tag : F} {before : Context} {groups : List Core.Families.Nested.SourceGroup}
    {entries : List SourceEntry} (reads : NegativeReads d events before first.val entries)
    (source : SourceObservations before d events)
    (sent : ((244, [b, first, i, tag]), (1 : F)) ∈ events) :
    ∀ e ∈ entries, e.index = d.slot i → sourceTag e = some tag.val → ¬e.valid before groups := by
  obtain ⟨row, among, r, live, msg⟩ :=
    viewProvider store.batch checked (rows := bus244) (by simp [buses]) (by decide) sent
  simp only [bus244, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [notInd, notCtor, notDefnKind, notDefnNatOp, notDefnElim, notLate, member,
      List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
    obtain ⟨rfl, rfl, rfl, rfl⟩ := msg
    intro e mem slot tagEq valid
    have typed : TermAdmission.HasType before (d.slot (cell r.cur 90)) := by
      rw [← slot]
      obtain ⟨q, ht⟩ := valid.1
      exact ⟨_, _, q, ht⟩
    have observed := live.record (bus := 7) (start := 90) (width := 24) (by decide)
    change ((7, cell r.cur 90 :: cell r.cur 91 :: _), (1 : F)) ∈ events at observed
  · have nz := testMiss live (value := k (-4) +ₑ c 91) (flag := 122) (inverse := 123)
      (by decide) (by decide)
    cases e <;> simp [sourceTag] at tagEq
    have data := valid.2.2.2.2
    simp only [SourceEntry.index] at slot
    rw [slot] at data
    have kind := reads.ind observed data
    exact nz (by simp [total, kind])
  · have nz := testMiss live (value := k (-5) +ₑ c 91) (flag := 122) (inverse := 123)
      (by decide) (by decide)
    cases e <;> simp [sourceTag] at tagEq
    have data := valid.2.2.2.2.2.1
    simp only [SourceEntry.index] at slot
    rw [slot] at data
    have kind := reads.ctor observed data
    exact nz (by simp [total, kind])
  · have nz := testMiss live (value := k (-1) +ₑ c 91) (flag := 122) (inverse := 123)
      (by decide) (by decide)
    have kind : before.1.kind (d.slot (cell r.cur 90)) = .definition := by
      rw [← slot]
      cases e <;> simp [sourceTag] at tagEq
      · exact valid.2.2.1
      · exact valid.2.2.2.1
    have code := reads.defn observed kind
    exact nz (by simp [total, code])
  · have nz := testMiss live (value := c 114) (flag := 128) (inverse := 129) (by decide) (by decide)
    have cls := (source.natOp
      (live.request (bus := 147) (message := [c 90, c 114, c 117]) (by decide)) typed).1
    have zero : before.1.natOpClass (d.slot (cell r.cur 90)) = 0 := by
      rw [← slot]
      cases e <;> simp [sourceTag] at tagEq
      · exact valid.2.2.2.1
      · exact valid.2.2.2.2.1
    exact nz (Fin.ext (cls.symm.trans zero))
  · have elim := (source.natOp
      (live.request (bus := 147) (message := [c 90, c 114, k 1]) (by decide)) typed).2
    have off : before.1.eliminator (d.slot (cell r.cur 90)) = false := by
      rw [← slot]
      cases e <;> simp [sourceTag] at tagEq
      · exact valid.2.2.2.2.1
      · exact valid.2.2.2.2.2.1
    simp only [total] at elim
    rw [off] at elim
    exact (by decide : false ≠ ((1 : F) != 0)) elim
  · have late : (cell r.cur 114).val ≤ (cell r.cur 97).val :=
      Expressions.le28 (live.natBound (col := 114) (by decide))
        (live.bound (s := splitAt 72 (c 97 +ₑ (c 114 *ₑ k (-1))) 125) (by decide) live.live)
        (by simp only [splitAt, total]; grind)
    change ((7, cell r.cur 90 :: cell r.cur 91 :: cell r.cur 92 :: cell r.cur 93 :: cell r.cur 94 ::
      cell r.cur 95 :: cell r.cur 96 :: cell r.cur 97 :: _), (1 : F)) ∈ events at observed
    obtain ⟨q, ht⟩ := valid.1
    rw [slot] at ht
    exact (Nat.not_lt_of_ge late) (reads.published observed ht e mem slot)

end VLean.K.Nested.View
