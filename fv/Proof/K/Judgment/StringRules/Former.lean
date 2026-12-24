import Proof.K.Judgment.StringRules.Constants
import Proof.K.Judgment.Projection.Tail
import Proof.K.Levels.Predicates

/-! The FormerPositive provider, AIR 183, `Rule::former_positive` of
`crates/vlean-circuit/src/rule.rs`. A request `[family, rank]` on bus 157
says that the stored type of the slot `family`, published at its own
universe arity below `rank`, is a telescope of Pi binders that ends in a
sort whose level is positive. The `red-iota-string` row asks for it when it
fires without a certificate. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StringRules
open Swirl Core Expressions
open Core.Families (Context)
open Application (Store ExprRequest)
open LevelNorm (Member Split on eq need natural)
open Normal (Active record)
open Stuck (child)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- Fields: the slot 1 with its universe count 3 and type 4, the binder
count 25, the level 28, the tail 35, the rank 44 and the rank of the
ConstType premise 49. The tail is the sort of the level. -/
def formerPositive : Member where
  air := 183
  selector := 0
  mult := 52
  grouped := false
  bus := 157
  message := [c 1, c 44]
  zeros := [eq 0 36 (k 2), eq 0 37 (c 28)]
  reads := [record 0 7 1 24, record 0 3 35 9, need 0 24 [c 1, c 3, c 4, c 49],
    need 0 105 [c 4, c 25, c 35], need 0 17 [c 28]]
  splits := [natural 0 44, child (c 0) 44 49]

def checkFormer (key : OracleCircuit) : Bool := Normal.checkBus key 157 [formerPositive]

#guard Generated.candidateCircuit.any checkFormer

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

/-- A stored record with tag 2 is the sort of its level. -/
theorem sort_read (store : Store key params pvs heights traces events d)
    {start : Nat} (sent : ExprRequest events r start) (tag : cell r.cur (start+1) = 2) :
    readExpr d traces (cell r.cur start) = .sort (d.readLevel (cell r.cur (start+2))) := by
  obtain ⟨row, same, kind, level, _⟩ := store.read_ctor sent.fields
  simpa [construct, kind, level, tag] using same

/-- The rank of a FormerPositive request is a 28-bit natural. -/
theorem formerRank (batch : Batch key params pvs heights traces events)
    (inventory : checkFormer key = true) {family rank : F}
    (sent : ((157, [family, rank]), (1 : F)) ∈ events) : rank.val < 2 ^ 28 := by
  obtain ⟨m, hm, r, h, payload⟩ := Normal.provider_of_request batch inventory (by decide) sent
  rw [List.mem_singleton] at hm
  subst hm
  simp only [formerPositive, List.map_cons, List.map_nil, total, List.cons.injEq,
    and_true] at payload
  obtain ⟨_, rfl⟩ := payload
  exact h.natBound (col := 44) (by decide)

/-- The meaning of a FormerPositive request at a rank within the limit. -/
theorem positive_of_request (inventory : checkFormer key = true)
    (store : Store key params pvs heights traces events d)
    (tails : Projection.ReadsPiTail d traces events)
    (levels : Levels.checkAir key = true)
    (predicates : Levels.Predicates.checkInventory key = true)
    (reader : d.readLevel = Levels.read traces)
    (ranks : Constants.checkDeclarationRanks key = true) {limit : Nat}
    (decl : Constants.ReadsConstType key params pvs traces events d Γ limit)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ limit)
    {family rank : F} (sent : ((157, [family, rank]), (1 : F)) ∈ events)
    (le : rank.val ≤ limit) :
    ∃ (ar p count : Nat) (ft : VLean.Expr) (u : Level),
      Γ.1.constType (d.slot family) ar ft p ∧ PiTail ft count (.sort u) ∧ Pos u := by
  obtain ⟨m, hm, r, h, payload⟩ :=
    Normal.provider_of_request store.batch inventory (by decide) sent
  rw [List.mem_singleton] at hm
  subst hm
  simp only [formerPositive, List.map_cons, List.map_nil, total, List.cons.injEq,
    and_true] at payload
  obtain ⟨rfl, rfl⟩ := payload
  let a := cell r.cur
  have typeSent : ((24, [a 1, a 3, a 4, a 49]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      h.request (bus := 24) (message := [c 1, c 3, c 4, c 49]) (by decide)
  have slot : ((7, a 1 :: L.cols r.cur 2 23), (1 : F)) ∈ events :=
    h.record (bus := 7) (start := 1) (width := 24) (by decide)
  obtain ⟨_, _, found⟩ := LiteralTyping.slotRow store.batch slot
  obtain ⟨bound, provider⟩ := Constants.declaration_rank store.batch ranks typeSent
  have lt : (a 49).val < (a 44).val :=
    Stuck.smaller h (gate := c 0) (parent := 44) (rank := 49) (by decide) (by decide) h.live bound
  have available := decl typeSent found provider (lt.trans_le le) (below_mono ih (lt.le.trans le))
  have tailSent : ((105, [a 4, a 25, a 35]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      h.request (bus := 105) (message := [c 4, c 25, c 35]) (by decide)
  have tail := tails tailSent
  have sort : readExpr d traces (a 35) = .sort (d.readLevel (a 37)) :=
    sort_read store (h.expr (start := 35) (by decide))
      (h.column (col := 36) (rhs := k 2) (by decide))
  rw [show a 37 = a 28 from h.column (rhs := c 28) (by decide)] at sort
  have posSent : ((17, [a 28]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      h.request (bus := 17) (message := [c 28]) (by decide)
  have pos := Levels.Predicates.pos_of_request store.batch levels predicates posSent
  rw [sort] at tail
  exact ⟨(a 3).val, (a 49).val, (a 25).val, readExpr d traces (a 4), d.readLevel (a 28),
    available, tail, by rw [reader]; exact pos⟩

end VLean.K.Judgment.StringRules
