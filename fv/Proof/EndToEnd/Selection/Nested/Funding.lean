import Proof.EndToEnd.Selection.Nested.PinTypes
import Proof.K.Nested.View.Literal

/-! The two literal providers of the nested view. A slot lookup on a literal
row gives the axiom set. The matched type provider fixes the arity and type
of the very same slot, including for the type itself and the Nat constructors. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Swirl K K.Nested.View
open K.Judgment.Normal (Active record)
open K.LevelNorm (need)
open K.History (Layout)
open K.ExportCore (paramDigest rowDigest)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local notation "p" => Swirl.Expr.param
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {b : History.Batch key params log}
  {m : LevelNorm.Member} {r : Frame} {first id block : F}

private theorem pin_funded (layout : Layout key) (live : Active params b.events m r)
    {slot ty rank top lo set start : Nat} {arity : F}
    (own : record m.selector 7 slot 24 ∈ m.reads)
    (addr : need m.selector 28 (c slot :: (List.range 8).map (fun i => p (start + 2*i))) ∈ m.reads)
    (tp : need m.selector 24 [c slot, k arity, c ty, c rank] ∈ m.reads)
    (gap : splitAt m.selector ((k (-1) +ₑ c top) +ₑ (c rank *ₑ k (-1))) lo ∈ m.splits)
    (read : pinSet m.selector slot set ∈ m.reads)
    (empty : (emptySet m.selector set).all m.zeros.contains = true) :
    Funded params b.events (cell r.cur top) start arity.val := by
  have sent := live.request tp
  simp only [List.map_cons, List.map_nil, total] at sent
  obtain ⟨bound,matched⟩ :=
    Judgment.Constants.declaration_rank b.evaluated layout.judgments.iota.ranks sent
  obtain ⟨kind,v,hv,ax,last,tail,decl,_⟩ :=
    Slot.type_of_provider b.evaluated layout.judgments.declarations.types matched
  have atSlot := live.record own
  obtain ⟨_,balance,boundary⟩ := b.evaluated.balance
  have same := Stores.lookup_agree b.evaluated.decoded b.evaluated.stores
    b.evaluated.evaluation balance boundary (by decide) atSlot decl
  have field : cell r.cur (slot + 6) = ax := by
    simp only [List.range'_succ, List.map_cons, List.cons.injEq] at same
    exact same.2.2.2.2.2.1
  have digest : rowDigest r (set + 2) = paramDigest params 352 :=
    AxiomSets.equalWords_sound (params := params) (gate := c m.selector) live.live
      fun poly h => live.zero (List.contains_iff_mem.mp (List.all_eq_true.mp empty poly h))
  refine ⟨_,_,_,_,_,_,_,_,_,_,cell r.cur set,cell r.cur (set+1),decl,rfl,
    live.request addr,sent,earlier live gap bound,?_⟩
  rw [← field,← digest]
  exact live.request (bus := 34) (message := c (slot+6) :: (List.range' set 10).map c) read


theorem nat_funded (layout : Layout key) (checked : checkInventory key = true)
    (sent : ((248,[block, first, 0, id]), (1:F)) ∈ b.events) :
    Funded params b.events first 528 0 := by
  obtain ⟨row,among,r,live,msg⟩ :=
    viewProvider b.evaluated checked (rows := bus248) (by simp [buses]) (by decide) sent
  simp only [bus248,List.mem_cons,List.not_mem_nil,or_false] at among
  rcases among with rfl | rfl
  · have eq : cell r.cur 114 = first := (List.cons.inj (List.cons.inj msg).2).1
    have same : cell r.cur 192 = cell r.cur 114 :=
      live.column (col := 192) (rhs := c 114) (by decide)
    rw [← eq,← same]
    exact pin_funded layout live (slot := 90) (ty := 165) (rank := 197)
      (top := 192) (lo := 198) (set := 206) (start := 528) (arity := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have no : (1:F) = 0 := (List.cons.inj (List.cons.inj (List.cons.inj msg).2).2).1
    contradiction

set_option maxHeartbeats 1500000 in
theorem string_funded (layout : Layout key) (checked : checkInventory key = true)
    (sent : ((248,[block, first, 1, id]), (1:F)) ∈ b.events) :
    ∀ x ∈ ([(688,0),(560,0),(592,0),(720,0),(816,1),(848,1),(784,0)] : List (Nat × Nat)),
      Funded params b.events first x.1 x.2 := by
  obtain ⟨row,among,r,live,msg⟩ :=
    viewProvider b.evaluated checked (rows := bus248) (by simp [buses]) (by decide) sent
  simp only [bus248,List.mem_cons,List.not_mem_nil,or_false] at among
  rcases among with rfl | rfl
  · have no : (0:F) = 1 := (List.cons.inj (List.cons.inj (List.cons.inj msg).2).2).1
    contradiction
  have eq : cell r.cur 138 = first := (List.cons.inj (List.cons.inj msg).2).1
  have same : cell r.cur 288 = cell r.cur 138 :=
    live.column (col := 288) (rhs := c 138) (by decide)
  rw [← eq,← same]
  intro x mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pin_funded layout live (slot := 90) (ty := 261) (rank := 293)
      (top := 288) (lo := 294) (set := 314) (start := 688) (arity := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pin_funded layout live (slot := 213) (ty := 279) (rank := 296)
      (top := 288) (lo := 297) (set := 324) (start := 560) (arity := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pin_funded layout live (slot := 189) (ty := 270) (rank := 299)
      (top := 288) (lo := 300) (set := 334) (start := 592) (arity := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pin_funded layout live (slot := 237) (ty := 240) (rank := 302)
      (top := 288) (lo := 303) (set := 344) (start := 720) (arity := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pin_funded layout live (slot := 165) (ty := 168) (rank := 305)
      (top := 288) (lo := 306) (set := 354) (start := 816) (arity := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pin_funded layout live (slot := 141) (ty := 144) (rank := 308)
      (top := 288) (lo := 309) (set := 364) (start := 848) (arity := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pin_funded layout live (slot := 114) (ty := 117) (rank := 311)
      (top := 288) (lo := 312) (set := 374) (start := 784) (arity := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.nat_funded
#print axioms VLean.EndToEnd.Selection.Nested.string_funded
