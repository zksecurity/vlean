import Proof.K.Judgment.Grouped.Routing
import Proof.K.Judgment.Delta
import Proof.K.Judgment.Constants

/-! Store readings and the pinned binary primitive shared by the Red and
DefEq members of AIR 234. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl Core Core.Families Expressions
open Application (Store ExprRequest)
open LevelNorm (natural)
open Normal (Active record)
open Stuck (child)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- A nonzero class of a unit NatOp record is the class of the environment
at the slot of the record. `Shape.ReadsNatOp` is the converse: a nonzero
class of the environment is the class of the record. -/
def ReadsPrimitive (d : Decoders) (env : Environment) (events : List Event) : Prop :=
  ∀ {slot cls elim : F}, ((147, [slot, cls, elim]), (1 : F)) ∈ events → cls ≠ 0 →
    env.natOpClass (d.slot slot) = cls.val

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {m : LevelNorm.Member}

/-- The two range checks of `0 < cls` and `cls ≤ 14`. -/
theorem class_range {cls : F} (low : ((-1 : F) + cls).val < 2 ^ 28)
    (high : ((14 : F) + cls * (-1)).val < 2 ^ 28) : 0 < cls.val ∧ cls.val ≤ 14 := by
  have first : cls = ((-1 : F) + cls) + 1 := by grind
  have second : (14 : F) = ((14 : F) + cls * (-1)) + cls := by grind
  have lowVal := congrArg Fin.val first
  have highVal := congrArg Fin.val second
  rw [Fin.val_add] at lowVal highVal
  have one : (1 : F).val = 1 := rfl
  have fourteen : (14 : F).val = 14 := rfl
  rw [one] at lowVal
  rw [fourteen] at highVal
  omega

/-- The record at `node` is an application of two requested records. -/
theorem app_read (h : Active params events m r)
    (store : Store key params pvs heights traces events d) {node fn arg : Nat}
    (sent : record m.selector 3 node 9 ∈ m.reads)
    (shape : ∀ e ∈ app m.selector node fn arg, e ∈ m.zeros) :
    readExpr d traces (cell r.cur node) =
      .app (readExpr d traces (cell r.cur fn)) (readExpr d traces (cell r.cur arg)) := by
  have read := store.app (h.expr sent).fields
    (h.column (col := node+1) (rhs := k 4) (shape _ (by simp [app])))
  have function : cell r.cur (node+2) = cell r.cur fn :=
    h.column (rhs := c fn) (shape _ (by simp [app]))
  have argument : cell r.cur (node+3) = cell r.cur arg :=
    h.column (rhs := c arg) (shape _ (by simp [app]))
  rwa [function, argument] at read

/-- A NAT record reads as a literal. -/
theorem nat_read (store : Store key params pvs heights traces events d)
    {start : Nat} (sent : ExprRequest events r start) (tag : cell r.cur (start+1) = 9) :
    ∃ x : Primitive.Literal, readExpr d traces (cell r.cur start) = x.expr := by
  obtain ⟨row, same, kind, _, _⟩ := store.read_ctor sent.fields
  refine ⟨(d.readNat (cell r.cur start) (cell row 10)
    (Vector.ofFn fun i => cell row (102 + i.val))).val, ?_⟩
  simpa [construct, kind, tag] using same

/-- The operator of a primitive site is a binary primitive of the
environment at no universe levels. Its value and its type are published
at one rank strictly below the row, and instantiating the value at no
levels is the identity. -/
theorem primitive_value {site : PrimitiveSite} {parent : Nat}
    (h : Active params events m r) (store : Store key params pvs heights traces events d)
    (zeros : ∀ e ∈ site.zeros m.selector, e ∈ m.zeros)
    (reads : ∀ it ∈ site.reads m.selector, it ∈ m.reads)
    (splits : ∀ s ∈ site.splits m.selector parent, s ∈ m.splits)
    (own : natural m.selector parent ∈ m.splits)
    (types : Constants.checkDeclarationRanks key = true)
    (valuesAt : Delta.checkValueProviders key = true)
    (reader : d.readLevels = Arrays.readLevels traces)
    (classes : ReadsPrimitive d Γ.1 events)
    (inst : Constants.ReadsLInstS d traces events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur parent).val)
    (values : Delta.ReadsConstValue key params pvs traces events d Γ (cell r.cur parent).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ
      (cell r.cur parent).val) :
    ∃ p : Nat,
      readExpr d traces (cell r.cur site.op) = .const (d.slot (cell r.cur site.slot)) [] ∧
      0 < Γ.1.natOpClass (d.slot (cell r.cur site.slot)) ∧
      Γ.1.natOpClass (d.slot (cell r.cur site.slot)) ≤ 14 ∧
      Γ.1.constValue (d.slot (cell r.cur site.slot))
        (readExpr d traces (cell r.cur site.value)) p ∧
      Γ.1.constType (d.slot (cell r.cur site.slot)) 0
        (readExpr d traces (cell r.cur site.type)) p ∧
      LInstS (readExpr d traces (cell r.cur site.value)) []
        (readExpr d traces (cell r.cur site.value)) := by
  have head := Normal.const_read store
    (h.expr (start := site.op) (reads _ (by simp [PrimitiveSite.reads])))
    (h.column (rhs := k 3) (zeros _ (by simp [PrimitiveSite.zeros])))
  have slot : cell r.cur (site.op+2) = cell r.cur site.slot :=
    h.column (rhs := c site.slot) (zeros _ (by simp [PrimitiveSite.zeros]))
  have levels : ((6, [cell r.cur (site.op+3), cell r.cur site.nil, cell r.cur (site.nil+1),
      cell r.cur (site.nil+2), cell r.cur (site.nil+3), cell r.cur (site.nil+4)]),
      (1 : F)) ∈ events :=
    h.request (message := [c (site.op+3), c site.nil, c (site.nil+1), c (site.nil+2),
      c (site.nil+3), c (site.nil+4)]) (reads _ (by simp [PrimitiveSite.reads]))
  rw [show cell r.cur site.nil = 0 from
    h.poly (e := c site.nil) (zeros _ (by simp [PrimitiveSite.zeros]))] at levels
  have nil := Stuck.readLevelNil store reader levels
  rw [slot, nil] at head
  have natOp : ((147, [cell r.cur site.slot, cell r.cur site.cls, cell r.cur (site.cls+1)]),
      (1 : F)) ∈ events :=
    h.request (message := [c site.slot, c site.cls, c (site.cls+1)])
      (reads _ (by simp [PrimitiveSite.reads]))
  have low := h.bound (s := ⟨c m.selector, k (-1) +ₑ c site.cls, site.cls+2, site.cls+3⟩)
    (splits _ (by simp [PrimitiveSite.splits])) h.live
  have high := h.bound
    (s := ⟨c m.selector, k 14 +ₑ c site.cls *ₑ k (-1), site.cls+4, site.cls+5⟩)
    (splits _ (by simp [PrimitiveSite.splits])) h.live
  have range := class_range (cls := cell r.cur site.cls) low high
  have classEq := classes natOp (by
    intro zero
    rw [zero] at range
    exact absurd range.1 (by decide))
  have typeReq : ((24, [cell r.cur site.slot, 0, cell r.cur site.type,
      cell r.cur site.typeRank]), (1 : F)) ∈ events :=
    h.request (message := [c site.slot, k 0, c site.type, c site.typeRank])
      (reads _ (by simp [PrimitiveSite.reads]))
  have valueReq : ((25, [cell r.cur site.slot, cell r.cur site.value,
      cell r.cur site.valueRank]), (1 : F)) ∈ events :=
    h.request (message := [c site.slot, c site.value, c site.valueRank])
      (reads _ (by simp [PrimitiveSite.reads]))
  have sameRank : cell r.cur site.valueRank = cell r.cur site.typeRank :=
    h.column (rhs := c site.typeRank) (zeros _ (by simp [PrimitiveSite.zeros]))
  rw [sameRank] at valueReq
  have slotReq := h.record (bus := 7) (start := site.slot) (width := 24)
    (reads _ (by simp [PrimitiveSite.reads]))
  change ((7, cell r.cur site.slot :: L.cols r.cur (site.slot+1) 23), (1 : F)) ∈ events
    at slotReq
  obtain ⟨_, _, found⟩ := LiteralTyping.slotRow store.batch slotReq
  obtain ⟨bound, typeProvider⟩ := Constants.declaration_rank store.batch types typeReq
  have lt : (cell r.cur site.typeRank).val < (cell r.cur parent).val :=
    Stuck.smaller h own (gate := c m.selector) (rank := site.typeRank)
      (splits _ (by simp [PrimitiveSite.splits])) h.live bound
  have below : Point.Below key params pvs traces events (d.reading traces) Γ
      (cell r.cur site.typeRank).val :=
    ⟨fun smaller => ih.check (smaller.trans lt), fun smaller => ih.infer (smaller.trans lt),
      fun smaller => ih.red (smaller.trans lt), fun smaller => ih.defeq (smaller.trans lt)⟩
  have availableType := decl typeReq found typeProvider lt below
  have availableValue : Γ.1.constValue (d.slot (cell r.cur site.slot))
      (readExpr d traces (cell r.cur site.value)) (cell r.cur site.typeRank).val := by
    rcases Delta.value_provider store.batch valuesAt valueReq with
      ⟨zero, a, frame, out, src⟩ | ⟨a, frame, out, src⟩
    · rw [zero]
      exact values.imported (zero ▸ valueReq) found src
    · exact values.localDef valueReq found src lt below
  have instantiate : LInstS (readExpr d traces (cell r.cur site.value))
      (d.readLevels (cell r.cur (site.op+3))) (readExpr d traces (cell r.cur site.value)) :=
    inst (h.request (message := [c site.value, c (site.op+3), c site.value])
      (reads _ (by simp [PrimitiveSite.reads])))
  rw [nil] at instantiate
  exact ⟨_, head, by rw [classEq]; exact range.1, by rw [classEq]; exact range.2,
    availableValue, availableType, instantiate⟩

end VLean.K.Judgment.Grouped
