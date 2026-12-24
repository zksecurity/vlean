import Proof.K.Judgment.Binders.Rows
import Proof.K.Judgment.Application.Stores
import Proof.K.Judgment.Induction

/-! Interpretation of binder records and auxiliary unit requests with the
same decoders used by the simultaneous judgment induction. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Binders
open Swirl Core Core.Families Expressions
open Application (Store ExprRequest ReadsInst)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

def ReadsAbs (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {body args first depth result : F},
    ((11, [body, args, first, depth, result]), (1 : F)) ∈ events →
    Abs (readExpr d traces body) (Arrays.readArray d traces args) first.val depth.val
      (readExpr d traces result)

def ReadsLIMaxS (d : Decoders) (events : List Event) : Prop :=
  ∀ {u v result : F}, ((114, [u, v, result]), (1 : F)) ∈ events →
    LIMaxS (d.readLevel u) (d.readLevel v) (d.readLevel result)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {v : Variant} {Γ : Context}

private theorem readLam (store : Store key params pvs heights traces events d)
    {i tag x y z l f p a : F}
    (sent : ((3, [i, tag, x, y, z, l, f, p, a]), (1 : F)) ∈ events) (kind : tag = 5) :
    readExpr d traces i = .lam (readExpr d traces x) (readExpr d traces y) := by
  obtain ⟨row, eq, ht, hx, hy⟩ := store.read_ctor sent
  simpa [construct, ht, hx, hy, kind] using eq

private theorem readFVar (store : Store key params pvs heights traces events d)
    {i tag x y z l f p a : F}
    (sent : ((3, [i, tag, x, y, z, l, f, p, a]), (1 : F)) ∈ events) (kind : tag = 1) :
    readExpr d traces i = .fvar x.val (readExpr d traces y) := by
  obtain ⟨row, eq, ht, hx, hy⟩ := store.read_ctor sent
  simpa [construct, ht, hx, hy, kind] using eq

private theorem readSort (store : Store key params pvs heights traces events d)
    {i tag x y z l f p a : F}
    (sent : ((3, [i, tag, x, y, z, l, f, p, a]), (1 : F)) ∈ events) (kind : tag = 2) :
    readExpr d traces i = .sort (d.readLevel x) := by
  obtain ⟨row, eq, ht, hx, _⟩ := store.read_ctor sent
  simpa [construct, ht, hx, kind] using eq

private theorem fvb_le_depth (h : Active v params r events)
    (store : Store key params pvs heights traces events d) {s : BoundSite}
    (mem : s ∈ boundSites v) (sent : ExprRequest events r s.term) :
    (readExpr d traces (cell r.cur s.term)).fvb ≤ (cell r.cur v.depth).val := by
  have fvb := (store.batch.unit_attributes store.expressions store.agrees sent.fields).2.1
  have bound := (Arrays.entry_bounds store.batch store.expressions sent.fields).2
  have diff := h.boundSplit s mem
  let value := total params r (s.delta v)
  have diffBound : value.val < 2 ^ 28 := diff
  have eq : value = cell r.cur v.depth + cell r.cur (s.term+6) * (-1) := rfl
  have sum : cell r.cur (s.term+6) + value = cell r.cur v.depth := by grind
  have lift := congrArg Fin.val sum
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega : (cell r.cur (s.term+6)).val + value.val < 2013265921)] at lift
  omega

structure Opening (v : Variant) (d : Decoders) (traces : List (Option Trace)) (r : Frame) : Prop where
  shape : readExpr d traces (cell r.cur v.subject) =
    (if v.lam then Expr.lam else Expr.pi) (readExpr d traces (cell r.cur 1))
      (readExpr d traces (cell r.cur v.body))
  fresh : (readExpr d traces (cell r.cur v.subject)).fvb ≤ (cell r.cur v.depth).val
  args : Arrays.readArray d traces (cell r.cur v.args) =
    [.fvar (cell r.cur v.depth).val (readExpr d traces (cell r.cur 1))]
  opened : Inst (readExpr d traces (cell r.cur v.body))
    [.fvar (cell r.cur v.depth).val (readExpr d traces (cell r.cur 1))]
    0 (readExpr d traces (cell r.cur v.opened))
  closed : closedPair (readExpr d traces (cell r.cur v.subject))
    (readExpr d traces (cell r.cur Variant.result))

theorem opening (h : Active v params r events) (store : Store key params pvs heights traces events d)
    (inst : ReadsInst d traces events) : Opening v d traces r := by
  have subject : ExprRequest events r v.subject := h.recordAt (by cases v <;> decide)
  have result : ExprRequest events r Variant.result := h.recordAt (by cases v <;> decide)
  have x : ExprRequest events r v.fvar := h.recordAt (by cases v <;> decide)
  have xEq := readFVar store x.fields (h.column (rhs := k 1) (by cases v <;> decide))
  rw [h.column (col := v.fvar+2) (rhs := c v.depth) (by cases v <;> decide),
    h.column (col := v.fvar+3) (rhs := c 1) (by cases v <;> decide)] at xEq
  have nil := h.recordAt (bus := 5) (start := v.nil) (width := 7) (by cases v <;> decide)
  have args := h.recordAt (bus := 5) (start := v.args) (width := 7) (by cases v <;> decide)
  have single := store.singleton (by exact nil) (by exact args)
    (h.column (col := v.nil+1) (rhs := k 0) (by cases v <;> decide))
    (h.column (col := v.args+1) (rhs := k 1) (by cases v <;> decide))
    (h.column (col := v.args+2) (rhs := c v.nil) (by cases v <;> decide))
  have entry : cell r.cur (v.args+3) = cell r.cur v.fvar :=
    h.column (rhs := c v.fvar) (by cases v <;> decide)
  rw [entry, xEq] at single
  have unit : ((10, [cell r.cur v.body, cell r.cur v.args, 0, cell r.cur v.opened]), (1 : F)) ∈ events :=
    h.requestAt (gate := 0) (msg := [c v.body, c v.args, k 0, c v.opened])
      (by cases v <;> decide) h.live
  have plug := inst unit
  rw [single] at plug
  have domain : cell r.cur (v.subject+2) = cell r.cur 1 :=
    h.column (rhs := c 1) (by cases v <;> decide)
  have body : cell r.cur (v.subject+3) = cell r.cur v.body :=
    h.column (rhs := c v.body) (by cases v <;> decide)
  have kind : cell r.cur (v.subject+1) = (if v.lam then 5 else 6) :=
    h.column (rhs := k (if v.lam then 5 else 6))
    (by cases v <;> decide)
  have shape : readExpr d traces (cell r.cur v.subject) =
      (if v.lam then Expr.lam else Expr.pi) (readExpr d traces (cell r.cur 1))
        (readExpr d traces (cell r.cur v.body)) := by
    by_cases lam : v.lam = true
    · simp only [lam, ite_true] at kind ⊢
      rw [← domain, ← body]
      exact readLam store subject.fields kind
    · simp only [lam] at kind ⊢
      rw [← domain, ← body]
      exact store.pi subject.fields kind
  have subjectClosed := store.lbr subject
  have resultClosed := store.lbr result
  rw [h.column (col := v.subject+5) (rhs := k 0) (by cases v <;> decide)] at subjectClosed
  rw [h.column (col := Variant.result+5) (rhs := k 0) (by cases v <;> decide)] at resultClosed
  exact ⟨shape, fvb_le_depth h store (s := freshSite v) (by cases v <;> decide) subject,
    single, plug, subjectClosed, resultClosed⟩

theorem toSort (h : Active v params r events) (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events) (parent : (cell r.cur v.rank).val < 2 ^ 28)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur v.rank).val)
    {s : SortSite} (mem : s ∈ sortSites v) :
    readExpr d traces (cell r.cur s.input) = .sort (d.readLevel (cell r.cur s.level)) ∨
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur s.input)) (.sort (d.readLevel (cell r.cur s.level))) := by
  have sent : ExprRequest events r s.sort := h.recordAt (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map_of_mem mem)))
  have col {i : Nat} {rhs : Swirl.Expr} (he : Application.equalWhen 0 i rhs ∈ s.zeros) :
      cell r.cur i = total params r rhs :=
    h.column (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, mem, he⟩))
  have sort := readSort store sent.fields (col (rhs := k 2) (by simp [SortSite.zeros]))
  rw [col (i := s.sort+2) (rhs := c s.level) (by simp [SortSite.zeros])] at sort
  by_cases same : cell r.cur s.input = cell r.cur s.sort
  · exact .inl ((congrArg (readExpr d traces) same).trans sort)
  · obtain ⟨lt, p⟩ := h.ranked routing (s := s.child)
      (List.mem_append_right _ (List.mem_map_of_mem mem)) (h.sortGate mem same) (by change JudgmentRouting.IsJudgmentBus 20; decide) parent
    have red : Red Γ.1 Γ.2 (readExpr d traces (cell r.cur s.input)) (readExpr d traces (cell r.cur s.sort)) :=
      ih.red lt p
    exact .inr (sort ▸ red)

structure LambdaResult (v : Variant) (d : Decoders) (traces : List (Option Trace)) (r : Frame) : Prop where
  shape : readExpr d traces (cell r.cur Variant.result) =
    .pi (readExpr d traces (cell r.cur 1)) (readExpr d traces (cell r.cur 10))
  abstractBody : Abs (readExpr d traces (cell r.cur 19))
    [.fvar (cell r.cur v.depth).val (readExpr d traces (cell r.cur 1))]
    (cell r.cur v.depth).val 0 (readExpr d traces (cell r.cur 10))
  bound : (readExpr d traces (cell r.cur 10)).fvb ≤ (cell r.cur v.depth).val

theorem lambdaResult (h : Active v params r events) (lam : v.lam = true)
    (store : Store key params pvs heights traces events d) (abs : ReadsAbs d traces events)
    (data : Opening v d traces r) : LambdaResult v d traces r := by
  have result : ExprRequest events r Variant.result := h.recordAt (by cases v <;> decide)
  have rb : ExprRequest events r 10 := h.recordAt (by cases v <;> first | decide | contradiction)
  have shape := store.pi result.fields
    (h.column (rhs := k 6) (by cases v <;> first | decide | contradiction))
  rw [h.column (col := Variant.result+2) (rhs := c 1) (by cases v <;> first | decide | contradiction),
    h.column (col := Variant.result+3) (rhs := c 10) (by cases v <;> first | decide | contradiction)] at shape
  have unit : ((11, [cell r.cur 19, cell r.cur v.args, cell r.cur v.depth, 0, cell r.cur 10]),
      (1 : F)) ∈ events :=
    h.requestAt (gate := 0) (msg := [c 19, c v.args, c v.depth, k 0, c 10])
      (by cases v <;> first | decide | contradiction) h.live
  have close := abs unit
  rw [data.args] at close
  exact ⟨shape, close, fvb_le_depth h store (s := resultBodySite v)
    (by cases v <;> first | decide | contradiction) rb⟩

theorem piResult (h : Active v params r events) (pi : v.lam = false)
    (store : Store key params pvs heights traces events d) (imax : ReadsLIMaxS d events) :
    readExpr d traces (cell r.cur Variant.result) = .sort (d.readLevel (cell r.cur 74)) ∧
    LIMaxS (d.readLevel (cell r.cur (domainSort v).level))
      (d.readLevel (cell r.cur bodySort.level)) (d.readLevel (cell r.cur 74)) := by
  have result : ExprRequest events r Variant.result := h.recordAt (by cases v <;> decide)
  have shape := readSort store result.fields
    (h.column (rhs := k 2) (by cases v <;> first | decide | contradiction))
  rw [h.column (col := Variant.result+2) (rhs := c 74) (by cases v <;> first | decide | contradiction)] at shape
  have unit : ((114, [cell r.cur (domainSort v).level, cell r.cur bodySort.level, cell r.cur 74]),
      (1 : F)) ∈ events :=
    h.requestAt (gate := 0) (msg := [c (domainSort v).level, c bodySort.level, c 74])
      (by cases v <;> first | decide | contradiction) h.live
  exact ⟨shape, imax unit⟩

end VLean.K.Judgment.Binders
