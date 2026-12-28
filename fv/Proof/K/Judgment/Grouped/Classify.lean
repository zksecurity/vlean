import Proof.K.Judgment.Grouped.Gadgets

/-! `Rule::primitive` and `Rule::subject_primitive` compute the class of
`primitiveClass`. The binary output holds exactly for a pinned binary
primitive applied to two arguments, and the unary output exactly for
`Nat.succ` applied to one. Both directions use the unit NatOp record that
the row requests. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl Core Core.Families Expressions
open Application (Store ExprRequest)
open Normal (Active)
open Stuck (complement)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The two outputs of a classification of `e`. -/
structure Classified (env : Environment) (e : VLean.Expr) (binary unary : F) : Prop where
  binary : binary = if primitiveClass env e ≠ 0 ∧ primitiveClass env e ≠ 15 then 1 else 0
  unary : unary = if primitiveClass env e = 15 then 1 else 0

theorem Classified.none {env : Environment} {e : VLean.Expr}
    (zero : primitiveClass env e = 0) : Classified env e 0 0 :=
  ⟨by simp [zero], by simp [zero]⟩

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {m : LevelNorm.Member}

private theorem binary_out (nil none succ : Prop) [Decidable nil] [Decidable none]
    [Decidable succ] (apart : none → succ → False) :
    (if nil then (1 : F) else 0) *
        ((1 + (if none then (1 : F) else 0) * (-1)) + (if succ then (1 : F) else 0) * (-1)) =
      if nil ∧ ¬none ∧ ¬succ then 1 else 0 := by
  by_cases a : nil <;> by_cases b : none <;> by_cases e : succ <;>
    simp only [a, b, e, ite_true, ite_false, and_self, and_true, and_false, not_true_eq_false,
      not_false_eq_true] <;>
    first | decide | exact (apart b e).elim

private theorem unary_out (nil succ : Prop) [Decidable nil] [Decidable succ] :
    (if nil then (1 : F) else 0) * (if succ then (1 : F) else 0) =
      if nil ∧ succ then 1 else 0 := by
  by_cases a : nil <;> by_cases e : succ <;>
    simp only [a, e, ite_true, ite_false, and_self, and_true, and_false] <;> decide

/-- The outputs of a classification site, given what its two function
tests say about the function `fn` of the subject. -/
theorem ClassSite.classified {site : ClassSite} (h : Active params events m r)
    (store : Store key params pvs heights traces events d)
    (reader : d.readLevels = Arrays.readLevels traces)
    (classes : ReadsPrimitive d Γ.1 events) (natOp : Shape.ReadsNatOp d Γ.1 events)
    (zeros : ∀ e ∈ site.zeros m.selector, e ∈ m.zeros)
    (reads : ∀ it ∈ site.reads m.selector, it ∈ m.reads)
    {fn : VLean.Expr} (x : VLean.Expr)
    (isApp : cell r.cur site.applied = 1 →
      fn = .app (readExpr d traces (cell r.cur site.fx))
        (readExpr d traces (cell r.cur (site.fx+1))))
    (notApp : cell r.cur site.applied = 0 → ∀ g y, fn ≠ .app g y)
    (isConst : cell r.cur site.constant = 1 →
      fn = .const (d.slot (cell r.cur site.fx)) (d.readLevels (cell r.cur (site.fx+1))))
    (notConst : cell r.cur site.constant = 0 → ∀ slot us, fn ≠ .const slot us)
    (constBit : cell r.cur site.constant = 1 ∨ cell r.cur site.constant = 0) :
    Classified Γ.1 (.app fn x) (cell r.cur site.binaryOut) (cell r.cur site.unaryOut) := by
  have binary := prod_eq h (x := c site.applied) (y := c site.opInd) (out := site.binary)
    (zeros _ (by simp [ClassSite.zeros]))
  have slotB := prod_eq h (x := c site.binary) (y := c (site.op+1)) (out := site.slotB)
    (zeros _ (by simp [ClassSite.zeros]))
  have slotC := prod_eq h (x := c site.constant) (y := c site.fx) (out := site.slotC)
    (zeros _ (by simp [ClassSite.zeros]))
  have levelsB := prod_eq h (x := c site.binary) (y := c (site.op+2)) (out := site.levelsB)
    (zeros _ (by simp [ClassSite.zeros]))
  have levelsC := prod_eq h (x := c site.constant) (y := c (site.fx+1)) (out := site.levelsC)
    (zeros _ (by simp [ClassSite.zeros]))
  have binaryNil := prod_eq h (x := c site.binary) (y := c site.nilInd) (out := site.binaryNil)
    (zeros _ (by simp [ClassSite.zeros]))
  have binaryOut := prod_eq h (x := c site.binaryNil)
    (y := (k 1 +ₑ c site.noneInd *ₑ k (-1)) +ₑ c site.succInd *ₑ k (-1))
    (out := site.binaryOut) (zeros _ (by simp [ClassSite.zeros]))
  have constNil := prod_eq h (x := c site.constant) (y := c site.nilInd) (out := site.constNil)
    (zeros _ (by simp [ClassSite.zeros]))
  have unaryOut := prod_eq h (x := c site.constNil) (y := c site.succInd) (out := site.unaryOut)
    (zeros _ (by simp [ClassSite.zeros]))
  simp only [total] at binary slotB slotC levelsB levelsC binaryNil binaryOut constNil unaryOut
  obtain ⟨appliedFlag, appliedBit⟩ := Stuck.bit h (col := site.applied)
    (zeros _ (by simp [ClassSite.zeros]))
  have candidate : cell r.cur site.constant + cell r.cur site.binary = 1 →
      ((6, [cell r.cur site.levelsB + cell r.cur site.levelsC, cell r.cur site.array,
        cell r.cur (site.array+1), cell r.cur (site.array+2), cell r.cur (site.array+3),
        cell r.cur (site.array+4)]), (1 : F)) ∈ events ∧
      ((147, [cell r.cur site.slotB + cell r.cur site.slotC, cell r.cur site.cls,
        cell r.cur (site.cls+1)]), (1 : F)) ∈ events ∧
      cell r.cur site.nilInd = (if cell r.cur site.array = 0 then 1 else 0) ∧
      cell r.cur site.noneInd = (if cell r.cur site.cls = 0 then 1 else 0) ∧
      cell r.cur site.succInd = (if cell r.cur site.cls = 15 then 1 else 0) := by
    intro on
    have enabled : total params r site.candidate = 1 := on
    refine ⟨Stuck.gated_request h (gate := site.candidate) (bus := 6)
        (msg := [c site.levelsB +ₑ c site.levelsC, c site.array, c (site.array+1),
          c (site.array+2), c (site.array+3), c (site.array+4)])
        (reads _ (by simp [ClassSite.reads])) enabled,
      Stuck.gated_request h (gate := site.candidate) (bus := 147)
        (msg := [c site.slotB +ₑ c site.slotC, c site.cls, c (site.cls+1)])
        (reads _ (by simp [ClassSite.reads])) enabled, ?_, ?_, ?_⟩
    · exact gated_test h (value := c site.array) (fun e mem => zeros e (by
        simp only [ClassSite.zeros, List.mem_cons, List.mem_append]; tauto)) enabled
    · exact gated_test h (value := c site.cls) (fun e mem => zeros e (by
        simp only [ClassSite.zeros, List.mem_cons, List.mem_append]; tauto)) enabled
    · have test := gated_test h (value := k (-15) +ₑ c site.cls) (fun e mem => zeros e (by
        simp only [ClassSite.zeros, List.mem_cons, List.mem_append]; tauto)) enabled
      simpa only [total, shifted_zero] using test
  have apart : cell r.cur site.cls = 0 → cell r.cur site.cls = 15 → False :=
    fun zero fifteen => absurd (zero.symm.trans fifteen) (by decide)
  cases appliedFlag with
  | true =>
    have applied : cell r.cur site.applied = 1 := appliedBit
    have shape := isApp applied
    have constant : cell r.cur site.constant = 0 := by
      rcases constBit with one | zero
      · have bad := isConst one
        rw [shape] at bad
        cases bad
      · exact zero
    have opReq : ((3, [cell r.cur site.fx, cell r.cur site.op, cell r.cur (site.op+1),
        cell r.cur (site.op+2), cell r.cur (site.op+3), cell r.cur (site.op+4),
        cell r.cur (site.op+5), cell r.cur (site.op+6), cell r.cur (site.op+7)]),
        (1 : F)) ∈ events :=
      Stuck.gated_request h (gate := c site.applied) (bus := 3)
        (msg := [c site.fx, c site.op, c (site.op+1), c (site.op+2), c (site.op+3),
          c (site.op+4), c (site.op+5), c (site.op+6), c (site.op+7)])
        (reads _ (by simp [ClassSite.reads])) applied
    have opInd := gated_test h (gate := c site.applied) (value := k (-3) +ₑ c site.op)
      (fun e mem => zeros e (by
        simp only [ClassSite.zeros, List.mem_cons, List.mem_append]; tauto)) applied
    simp only [total, shifted_zero] at opInd
    have unary : cell r.cur site.unaryOut = 0 := by
      rw [unaryOut, constNil, constant]
      grind
    subst shape
    by_cases kind : cell r.cur site.op = 3
    · have opRead := const_record store opReq kind
      rw [ite_eq_left kind] at opInd
      have bin : cell r.cur site.binary = 1 := by
        rw [binary, applied, opInd]
        decide
      obtain ⟨arrayReq, natOpReq, nilInd, noneInd, succInd⟩ := candidate (by
        rw [constant, bin]
        decide)
      have levelsId : cell r.cur site.levelsB + cell r.cur site.levelsC =
          cell r.cur (site.op+2) := by
        rw [levelsB, levelsC, bin, constant]
        grind
      have slotId : cell r.cur site.slotB + cell r.cur site.slotC = cell r.cur (site.op+1) := by
        rw [slotB, slotC, bin, constant]
        grind
      rw [levelsId] at arrayReq
      rw [slotId] at natOpReq
      have nilIff := levels_nil_iff store reader arrayReq
      have classEq := class_eq classes natOp natOpReq
      have out : cell r.cur site.binaryOut =
          if cell r.cur site.array = 0 ∧ ¬cell r.cur site.cls = 0 ∧
            ¬cell r.cur site.cls = 15 then 1 else 0 := by
        rw [binaryOut, binaryNil, bin, nilInd, noneInd, succInd, Fin.one_mul]
        exact binary_out _ _ _ apart
      refine ⟨?_, ?_⟩
      · rw [opRead, primitiveClass_binary, classEq, out]
        by_cases nil : cell r.cur site.array = 0
        · rw [ite_eq_left (nilIff.mpr nil)]
          by_cases fifteen : cell r.cur site.cls = 15
          · simp [nil, fifteen]
          · have notFifteen : (cell r.cur site.cls).val ≠ 15 :=
              fun e => fifteen ((val_fifteen_iff _).mp e)
            simp [nil, fifteen, notFifteen]
        · have notNil : ¬d.readLevels (cell r.cur (site.op+2)) = [] :=
            fun e => nil (nilIff.mp e)
          simp [nil, notNil]
      · rw [opRead, primitiveClass_binary, classEq, unary]
        by_cases nil : d.readLevels (cell r.cur (site.op+2)) = []
        · by_cases fifteen : (cell r.cur site.cls).val = 15 <;> simp [nil, fifteen]
        · simp [nil]
    · rw [ite_eq_right kind] at opInd
      have bin : cell r.cur site.binary = 0 := by
        rw [binary, opInd]
        grind
      have out : cell r.cur site.binaryOut = 0 := by
        rw [binaryOut, binaryNil, bin]
        grind
      have zero := primitiveClass_app_other Γ.1 (readExpr d traces (cell r.cur site.fx))
        (readExpr d traces (cell r.cur (site.fx+1))) x (not_const_read store opReq kind)
      rw [out, unary]
      exact .none zero
  | false =>
    have applied : cell r.cur site.applied = 0 := appliedBit
    have bin : cell r.cur site.binary = 0 := by
      rw [binary, applied]
      grind
    have out : cell r.cur site.binaryOut = 0 := by
      rw [binaryOut, binaryNil, bin]
      grind
    rcases constBit with one | zero
    · have shape := isConst one
      obtain ⟨arrayReq, natOpReq, nilInd, noneInd, succInd⟩ := candidate (by
        rw [one, bin]
        decide)
      have levelsId : cell r.cur site.levelsB + cell r.cur site.levelsC =
          cell r.cur (site.fx+1) := by
        rw [levelsB, levelsC, bin, one]
        grind
      have slotId : cell r.cur site.slotB + cell r.cur site.slotC = cell r.cur site.fx := by
        rw [slotB, slotC, bin, one]
        grind
      rw [levelsId] at arrayReq
      rw [slotId] at natOpReq
      have nilIff := levels_nil_iff store reader arrayReq
      have classEq := class_eq classes natOp natOpReq
      have unary : cell r.cur site.unaryOut =
          if cell r.cur site.array = 0 ∧ cell r.cur site.cls = 15 then 1 else 0 := by
        rw [unaryOut, constNil, one, nilInd, succInd, Fin.one_mul]
        exact unary_out _ _
      subst shape
      refine ⟨?_, ?_⟩
      · rw [primitiveClass_unary, classEq, out]
        by_cases nil : d.readLevels (cell r.cur (site.fx+1)) = []
        · by_cases fifteen : (cell r.cur site.cls).val = 15 <;> simp [nil, fifteen]
        · simp [nil]
      · rw [primitiveClass_unary, classEq, unary]
        by_cases nil : cell r.cur site.array = 0
        · rw [ite_eq_left (nilIff.mpr nil)]
          by_cases fifteen : cell r.cur site.cls = 15
          · simp [nil, fifteen]
          · have notFifteen : (cell r.cur site.cls).val ≠ 15 :=
              fun e => fifteen ((val_fifteen_iff _).mp e)
            simp [nil, fifteen, notFifteen]
        · have notNil : ¬d.readLevels (cell r.cur (site.fx+1)) = [] :=
            fun e => nil (nilIff.mp e)
          simp [nil, notNil]
    · have unary : cell r.cur site.unaryOut = 0 := by
        rw [unaryOut, constNil, zero]
        grind
      rw [out, unary]
      exact .none (primitiveClass_other Γ.1 fn x (notApp applied) (notConst zero))

/-- With neither function test set, neither output is set. -/
theorem ClassSite.off {site : ClassSite} (h : Active params events m r)
    (zeros : ∀ e ∈ site.zeros m.selector, e ∈ m.zeros)
    (applied : cell r.cur site.applied = 0) (constant : cell r.cur site.constant = 0) :
    cell r.cur site.binaryOut = 0 ∧ cell r.cur site.unaryOut = 0 := by
  have binary := prod_eq h (x := c site.applied) (y := c site.opInd) (out := site.binary)
    (zeros _ (by simp [ClassSite.zeros]))
  have binaryNil := prod_eq h (x := c site.binary) (y := c site.nilInd) (out := site.binaryNil)
    (zeros _ (by simp [ClassSite.zeros]))
  have binaryOut := prod_eq h (x := c site.binaryNil)
    (y := (k 1 +ₑ c site.noneInd *ₑ k (-1)) +ₑ c site.succInd *ₑ k (-1))
    (out := site.binaryOut) (zeros _ (by simp [ClassSite.zeros]))
  have constNil := prod_eq h (x := c site.constant) (y := c site.nilInd) (out := site.constNil)
    (zeros _ (by simp [ClassSite.zeros]))
  have unaryOut := prod_eq h (x := c site.constNil) (y := c site.succInd) (out := site.unaryOut)
    (zeros _ (by simp [ClassSite.zeros]))
  simp only [total] at binary binaryNil binaryOut constNil unaryOut
  constructor
  · rw [binaryOut, binaryNil, binary, applied]
    grind
  · rw [unaryOut, constNil, constant]
    grind

/-- `Rule::primitive` under the selector classifies an application of the
function record. -/
theorem TopSite.classified {site : TopSite} (h : Active params events m r)
    (store : Store key params pvs heights traces events d)
    (reader : d.readLevels = Arrays.readLevels traces)
    (classes : ReadsPrimitive d Γ.1 events) (natOp : Shape.ReadsNatOp d Γ.1 events)
    (zeros : ∀ e ∈ site.zeros m.selector, e ∈ m.zeros)
    (reads : ∀ it ∈ site.reads m.selector, it ∈ m.reads) (x : VLean.Expr) :
    Classified Γ.1 (.app (readExpr d traces (cell r.cur site.fn)) x)
      (cell r.cur site.inner.binaryOut) (cell r.cur site.inner.unaryOut) := by
  have record := h.expr (start := site.fn) (reads _ (by simp [TopSite.reads]))
  have appTag := h.tag (col := site.fn+1) (bit := site.ind) (inverse := site.ind+1) (tag := 4)
    (fun e mem => zeros e (by simp only [TopSite.zeros, List.mem_append]; tauto))
  have constTag := h.tag (col := site.fn+1) (bit := site.ind+3) (inverse := site.ind+4)
    (tag := 3) (fun e mem => zeros e (by simp only [TopSite.zeros, List.mem_append]; tauto))
  have applied : cell r.cur site.ind = cell r.cur (site.ind+2) :=
    h.column (rhs := c (site.ind+2)) (zeros _ (by simp [TopSite.zeros]))
  have constant : cell r.cur (site.ind+3) = cell r.cur (site.ind+5) :=
    h.column (rhs := c (site.ind+5)) (zeros _ (by simp [TopSite.zeros]))
  refine ClassSite.classified (site := site.inner) h store reader classes natOp
    (fun e mem => zeros e (by simp only [TopSite.zeros, List.mem_append]; tauto))
    (fun it mem => reads it (List.mem_cons_of_mem _ mem)) x ?_ ?_ ?_ ?_ ?_
  · intro on
    have kind : cell r.cur (site.fn+1) = 4 := by
      by_contra different
      have off := appTag.2 different
      rw [applied] at off
      exact absurd (on.symm.trans off) (by decide)
    exact store.app record.fields kind
  · intro off
    have kind : cell r.cur (site.fn+1) ≠ 4 := by
      intro same
      have on := appTag.1 same
      rw [applied] at on
      exact absurd (on.symm.trans off) (by decide)
    exact not_app_read store record.fields kind
  · intro on
    have kind : cell r.cur (site.fn+1) = 3 := by
      by_contra different
      have off := constTag.2 different
      rw [constant] at off
      exact absurd (on.symm.trans off) (by decide)
    exact const_record store record.fields kind
  · intro off
    have kind : cell r.cur (site.fn+1) ≠ 3 := by
      intro same
      have on := constTag.1 same
      rw [constant] at on
      exact absurd (on.symm.trans off) (by decide)
    exact not_const_read store record.fields kind
  · by_cases kind : cell r.cur (site.fn+1) = 3
    · exact .inl (constant ▸ constTag.1 kind)
    · exact .inr (constant ▸ constTag.2 kind)

/-- `Rule::subject_primitive` classifies the subject record. -/
theorem SubjectSite.classified {site : SubjectSite} (h : Active params events m r)
    (store : Store key params pvs heights traces events d)
    (reader : d.readLevels = Arrays.readLevels traces)
    (classes : ReadsPrimitive d Γ.1 events) (natOp : Shape.ReadsNatOp d Γ.1 events)
    (zeros : ∀ e ∈ site.zeros m.selector, e ∈ m.zeros)
    (reads : ∀ it ∈ site.reads m.selector, it ∈ m.reads) :
    Classified Γ.1 (readExpr d traces (cell r.cur site.node))
      (cell r.cur site.inner.binaryOut) (cell r.cur site.inner.unaryOut) := by
  have record := h.expr (start := site.node) (reads _ (by simp [SubjectSite.reads]))
  have nodeTag := h.tag (col := site.node+1) (bit := site.ind) (inverse := site.ind+1)
    (tag := 4) (fun e mem => zeros e (by simp only [SubjectSite.zeros, List.mem_append]; tauto))
  have gateEq : cell r.cur site.ind = cell r.cur site.gate :=
    h.column (rhs := c site.gate) (zeros _ (by simp [SubjectSite.zeros]))
  have applied := prod_eq h (x := c site.gate) (y := c (site.ind+11)) (out := site.ind+13)
    (zeros _ (by simp [SubjectSite.zeros]))
  have constant := prod_eq h (x := c site.gate) (y := c (site.ind+14)) (out := site.ind+16)
    (zeros _ (by simp [SubjectSite.zeros]))
  simp only [total] at applied constant
  have inner : ∀ e ∈ site.inner.zeros m.selector, e ∈ m.zeros :=
    fun e mem => zeros e (by simp only [SubjectSite.zeros, List.mem_append]; tauto)
  by_cases kind : cell r.cur (site.node+1) = 4
  · have gate : cell r.cur site.gate = 1 := gateEq ▸ nodeTag.1 kind
    have shape := store.app record.fields kind
    have fnReq : ((3, [cell r.cur (site.node+2), cell r.cur (site.ind+3),
        cell r.cur (site.ind+4), cell r.cur (site.ind+5), cell r.cur (site.ind+6),
        cell r.cur (site.ind+7), cell r.cur (site.ind+8), cell r.cur (site.ind+9),
        cell r.cur (site.ind+10)]), (1 : F)) ∈ events :=
      Stuck.gated_request h (gate := c site.gate) (bus := 3)
        (msg := [c (site.node+2), c (site.ind+3), c (site.ind+4), c (site.ind+5),
          c (site.ind+6), c (site.ind+7), c (site.ind+8), c (site.ind+9), c (site.ind+10)])
        (reads _ (by simp [SubjectSite.reads])) gate
    have appInd := gated_test h (gate := c site.gate) (value := k (-4) +ₑ c (site.ind+3))
      (bit := site.ind+11) (prod := site.prod)
      (fun e mem => zeros e (by simp only [SubjectSite.zeros, List.mem_append]; tauto)) gate
    have constInd := gated_test h (gate := c site.gate) (value := k (-3) +ₑ c (site.ind+3))
      (bit := site.ind+14) (prod := site.prod+2)
      (fun e mem => zeros e (by simp only [SubjectSite.zeros, List.mem_append]; tauto)) gate
    simp only [total, shifted_zero] at appInd constInd
    rw [gate, Fin.one_mul] at applied constant
    rw [shape]
    refine ClassSite.classified (site := site.inner) h store reader classes natOp inner
      (fun it mem => reads it (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))) _
      ?_ ?_ ?_ ?_ ?_
    · intro on
      have function : cell r.cur (site.ind+3) = 4 := by
        by_contra different
        rw [ite_eq_right different] at appInd
        exact absurd (on.symm.trans (applied.trans appInd)) (by decide)
      exact store.app fnReq function
    · intro off
      have function : cell r.cur (site.ind+3) ≠ 4 := by
        intro same
        rw [ite_eq_left same] at appInd
        exact absurd ((applied.trans appInd).symm.trans off) (by decide)
      exact not_app_read store fnReq function
    · intro on
      have function : cell r.cur (site.ind+3) = 3 := by
        by_contra different
        rw [ite_eq_right different] at constInd
        exact absurd (on.symm.trans (constant.trans constInd)) (by decide)
      exact const_record store fnReq function
    · intro off
      have function : cell r.cur (site.ind+3) ≠ 3 := by
        intro same
        rw [ite_eq_left same] at constInd
        exact absurd ((constant.trans constInd).symm.trans off) (by decide)
      exact not_const_read store fnReq function
    · by_cases function : cell r.cur (site.ind+3) = 3
      · rw [ite_eq_left function] at constInd
        exact .inl (constant.trans constInd)
      · rw [ite_eq_right function] at constInd
        exact .inr (constant.trans constInd)
  · have gate : cell r.cur site.gate = 0 := gateEq ▸ nodeTag.2 kind
    rw [gate, Fin.zero_mul] at applied constant
    obtain ⟨binary, unary⟩ := ClassSite.off (site := site.inner) h inner applied constant
    rw [binary, unary]
    exact .none (primitiveClass_not_app Γ.1 _ (not_app_read store record.fields kind))

/-- A classified subject of class zero enables its Normal premise. -/
theorem Classified.unclassified {env : Environment} {e : VLean.Expr} {binary unary : F}
    (h : Classified env e binary unary) (zero : primitiveClass env e = 0) :
    (1 + binary * (-1)) + unary * (-1) = 1 := by
  rw [h.binary, h.unary, zero]
  decide

/-- A subject of nonzero class has one of the two outputs. -/
theorem Classified.primitive {env : Environment} {e : VLean.Expr} {binary unary : F}
    (_ : Classified env e binary unary) (nonzero : primitiveClass env e ≠ 0) :
    (primitiveClass env e ≠ 0 ∧ primitiveClass env e ≠ 15) ∨ primitiveClass env e = 15 := by
  by_cases fifteen : primitiveClass env e = 15
  · exact .inr fifteen
  · exact .inl ⟨nonzero, fifteen⟩

end VLean.K.Judgment.Grouped
