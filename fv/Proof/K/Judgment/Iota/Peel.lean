import Proof.K.Judgment.Iota.Pairs

/-! The three PeelArgs providers, AIRs 192, 193 and 194, from
`Rule::peel_args` in `crates/vlean-circuit/src/rule/constructor.rs`.

The rows extend the argument array at the end and the Core relation
recurses on the head. The mode in the message selects the certificate of
an argument: none in mode 0, and in mode 1 a Check premise with a DefEq
premise between the checked type and the binder's domain, which is
waived when their cells agree. Every premise has a smaller rank. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Iota
open Swirl Core Core.Families Expressions
open Application (Store)
open LevelNorm (on eq need natural)
open Normal (Active record tagTests)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- `peel-start`. Fields args 1, mode 8, type 11, rank 20. The array is
empty and the mode is a bit. -/
private def peelStart : LevelNorm.Member where
  air := 192
  selector := 0
  mult := 25
  grouped := false
  bus := 161
  message := [c 8, c 11, c 1, c 11, c 20]
  zeros := [on 0 (c 2)]
  reads := [record 0 5 1 7]
  splits := [natural 0 20]

/-- `peel-step`. Fields domain 1, args 10, single 17, body 24, prior out
33, out 42, prior args 51, type 58, argument 67, rank 76, prior rank 81.
The prior output is the pi of the domain and the body, and the output
instantiates the body with the argument. -/
private def peelStep : LevelNorm.Member where
  air := 193
  selector := 0
  mult := 84
  grouped := false
  bus := 161
  message := [k 0, c 58, c 10, c 42, c 76]
  zeros := [eq 0 11 (k 1), eq 0 12 (c 51), eq 0 13 (c 67), eq 0 34 (k 6), eq 0 35 (c 1),
    eq 0 36 (c 24), eq 0 21 (k 1), eq 0 20 (c 67)]
  reads := [record 0 5 10 7, record 0 5 17 7, record 0 3 33 9,
    need 0 161 [k 0, c 58, c 51, c 33, c 81], need 0 10 [c 24, c 17, k 0, c 42]]
  splits := [natural 0 76, Stuck.child (c 0) 76 81]

/-- `peel-checked`. Fields domain 1, checked type 10, args 19, single 26,
body 33, prior out 42, out 51, prior args 60, type 67, argument 76, rank
85, prior rank 90, Check rank 93, DefEq rank 99. Column 96 tests that the
checked type is the domain and column 98 gates the DefEq premise. -/
private def peelChecked : LevelNorm.Member where
  air := 194
  selector := 0
  mult := 102
  grouped := false
  bus := 161
  message := [k 1, c 67, c 19, c 51, c 85]
  zeros := [eq 0 20 (k 1), eq 0 21 (c 60), eq 0 22 (c 76), eq 0 43 (k 6), eq 0 44 (c 1),
    eq 0 45 (c 33), eq 0 30 (k 1), eq 0 29 (c 76)] ++
    tagTests 0 (c 10 +ₑ c 1 *ₑ k (-1)) 96 97 ++ [on 0 (Stuck.complement 96) -ₑ c 98]
  reads := [record 0 5 19 7, record 0 5 26 7, record 0 3 42 9,
    need 0 161 [k 1, c 67, c 60, c 42, c 90], need 0 18 [c 76, c 10, c 93],
    ⟨21, [c 10, c 1, k 0, c 99], c 98, 1⟩, need 0 10 [c 33, c 26, k 0, c 51]]
  splits := [natural 0 85, Stuck.child (c 0) 85 90, Stuck.child (c 0) 85 93,
    Stuck.child (c 98) 85 99]

def checkPeel (key : OracleCircuit) : Bool :=
  Normal.checkBus key 161 [peelStart, peelStep, peelChecked]

#guard Generated.candidateCircuit.any checkPeel

/-- The certificate of an argument in mode 1: its checked type, which is
the binder's domain or definitionally equal to it. -/
def Checked (Γ : Context) (x a : VLean.Expr) : Prop :=
  ∃ t, Check Γ.1 Γ.2 x t ∧ (t ≠ a → ∃ mode, DefEq Γ.1 Γ.2 t a mode)

/-- PeelArgs at the rank of its unit request, in the mode of its message. -/
def ReadsPeelArgs (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context) : Prop :=
  ∀ {mode ty args out rank : F}, ((161, [mode, ty, args, out, rank]), (1 : F)) ∈ events →
    rank.val < 2 ^ 28 ∧
    (Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
      (mode = 0 → Recursive.PeelArgs (fun _ _ => True) (readExpr d traces ty)
        (Arrays.readArray d traces args) (readExpr d traces out)) ∧
      (mode = 1 → Recursive.PeelArgs (Checked Γ) (readExpr d traces ty)
        (Arrays.readArray d traces args) (readExpr d traces out)))

/-- Peel one more binder after the arguments peeled so far. -/
private theorem peel_snoc {cert : VLean.Expr → VLean.Expr → Prop} {t a b x out : VLean.Expr}
    {xs : List VLean.Expr} (prior : Recursive.PeelArgs cert t xs (.pi a b)) (argument : cert x a)
    (opening : Inst b [x] 0 out) : Recursive.PeelArgs cert t (xs ++ [x]) out := by
  generalize target : VLean.Expr.pi a b = mid at prior
  induction prior with
  | nil _ =>
    subst target
    exact .step a b out x out [] argument opening (.nil out)
  | step a' b' next x' _ xs' argument' opening' _ ih =>
    exact .step a' b' next x' out (xs' ++ [x]) argument' opening' (ih target)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {m : LevelNorm.Member}

/-- An array of length one holds its last entry. -/
private theorem single (h : Active params events m r)
    (store : Store key params pvs heights traces events d) {start entry : Nat}
    (mem : record m.selector 5 start 7 ∈ m.reads) (one : cell r.cur (start+4) = 1)
    (last : cell r.cur (start+3) = cell r.cur entry) :
    Arrays.readArray d traces (cell r.cur start) = [readExpr d traces (cell r.cur entry)] := by
  have sent : ((5, [cell r.cur start, cell r.cur (start+1), cell r.cur (start+2),
      cell r.cur (start+3), cell r.cur (start+4), cell r.cur (start+5), cell r.cur (start+6)]),
      (1 : F)) ∈ events := h.record mem
  obtain ⟨len, _, _, cases⟩ :=
    Arrays.expression_array store.batch store.expressions store.arrays store.agrees sent
  have count : (Arrays.readArray d traces (cell r.cur start)).length = 1 := by
    rw [len, one]
    rfl
  rcases cases with ⟨_, nil⟩ | ⟨_, _, snoc⟩
  · rw [nil] at count
    exact absurd count (by decide)
  · rw [snoc, List.length_append] at count
    have empty : Arrays.readArray d traces (cell r.cur (start+2)) = [] :=
      List.eq_nil_of_length_eq_zero (by simpa using count)
    rw [snoc, empty, last]
    rfl

private theorem peelRank (batch : Batch key params pvs heights traces events)
    (checked : checkPeel key = true) {mode ty args out rank : F}
    (sent : ((161, [mode, ty, args, out, rank]), (1 : F)) ∈ events) : rank.val < 2 ^ 28 := by
  obtain ⟨m, hm, r, h, payload⟩ := Normal.provider_of_request batch checked (by decide) sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;>
    simp only [peelStart, peelStep, peelChecked, List.map_cons, List.map_nil, total,
      List.cons.injEq, and_true] at payload <;>
    obtain ⟨_, _, _, _, rfl⟩ := payload <;>
    exact h.natBound (by decide)

theorem readsPeelArgs (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (inst : Application.ReadsInst d traces events) (checked : checkPeel key = true) :
    ReadsPeelArgs key params pvs traces events d Γ := by
  intro mode ty args out rank sent
  induction n : rank.val using Nat.strong_induction_on generalizing mode ty args out rank with
  | ind size ih =>
    subst n
    obtain ⟨m, hm, r, h, payload⟩ :=
      Normal.provider_of_request store.batch checked (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;>
      simp only [peelStart, peelStep, peelChecked, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at payload <;>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
    · refine ⟨h.natBound (by decide), fun _ => ?_⟩
      rw [Stuck.array_nil h store (start := 1) (by decide) (h.poly (e := c 2) (by decide))]
      exact ⟨fun _ => .nil _, fun _ => .nil _⟩
    · refine ⟨h.natBound (by decide), fun below => ⟨fun _ => ?_, fun one => ?_⟩⟩
      · have args := Stuck.array_snoc h store (start := 10) (prior := 51) (entry := 67)
          (by decide) (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 51) (by decide))
          (h.column (rhs := c 67) (by decide))
        have argument := single h store (start := 17) (entry := 67) (by decide)
          (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 67) (by decide))
        have priorReq : ((161, [0, cell r.cur 58, cell r.cur 51, cell r.cur 33, cell r.cur 81]),
            (1 : F)) ∈ events := h.request (message := [k 0, c 58, c 51, c 33, c 81]) (by decide)
        have lt := Stuck.smaller h (gate := c 0) (parent := 76) (rank := 81) (by decide)
          (by decide) h.live (peelRank store.batch checked priorReq)
        have prior := ((ih _ lt priorReq rfl).2
          ⟨fun s => below.check (s.trans lt), fun s => below.infer (s.trans lt),
            fun s => below.red (s.trans lt), fun s => below.defeq (s.trans lt)⟩).1 rfl
        have shape : readExpr d traces (cell r.cur 33) =
            .pi (readExpr d traces (cell r.cur 35)) (readExpr d traces (cell r.cur 36)) :=
          store.pi (h.expr (start := 33) (by decide)).fields (h.column (rhs := k 6) (by decide))
        have domain : cell r.cur 35 = cell r.cur 1 := h.column (rhs := c 1) (by decide)
        have body : cell r.cur 36 = cell r.cur 24 := h.column (rhs := c 24) (by decide)
        have opening : Inst (readExpr d traces (cell r.cur 24))
            (Arrays.readArray d traces (cell r.cur 17)) (0 : F).val
            (readExpr d traces (cell r.cur 42)) :=
          inst (h.request (message := [c 24, c 17, k 0, c 42]) (by decide))
        rw [shape, domain, body] at prior
        rw [argument] at opening
        rw [args]
        exact peel_snoc prior trivial opening
      · exact absurd one (by decide)
    · refine ⟨h.natBound (by decide), fun below => ⟨fun zero => ?_, fun _ => ?_⟩⟩
      · exact absurd zero (by decide)
      · have args := Stuck.array_snoc h store (start := 19) (prior := 60) (entry := 76)
          (by decide) (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 60) (by decide))
          (h.column (rhs := c 76) (by decide))
        have argument := single h store (start := 26) (entry := 76) (by decide)
          (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 76) (by decide))
        have priorReq : ((161, [1, cell r.cur 67, cell r.cur 60, cell r.cur 42, cell r.cur 90]),
            (1 : F)) ∈ events := h.request (message := [k 1, c 67, c 60, c 42, c 90]) (by decide)
        have lt := Stuck.smaller h (gate := c 0) (parent := 85) (rank := 90) (by decide)
          (by decide) h.live (peelRank store.batch checked priorReq)
        have prior := ((ih _ lt priorReq rfl).2
          ⟨fun s => below.check (s.trans lt), fun s => below.infer (s.trans lt),
            fun s => below.red (s.trans lt), fun s => below.defeq (s.trans lt)⟩).2 rfl
        have shape : readExpr d traces (cell r.cur 42) =
            .pi (readExpr d traces (cell r.cur 44)) (readExpr d traces (cell r.cur 45)) :=
          store.pi (h.expr (start := 42) (by decide)).fields (h.column (rhs := k 6) (by decide))
        have domain : cell r.cur 44 = cell r.cur 1 := h.column (rhs := c 1) (by decide)
        have body : cell r.cur 45 = cell r.cur 33 := h.column (rhs := c 33) (by decide)
        have opening : Inst (readExpr d traces (cell r.cur 33))
            (Arrays.readArray d traces (cell r.cur 26)) (0 : F).val
            (readExpr d traces (cell r.cur 51)) :=
          inst (h.request (message := [c 33, c 26, k 0, c 51]) (by decide))
        have checkReq : ((18, [cell r.cur 76, cell r.cur 10, cell r.cur 93]), (1 : F)) ∈ events :=
          h.request (message := [c 76, c 10, c 93]) (by decide)
        obtain ⟨bound, provider⟩ := routing.ranked (bus := 18)
          (pre := [cell r.cur 76, cell r.cur 10]) (by decide) checkReq
        have typed : Check Γ.1 Γ.2 (readExpr d traces (cell r.cur 76))
            (readExpr d traces (cell r.cur 10)) :=
          below.check (Stuck.smaller h (gate := c 0) (parent := 85) (rank := 93) (by decide)
            (by decide) h.live bound) provider
        have certificate : Checked Γ (readExpr d traces (cell r.cur 76))
            (readExpr d traces (cell r.cur 1)) :=
          ⟨_, typed, fun ne => optionalDefEq h routing (left := 10) (right := 1) (bit := 96)
            (gate := 98) (parent := 85) (rank := 99) (by decide) (by decide) (by decide)
            (by decide) (by decide) below ne⟩
        rw [shape, domain, body] at prior
        rw [argument] at opening
        rw [args]
        exact peel_snoc prior certificate opening

end VLean.K.Judgment.Iota
