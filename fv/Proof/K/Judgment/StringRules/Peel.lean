import Proof.K.Judgment.StringRules.Constants

/-! The PeelArgs providers, AIRs 192, 193 and 194, `Rule::peel_args` of
`crates/vlean-circuit/src/rule/constructor.rs`. A request
`[mode, start, arguments, result, rank]` on bus 161 says that `start` has an
exposed Pi binder for every argument and that opening the binders with the
arguments, left to right, gives `result`. In mode 1 every argument also
checks at a type that is its domain or is compared with it below `rank`.

A step row requests the walk over the prior arguments at a smaller rank, so
a request is read by induction on its rank. The rows extend the arguments
at the end and `Core.Recursive.PeelArgs` recurses on the head; `peel_snoc`
relates the two. The certificate rows of `red-iota-string` send these
requests. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StringRules
open Swirl Core Expressions JudgmentRouting
open Core.Families (Context)
open Application (Store)
open LevelNorm (Member Split on eq need natural)
open Normal (Active record tagTests)
open Stuck (child complement)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- `peel-start`. Fields: the arguments 1, the mode 8, the term 11 and the
rank 20. There are no arguments and the result is the term. -/
def peelStart : Member where
  air := 192
  selector := 0
  mult := 25
  grouped := false
  bus := 161
  message := [c 8, c 11, c 1, c 11, c 20]
  zeros := [on 0 (c 2)]
  reads := [record 0 5 1 7]
  splits := [natural 0 20]

/-- `peel-step`, mode 0. Fields: the arguments 10, the array 17 of the last
argument alone, the body 24, the result 33 of the prior walk, the result
42, the prior arguments 51, the start 58, the last argument 67, the rank 76
and the rank 81 of the prior walk. -/
def peelStep : Member where
  air := 193
  selector := 0
  mult := 84
  grouped := false
  bus := 161
  message := [k 0, c 58, c 10, c 42, c 76]
  zeros := [eq 0 11 (k 1), eq 0 12 (c 51), eq 0 13 (c 67), eq 0 34 (k 6), eq 0 36 (c 24),
    eq 0 21 (k 1), eq 0 20 (c 67)]
  reads := [record 0 5 10 7, record 0 5 17 7, record 0 3 33 9,
    need 0 161 [k 0, c 58, c 51, c 33, c 81], need 0 10 [c 24, c 17, k 0, c 42]]
  splits := [natural 0 76, child (c 0) 76 81]

/-- The difference of the type of the last argument and its domain. -/
def peelDifference : Swirl.Expr := c 10 +ₑ c 1 *ₑ k (-1)

/-- `peel-checked`, mode 1. Fields: the domain 1, the type 10 of the last
argument, the arguments 19, the array 26 of the last argument alone, the
body 33, the result 42 of the prior walk, the result 51, the prior
arguments 60, the start 67, the last argument 76, the rank 85, the rank 90
of the prior walk, the rank 93 of the Check premise, the indicator 96 that
the type is the domain as a stored term, the gate 98 of their comparison
and the rank 99 of that comparison. -/
def peelChecked : Member where
  air := 194
  selector := 0
  mult := 102
  grouped := false
  bus := 161
  message := [k 1, c 67, c 19, c 51, c 85]
  zeros := [eq 0 20 (k 1), eq 0 21 (c 60), eq 0 22 (c 76), eq 0 43 (k 6), eq 0 44 (c 1),
    eq 0 45 (c 33), eq 0 30 (k 1), eq 0 29 (c 76), c 0 *ₑ complement 96 -ₑ c 98] ++
    tagTests 0 peelDifference 96 97
  reads := [record 0 5 19 7, record 0 5 26 7, record 0 3 42 9,
    need 0 161 [k 1, c 67, c 60, c 42, c 90], need 0 18 [c 76, c 10, c 93],
    need 98 21 [c 10, c 1, k 0, c 99], need 0 10 [c 33, c 26, k 0, c 51]]
  splits := [natural 0 85, child (c 0) 85 90, child (c 0) 85 93, child (c 98) 85 99]

/-- Every interaction on bus 161 is a request with a bit count or the
provider of one of the three rows, and the rows have the listed layout. -/
def checkPeel (key : OracleCircuit) : Bool :=
  Normal.checkBus key 161 [peelStart, peelStep, peelChecked]

#guard Generated.candidateCircuit.any checkPeel

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

/-- The walk extends at the end, as the rows do: a walk that ends in a Pi
type takes one more argument by opening that binder. -/
theorem peel_snoc {cert : VLean.Expr → VLean.Expr → Prop} {t out : VLean.Expr}
    {xs : List VLean.Expr} (prior : Recursive.PeelArgs cert t xs out) {a b x next : VLean.Expr}
    (shape : out = .pi a b) (argument : cert x a) (opening : Inst b [x] 0 next) :
    Recursive.PeelArgs cert t (xs ++ [x]) next := by
  induction prior with
  | nil t =>
    subst shape
    exact .step a b next x next [] argument opening (.nil next)
  | step a' b' next' x' out' xs' argument' opening' _ rest =>
    exact .step a' b' next' x' next (xs' ++ [x]) argument' opening' (rest shape)

/-- An array whose record has length one holds its last entry alone. -/
theorem single_array {m : Member} (h : Active params events m r)
    (store : Store key params pvs heights traces events d) {start entry : Nat}
    (mem : record m.selector 5 start 7 ∈ m.reads) (one : cell r.cur (start+4) = 1)
    (last : cell r.cur (start+3) = cell r.cur entry) :
    Arrays.readArray d traces (cell r.cur start) = [readExpr d traces (cell r.cur entry)] := by
  have sent : ((5, [cell r.cur start, cell r.cur (start+1), cell r.cur (start+2),
      cell r.cur (start+3), cell r.cur (start+4), cell r.cur (start+5),
      cell r.cur (start+6)]), (1 : F)) ∈ events := h.record mem
  have array :=
    Arrays.expression_array store.batch store.expressions store.arrays store.agrees sent
  have length := array.1
  rw [one] at length
  rcases array.2.2.2 with ⟨_, nil⟩ | ⟨_, _, step⟩
  · rw [nil] at length
    exact absurd length (by decide)
  · rw [step, last] at length ⊢
    have empty : Arrays.readArray d traces (cell r.cur (start+2)) = [] := by
      apply List.length_eq_zero_iff.mp
      rw [List.length_append, List.length_singleton] at length
      change _ + 1 = 1 at length
      omega
    rw [empty, List.nil_append]

/-- The rank of a PeelArgs request is a 28-bit natural. -/
theorem peelRank (batch : Batch key params pvs heights traces events)
    (inventory : checkPeel key = true) {mode t args out rank : F}
    (sent : ((161, [mode, t, args, out, rank]), (1 : F)) ∈ events) : rank.val < 2 ^ 28 := by
  obtain ⟨m, hm, r, h, payload⟩ := Normal.provider_of_request batch inventory (by decide) sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;>
    simp only [peelStart, peelStep, peelChecked, List.map_cons, List.map_nil, total,
      List.cons.injEq, and_true] at payload <;>
    obtain ⟨_, _, _, _, rfl⟩ := payload <;>
    exact h.natBound (by decide)

/-- The type of the last argument of a checked row is its domain, or the
row requests their comparison below its rank. -/
private theorem last_type (h : Active params events peelChecked r)
    (routing : Routing key params pvs traces events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 85).val) :
    readExpr d traces (cell r.cur 10) ≠ readExpr d traces (cell r.cur 1) →
      ∃ mode, DefEq Γ.1 Γ.2 (readExpr d traces (cell r.cur 10))
        (readExpr d traces (cell r.cur 1)) mode := by
  intro different
  have live : cell r.cur 0 = 1 := h.live
  have ids : cell r.cur 10 ≠ cell r.cur 1 :=
    fun same => different (congrArg (readExpr d traces) same)
  have nz : total params r peelDifference ≠ 0 := by
    simp only [peelDifference, total]
    grind
  have indicator := h.test (value := peelDifference) (bit := 96) (inverse := 97) (by decide)
  rw [ite_eq_right nz] at indicator
  have gate : cell r.cur 98 = 1 := by
    have z := h.zero (e := c 0 *ₑ complement 96 -ₑ c 98) (by decide)
    simp only [complement, total, live, indicator] at z
    grind
  have sent : ((21, [cell r.cur 10, cell r.cur 1, 0, cell r.cur 99]), (1 : F)) ∈ events := by
    simpa only [need, emit, List.map_cons, List.map_nil, total, gate] using
      h.send (it := need 98 21 [c 10, c 1, k 0, c 99]) (by decide)
  obtain ⟨bound, supplies⟩ := routing.ranked (bus := 21)
    (pre := [cell r.cur 10, cell r.cur 1, 0]) (by decide) sent
  have lt : (cell r.cur 99).val < (cell r.cur 85).val :=
    Stuck.smaller h (gate := c 98) (parent := 85) (rank := 99) (by decide) (by decide) gate bound
  exact ⟨false, ih.defeq (mode := false) lt supplies⟩

/-- The meaning of a PeelArgs request at a rank within the limit, in either
mode. -/
theorem peel_of_request (inventory : checkPeel key = true)
    (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (inst : Application.ReadsInst d traces events) {limit : Nat}
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ limit)
    {mode t args out rank : F}
    (sent : ((161, [mode, t, args, out, rank]), (1 : F)) ∈ events) (le : rank.val ≤ limit) :
    (mode = 0 → Recursive.PeelArgs (fun _ _ => True) (readExpr d traces t)
      (Arrays.readArray d traces args) (readExpr d traces out)) ∧
    (mode = 1 → Recursive.PeelArgs (fun x a => ∃ ty, Check Γ.1 Γ.2 x ty ∧
      (ty ≠ a → ∃ mode, DefEq Γ.1 Γ.2 ty a mode)) (readExpr d traces t)
      (Arrays.readArray d traces args) (readExpr d traces out)) := by
  induction n : rank.val using Nat.strong_induction_on generalizing mode t args out rank with
  | _ n step =>
    obtain ⟨m, hm, r, h, payload⟩ :=
      Normal.provider_of_request store.batch inventory (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · simp only [peelStart, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
      rw [Stuck.array_nil h store (start := 1) (by decide) (h.poly (e := c 2) (by decide))]
      exact ⟨fun _ => .nil _, fun _ => .nil _⟩
    · simp only [peelStep, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
      refine ⟨fun _ => ?_, fun bad => absurd bad (by decide)⟩
      have priorSent : ((161, [0, cell r.cur 58, cell r.cur 51, cell r.cur 33, cell r.cur 81]),
          (1 : F)) ∈ events := by
        simpa only [List.map_cons, List.map_nil, total] using
          h.request (bus := 161) (message := [k 0, c 58, c 51, c 33, c 81]) (by decide)
      have lt : (cell r.cur 81).val < (cell r.cur 76).val :=
        Stuck.smaller h (gate := c 0) (parent := 76) (rank := 81) (by decide) (by decide) h.live
          (peelRank store.batch inventory priorSent)
      have prior := (step _ (n ▸ lt) priorSent (lt.le.trans le) rfl).1 rfl
      have arguments := Stuck.array_snoc h store (start := 10) (prior := 51) (entry := 67)
        (by decide) (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 51) (by decide))
        (h.column (rhs := c 67) (by decide))
      have pi : readExpr d traces (cell r.cur 33) =
          .pi (readExpr d traces (cell r.cur 35)) (readExpr d traces (cell r.cur 36)) :=
        store.pi (h.expr (start := 33) (by decide)).fields
          (h.column (col := 34) (rhs := k 6) (by decide))
      rw [show cell r.cur 36 = cell r.cur 24 from h.column (rhs := c 24) (by decide)] at pi
      have single := single_array h store (start := 17) (entry := 67) (by decide)
        (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 67) (by decide))
      have instSent : ((10, [cell r.cur 24, cell r.cur 17, 0, cell r.cur 42]), (1 : F)) ∈
          events := by
        simpa only [List.map_cons, List.map_nil, total] using
          h.request (bus := 10) (message := [c 24, c 17, k 0, c 42]) (by decide)
      have opening := inst instSent
      rw [single] at opening
      rw [arguments]
      exact peel_snoc prior pi trivial opening
    · simp only [peelChecked, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
      refine ⟨fun bad => absurd bad (by decide), fun _ => ?_⟩
      have priorSent : ((161, [1, cell r.cur 67, cell r.cur 60, cell r.cur 42, cell r.cur 90]),
          (1 : F)) ∈ events := by
        simpa only [List.map_cons, List.map_nil, total] using
          h.request (bus := 161) (message := [k 1, c 67, c 60, c 42, c 90]) (by decide)
      have lt : (cell r.cur 90).val < (cell r.cur 85).val :=
        Stuck.smaller h (gate := c 0) (parent := 85) (rank := 90) (by decide) (by decide) h.live
          (peelRank store.batch inventory priorSent)
      have prior := (step _ (n ▸ lt) priorSent (lt.le.trans le) rfl).2 rfl
      have arguments := Stuck.array_snoc h store (start := 19) (prior := 60) (entry := 76)
        (by decide) (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 60) (by decide))
        (h.column (rhs := c 76) (by decide))
      have pi : readExpr d traces (cell r.cur 42) =
          .pi (readExpr d traces (cell r.cur 44)) (readExpr d traces (cell r.cur 45)) :=
        store.pi (h.expr (start := 42) (by decide)).fields
          (h.column (col := 43) (rhs := k 6) (by decide))
      rw [show cell r.cur 44 = cell r.cur 1 from h.column (rhs := c 1) (by decide),
        show cell r.cur 45 = cell r.cur 33 from h.column (rhs := c 33) (by decide)] at pi
      have single := single_array h store (start := 26) (entry := 76) (by decide)
        (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 76) (by decide))
      have instSent : ((10, [cell r.cur 33, cell r.cur 26, 0, cell r.cur 51]), (1 : F)) ∈
          events := by
        simpa only [List.map_cons, List.map_nil, total] using
          h.request (bus := 10) (message := [c 33, c 26, k 0, c 51]) (by decide)
      have opening := inst instSent
      rw [single] at opening
      have checkSent : ((18, [cell r.cur 76, cell r.cur 10, cell r.cur 93]), (1 : F)) ∈
          events := by
        simpa only [List.map_cons, List.map_nil, total] using
          h.request (bus := 18) (message := [c 76, c 10, c 93]) (by decide)
      obtain ⟨bound, provider⟩ := routing.ranked (bus := 18)
        (pre := [cell r.cur 76, cell r.cur 10]) (by decide) checkSent
      have checkLt : (cell r.cur 93).val < (cell r.cur 85).val :=
        Stuck.smaller h (gate := c 0) (parent := 85) (rank := 93) (by decide) (by decide) h.live
          bound
      have typed : Check Γ.1 Γ.2 (readExpr d traces (cell r.cur 76))
          (readExpr d traces (cell r.cur 10)) := ih.check (checkLt.trans_le le) provider
      rw [arguments]
      exact peel_snoc prior pi ⟨_, typed, last_type h routing (below_mono ih le)⟩ opening

end VLean.K.Judgment.StringRules
