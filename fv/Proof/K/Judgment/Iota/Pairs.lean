import Proof.K.Judgment.Iota.Premises

/-! The two ParameterPairs providers, AIRs 181 and 182, from
`Rule::parameter_pairs` in `crates/vlean-circuit/src/rule/structure.rs`.

The rows extend both arrays at the end and the Core relation recurses
on the head. A pair of different cells carries a DefEq premise at a
smaller rank. -/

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

/-- `parameter-pairs-nil`. Fields left 1, right 8, rank 15. -/
private def pairsNil : LevelNorm.Member where
  air := 181
  selector := 0
  mult := 20
  grouped := false
  bus := 156
  message := [c 1, c 8, c 15]
  zeros := [on 0 (c 2), on 0 (c 9)]
  reads := [record 0 5 1 7, record 0 5 8 7]
  splits := [natural 0 15]

/-- `parameter-pairs-snoc`. Fields x 1, prior left 10, left 17, y 24,
prior right 33, right 40, rank 47, prior rank 52, DefEq rank 58. Column
55 tests `x = y` and column 57 gates the DefEq premise. -/
private def pairsSnoc : LevelNorm.Member where
  air := 182
  selector := 0
  mult := 61
  grouped := false
  bus := 156
  message := [c 17, c 40, c 47]
  zeros := [eq 0 18 (k 1), eq 0 19 (c 10), eq 0 20 (c 1), eq 0 41 (k 1), eq 0 42 (c 33),
    eq 0 43 (c 24)] ++ tagTests 0 (c 1 +ₑ c 24 *ₑ k (-1)) 55 56 ++
    [on 0 (Stuck.complement 55) -ₑ c 57]
  reads := [record 0 5 17 7, record 0 5 40 7, need 0 156 [c 10, c 33, c 52],
    ⟨21, [c 1, c 24, k 0, c 58], c 57, 1⟩]
  splits := [natural 0 47, Stuck.child (c 0) 47 52, Stuck.child (c 57) 47 58]

def checkPairs (key : OracleCircuit) : Bool := Normal.checkBus key 156 [pairsNil, pairsSnoc]

#guard Generated.candidateCircuit.any checkPairs

/-- ParameterPairs at the rank of its unit request. The DefEq premises of
its providers are at smaller ranks. -/
def ReadsParameterPairs (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context) : Prop :=
  ∀ {xs ys rank : F}, ((156, [xs, ys, rank]), (1 : F)) ∈ events →
    rank.val < 2 ^ 28 ∧
    (Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
      Recursive.ParameterPairs (fun x y => ∃ mode, DefEq Γ.1 Γ.2 x y mode)
        (Arrays.readArray d traces xs) (Arrays.readArray d traces ys))

theorem pairs_snoc {rel : VLean.Expr → VLean.Expr → Prop} {xs ys : List VLean.Expr}
    {x y : VLean.Expr} (tail : Recursive.ParameterPairs rel xs ys) (head : x ≠ y → rel x y) :
    Recursive.ParameterPairs rel (xs ++ [x]) (ys ++ [y]) := by
  induction tail with
  | nil => exact .cons head .nil
  | cons first _ ih => exact .cons first ih

theorem pairs_length {rel : VLean.Expr → VLean.Expr → Prop} {xs ys : List VLean.Expr}
    (pairs : Recursive.ParameterPairs rel xs ys) : xs.length = ys.length := by
  induction pairs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {m : LevelNorm.Member}

/-- Unless two cells agree, the gate of the premise that compares them is
on. Column `bit` tests their difference and `gate` is its complement. -/
theorem enabled (h : Active params events m r) {left right bit gate : Nat}
    (tests : ∀ e ∈ tagTests m.selector (c left +ₑ c right *ₑ k (-1)) bit (bit+1), e ∈ m.zeros)
    (gated : on m.selector (Stuck.complement bit) -ₑ c gate ∈ m.zeros)
    (ne : cell r.cur left ≠ cell r.cur right) : cell r.cur gate = 1 := by
  have indicator := h.test tests
  have nz : total params r (c left +ₑ c right *ₑ k (-1)) ≠ 0 := by
    intro z
    apply ne
    simp only [total] at z
    grind
  rw [ite_eq_right nz] at indicator
  have z := h.zero gated
  have live : cell r.cur m.selector = 1 := h.live
  simp only [on, Stuck.complement, total, live, indicator] at z
  grind

/-- A DefEq premise between two cells that is waived when they agree. Its
rank is checked below the rank at `parent`. -/
theorem optionalDefEq (h : Active params events m r)
    (routing : Routing key params pvs traces events) {left right bit gate parent rank : Nat}
    (tests : ∀ e ∈ tagTests m.selector (c left +ₑ c right *ₑ k (-1)) bit (bit+1), e ∈ m.zeros)
    (gated : on m.selector (Stuck.complement bit) -ₑ c gate ∈ m.zeros)
    (read : (⟨21, [c left, c right, k 0, c rank], c gate, 1⟩ : Interaction) ∈ m.reads)
    (own : natural m.selector parent ∈ m.splits)
    (split : Stuck.child (c gate) parent rank ∈ m.splits)
    (below : Point.Below key params pvs traces events (d.reading traces) Γ
      (cell r.cur parent).val)
    (ne : readExpr d traces (cell r.cur left) ≠ readExpr d traces (cell r.cur right)) :
    ∃ mode, DefEq Γ.1 Γ.2 (readExpr d traces (cell r.cur left))
      (readExpr d traces (cell r.cur right)) mode := by
  have active : cell r.cur gate = 1 :=
    enabled h tests gated fun same => ne (congrArg (readExpr d traces) same)
  have premise : ((21, [cell r.cur left, cell r.cur right, 0, cell r.cur rank]), (1 : F)) ∈
      events := by
    have out := h.send read
    simpa only [emit, List.map_cons, List.map_nil, total, active] using out
  obtain ⟨bound, provider⟩ := routing.ranked (bus := 21)
    (pre := [cell r.cur left, cell r.cur right, 0]) (by decide) premise
  have lt := Stuck.smaller h own split active bound
  exact ⟨false, below.defeq (mode := false) lt provider⟩

private theorem pairsRank (batch : Batch key params pvs heights traces events)
    (checked : checkPairs key = true) {xs ys rank : F}
    (sent : ((156, [xs, ys, rank]), (1 : F)) ∈ events) : rank.val < 2 ^ 28 := by
  obtain ⟨m, hm, r, h, payload⟩ := Normal.provider_of_request batch checked (by decide) sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;>
    simp only [pairsNil, pairsSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at payload <;>
    obtain ⟨_, _, rfl⟩ := payload <;>
    exact h.natBound (by decide)

theorem readsParameterPairs (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events) (checked : checkPairs key = true) :
    ReadsParameterPairs key params pvs traces events d Γ := by
  intro xs ys rank sent
  induction n : rank.val using Nat.strong_induction_on generalizing xs ys rank with
  | ind size ih =>
    subst n
    obtain ⟨m, hm, r, h, payload⟩ :=
      Normal.provider_of_request store.batch checked (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;>
      simp only [pairsNil, pairsSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload <;>
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · refine ⟨h.natBound (by decide), fun _ => ?_⟩
      rw [Stuck.array_nil h store (start := 1) (by decide) (h.poly (e := c 2) (by decide)),
        Stuck.array_nil h store (start := 8) (by decide) (h.poly (e := c 9) (by decide))]
      exact .nil
    · refine ⟨h.natBound (by decide), fun below => ?_⟩
      have left := Stuck.array_snoc h store (start := 17) (prior := 10) (entry := 1)
        (by decide) (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 10) (by decide))
        (h.column (rhs := c 1) (by decide))
      have right := Stuck.array_snoc h store (start := 40) (prior := 33) (entry := 24)
        (by decide) (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 33) (by decide))
        (h.column (rhs := c 24) (by decide))
      have priorReq : ((156, [cell r.cur 10, cell r.cur 33, cell r.cur 52]), (1 : F)) ∈ events :=
        h.request (message := [c 10, c 33, c 52]) (by decide)
      have lt := Stuck.smaller h (gate := c 0) (parent := 47) (rank := 52) (by decide)
        (by decide) h.live (pairsRank store.batch checked priorReq)
      have tail := (ih _ lt priorReq rfl).2
        ⟨fun s => below.check (s.trans lt), fun s => below.infer (s.trans lt),
          fun s => below.red (s.trans lt), fun s => below.defeq (s.trans lt)⟩
      rw [left, right]
      exact pairs_snoc tail fun ne =>
        optionalDefEq h routing (left := 1) (right := 24) (bit := 55) (gate := 57) (parent := 47)
          (rank := 58) (by decide) (by decide) (by decide) (by decide) (by decide) below ne

end VLean.K.Judgment.Iota
