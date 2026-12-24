import Proof.K.Judgment.Single

/-! The two optional premises in AIR 141. If the identifiers differ, the
request must be active. A proof with equal identifiers can use reflexivity
directly, regardless of the state of the request. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Rule
open Swirl Core Core.Families Expressions JudgmentRouting
local notation "c" => Swirl.Expr.cur
local notation "litE" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def optional (x y indicator gate parent child : Nat) : List Requirement :=
  [.zero (c 0 *ₑ ((c x +ₑ c y *ₑ litE (-1)) *ₑ c indicator)),
   .zero (c 0 *ₑ (litE 1 +ₑ c indicator *ₑ litE (-1)) -ₑ c gate),
   .split (c gate) (gap parent child) (child+1) (child+2)]

def checkLet : Layout where
  air := 141
  left := 62
  right := 19
  rank := 103
  reads := letAt 62 1 94 44 ++ single 37 71 94 ++
    optional 10 78 111 113 103 114 ++ optional 28 1 120 122 103 123 ++
    [record 78, equalWhen 0 79 (litE 2),
     .request 18 [1,10,108] (c 0), smaller 103 108,
     .request 20 [10,78,114] (c 113),
     .request 18 [94,28,117] (c 0), smaller 103 117,
     .request 18 [53,19,126] (c 0), smaller 103 126]
  inst := [openBody 44 37 53, ⟨21, [c 28, c 1, litE 0, c 123], c 122, 1⟩]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {l : Layout} {r : Frame} {d : Decoders} {Γ : Context}

theorem Active.optional (h : Active l params events r)
    {x y indicator gate child : Nat}
    (mem : ∀ req ∈ Rule.optional x y indicator gate l.rank child, req ∈ l.reqs)
    (different : cell r.cur x ≠ cell r.cur y) :
    cell r.cur gate = 1 ∧ ∀ val : F, val = cell r.cur child → val.val < 2 ^ 28 →
      val.val < (cell r.cur l.rank).val := by
  have product := h.checked.gatedZero (gate := c 0)
    (poly := (c x +ₑ c y *ₑ litE (-1)) *ₑ c indicator) (mem _ (by simp [Rule.optional])) h.checked.live
  simp only [total] at product
  have z := (babyBear_mul_eq_zero _ _ |>.mp product).resolve_left (by grind)
  have eq := h.checked.zeroAt (poly := c 0 *ₑ (litE 1 +ₑ c indicator *ₑ litE (-1)) -ₑ c gate)
    (mem _ (by simp [Rule.optional]))
  simp only [total, h.checked.live, z] at eq
  have on : cell r.cur gate = 1 := by grind
  refine ⟨on, ?_⟩
  rintro _ rfl bound
  have diff := h.checked.splitAt (gate := c gate) (value := gap l.rank child)
    (lo := child+1) (hi := child+2) (mem _ (by simp [Rule.optional])) on
  exact (Range.lt28 bound h.rank diff (by simp only [gap, total]; grind)).1

theorem Active.check (h : Active l params events r)
    (routing : Routing key params pvs traces events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur l.rank).val)
    {left right child : Nat} (req : .request 18 [left,right,child] (c 0) ∈ l.reqs)
    (diff : smaller l.rank child ∈ l.reqs) :
    Check Γ.1 Γ.2 (readExpr d traces (cell r.cur left)) (readExpr d traces (cell r.cur right)) := by
  obtain ⟨lt, p⟩ := h.descent routing (bus := 18) (child := child)
    (pre := [cell r.cur left, cell r.cur right]) (by decide)
    (h.checked.requestAt req h.checked.live) diff
  exact ih.check lt p

theorem check_let {route : Route} {a : Air} {trace : Trace} {pv : Array F}
    {j : Nat} {out : List Event} {x y rank : F}
    (inventory : checkLet.matches key = true)
    (routing : Routing key params pvs traces events)
    (store : Application.Store key params pvs heights traces events d)
    (inst : Application.ReadsInst d traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 18 [x,y,rank])
    (selected : route.air = 141)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Check Γ.1 Γ.2 (readExpr d traces x) (readExpr d traces y) := by
  obtain ⟨h, rfl, rfl, rfl⟩ := of_provider (l := checkLet) inventory routing provider selected
    (by decide) (by
      intro t listed air
      have m : t ∈ routes.filter (fun u => u.air == 141) :=
        List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr air⟩
      change t ∈ [_] at m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨rfl, rfl⟩)
  let r := frameAt trace pv j
  let e := fun i => readExpr d traces (cell r.cur i)
  have term := h.letExpr store (ty := 1) (value := 94) (body := 44)
    (by intro req mem; simp only [checkLet] at mem; simp [Layout.reqs, checkLet, mem])
  have opened := h.open_single store inst (args := 37) (nil := 71) (value := 94)
    (body := 44) (result := 53) (by intro req mem; simp [Layout.reqs, checkLet, mem]) (by decide)
  have domain := h.check routing ih (left := 1) (right := 10) (child := 108) (by decide) (by decide)
  have value := h.check routing ih (left := 94) (right := 28) (child := 117) (by decide) (by decide)
  have body := h.check routing ih (left := 53) (right := 19) (child := 126) (by decide) (by decide)
  have sort : e 78 = .sort (d.readLevel (cell r.cur 80)) := by
    obtain ⟨row, eq, ht, hx, _⟩ := store.read_ctor (h.expr (i := 78) (by decide)).fields
    have tag : cell r.cur 79 = 2 := h.col (v := litE 2) (by decide)
    change cell row 9 = cell r.cur 79 at ht
    change cell row 10 = cell r.cur 80 at hx
    simpa [construct, ht, hx, tag, e, r] using eq
  have toSort : e 10 = e 78 ∨ Red Γ.1 Γ.2 (e 10) (e 78) := by
    by_cases same : cell r.cur 10 = cell r.cur 78
    · exact .inl (congrArg (readExpr d traces) same)
    have opt := h.optional (x := 10) (y := 78) (indicator := 111) (gate := 113) (child := 114)
      (by intro req mem; simp only [checkLet] at mem; simp [Layout.reqs, checkLet, mem]) same
    have sent := h.checked.requestAt (gate := c 113) (cols := [10,78,114]) (bus := 20)
      (by decide) opt.1
    obtain ⟨bound, p⟩ := routing.ranked (bus := 20) (pre := [cell r.cur 10, cell r.cur 78])
      (k := cell r.cur 114) (by decide) sent
    exact .inr (ih.red (opt.2 _ rfl bound) p)
  rw [sort] at toSort
  have convert : e 28 ≠ e 1 → DefEq Γ.1 Γ.2 (e 28) (e 1) false := by
    intro ne
    have opt := h.optional (x := 28) (y := 1) (indicator := 120) (gate := 122) (child := 123)
      (by intro req mem; simp only [checkLet] at mem; simp [Layout.reqs, checkLet, mem])
      (fun eq => ne (congrArg (readExpr d traces) eq))
    have sent : ((21, [cell r.cur 28, cell r.cur 1, 0, cell r.cur 123]), (1 : F)) ∈ events := by
      simpa only [emit, total, List.map_cons, List.map_nil, opt.1, r] using
        h.extra ⟨21, [c 28, c 1, litE 0, c 123], c 122, 1⟩ (by decide)
    obtain ⟨bound, p⟩ := routing.ranked (bus := 21) (pre := [cell r.cur 28, cell r.cur 1, 0])
      (k := cell r.cur 123) (by decide) sent
    exact ih.defeq (mode := false) (opt.2 _ rfl bound) p
  have closed := h.closed store
  rw [term] at closed ⊢
  exact Recursive.baseFull (.check_let _ _ _ _ _ _ _ _ opened domain toSort value convert body closed)

end VLean.K.Judgment.Rule
