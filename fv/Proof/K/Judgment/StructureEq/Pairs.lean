import Proof.K.Judgment.StructureEq.Inventory

/-! The two providers of `Bus::ParameterPairs` (156),
`Rule::parameter_pairs`. A step requests the pairs of the two prefixes at a
strictly smaller rank and compares the two last entries in mode zero, so
unit requests are interpreted by induction on the rank. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StructureEq
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store)
open Projection (receive ranked_request nilAt snocAt optionalAt childLt weaken)
local notation "c" => Swirl.Expr.cur
local notation "v" => Swirl.Expr.lit

/-- The Rust rows extend both arrays at the end. The relation of the
specification recurses on the head, and it is closed under that extension. -/
theorem pairs_snoc {eq : VLean.Expr → VLean.Expr → Prop} {xs ys : List VLean.Expr}
    {x y : VLean.Expr} (prior : Recursive.ParameterPairs eq xs ys) (last : x ≠ y → eq x y) :
    Recursive.ParameterPairs eq (xs ++ [x]) (ys ++ [y]) := by
  induction prior with
  | nil => exact .cons last .nil
  | cons head _ ih => exact .cons head ih

/-- Interpretation of the unit requests on bus 156: the two arrays are
related pointwise, each pair by identity or by a comparison below the rank
of the request. -/
def ReadsParameterPairs (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context) : Prop :=
  ∀ {xs ys rank : F}, ((156, [xs, ys, rank]), (1 : F)) ∈ events →
    Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
    Recursive.ParameterPairs (fun x y => ∃ m, DefEq Γ.1 Γ.2 x y m)
      (Arrays.readArray d traces xs) (Arrays.readArray d traces ys)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context}

/-- Every unit request on the ParameterPairs bus is a derivation of the
specification's relation, with its comparisons taken below the requested
rank. -/
theorem readsParameterPairs (store : Store key params pvs heights traces events d)
    (inventory : checkInventory key = true) (routing : Routing key params pvs traces events) :
    ReadsParameterPairs key params pvs traces events d Γ := by
  obtain ⟨members, ranks⟩ := pairs_checked inventory
  intro xs ys rank sent
  induction size : rank.val using Nat.strong_induction_on generalizing xs ys rank with
  | ind _ ih =>
    subst size
    intro below
    obtain ⟨m, mem, r, received⟩ := receive store.batch (by decide) members sent
    have message := received.message
    have checked := received.checked
    simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simp only [pairsNil, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      rw [nilAt checked store (start := 1) (by decide) (by decide),
        nilAt checked store (start := 8) (by decide) (by decide)]
      exact .nil
    · simp only [pairsSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      have own := checked.splitAt (gate := c 0) (value := c 47) (lo := 48) (hi := 49)
        (by decide) checked.live
      have left := snocAt checked store (start := 17) (prior := 10) (entry := 1) (by decide)
      have right := snocAt checked store (start := 40) (prior := 33) (entry := 24) (by decide)
      have prior : ((156, [cell r.cur 10, cell r.cur 33, cell r.cur 52]), (1 : F)) ∈ events :=
        checked.requestAt (bus := 156) (cols := [10, 33, 52]) (gate := c 0) (by decide)
          checked.live
      have lt := childLt checked own
        (ranked_request store.batch ranks (by decide)
          (pre := [cell r.cur 10, cell r.cur 33]) prior).1 (by decide)
      have earlier := ih _ lt prior rfl (weaken below lt.le)
      rw [left, right]
      refine pairs_snoc earlier ?_
      intro different
      have ids : cell r.cur 1 ≠ cell r.cur 24 :=
        fun same => different (congrArg (readExpr d traces) same)
      have opt := optionalAt checked (x := 1) (y := 24) (indicator := 55) (gate := 57)
        (parent := 47) (child := 58) (by decide) own ids
      have request : ((21, [cell r.cur 1, cell r.cur 24, 0, cell r.cur 58]), (1 : F)) ∈
          events := by
        simpa only [emit, total, List.map_cons, List.map_nil, opt.1] using
          (received.sends ⟨21, [c 1, c 24, v 0, c 58], c 57, 1⟩ (by decide))
      obtain ⟨bound, provider⟩ := routing.ranked (bus := 21)
        (pre := [cell r.cur 1, cell r.cur 24, 0]) (by decide) request
      exact ⟨false, below.defeq (mode := false) (opt.2 bound) provider⟩

end VLean.K.Judgment.StructureEq
