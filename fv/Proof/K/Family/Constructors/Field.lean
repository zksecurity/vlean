import Proof.K.Family.Constructors.Forms
import Proof.K.Judgment.Normal.Premises
import Proof.K.Judgment.Requests
import Proof.K.Instantiation.Rows

/-! The check of a constructor field, bus `CtorField` (54). Its provider
`ctor-field` is the only row that types a field. It reads the slot of the
former, which fixes the universe level of the block, and checks the field in
ranks below its own. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructors
open Swirl Expressions Core Core.Families
open LevelNorm (on eq need natural)
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The lookups of a constructor field that other rule families answer. Each
one interprets a unit request on its bus: the occurrence test of the block's
formers (47, `Occurs`), the comparison of two levels without offsets (22,
`Leq`) and the removal of annotation wrappers (79, `Annotation`). -/
structure FieldReads (traces : List (Option Trace)) (events : List Event) (d : Decoders)
    (ann : Nat → Option Nat) : Prop where
  occurs : ∀ {t block : F}, ((47, [t, block, 0]), (1 : F)) ∈ events →
    Occurs (readExpr d traces t) (Arrays.readArray d traces block) false
  leq : ∀ {l₁ l₂ rank : F}, ((22, [l₁, 0, l₂, 0, rank]), (1 : F)) ∈ events →
    Leq (d.readLevel l₁) (d.readLevel l₂)
  strips : ∀ {t out : F}, ((79, [t, out]), (1 : F)) ∈ events →
    Strips ann (readExpr d traces t) (readExpr d traces out)

/-- The occurrence test reads the slots of the block only, not the universes
of its entries. -/
theorem indMember_levels {slot former : Nat} {us : List Level} {b : Bool}
    (h : IndMember slot [.const former us] b) : IndMember slot [.const former []] b := by
  generalize shape : [VLean.Expr.const former us] = xs at h
  cases h with
  | ind_member_nil => simp at shape
  | ind_member_snoc entry vs p b prev =>
    obtain ⟨rfl, last⟩ : p = [] ∧ VLean.Expr.const former us = .const entry vs := by
      cases p <;> simp_all
    obtain ⟨rfl, _⟩ := VLean.Expr.const.inj last
    exact .ind_member_snoc slot former [] [] _ prev

theorem occurs_levels {t : VLean.Expr} {former : Nat} {us : List Level} {b : Bool}
    (h : Occurs t [.const former us] b) : Occurs t [.const former []] b := by
  generalize shape : [VLean.Expr.const former us] = xs at h
  induction h with
  | occurs_leaf e _ leaf => exact .occurs_leaf e _ leaf
  | occurs_const slot vs _ b member =>
    subst shape
    exact .occurs_const slot vs _ b (indMember_levels member)
  | occurs_proj slot i x _ b _ ih => exact .occurs_proj slot i x _ b (ih shape)
  | occurs_app x y _ l r _ _ ih ih' => exact .occurs_app x y _ l r (ih shape) (ih' shape)
  | occurs_lam x y _ l r _ _ ih ih' => exact .occurs_lam x y _ l r (ih shape) (ih' shape)
  | occurs_pi x y _ l r _ _ ih ih' => exact .occurs_pi x y _ l r (ih shape) (ih' shape)
  | occurs_let x y v _ l r w _ _ _ ih ih' ih'' =>
    exact .occurs_let x y v _ l r w (ih shape) (ih' shape) (ih'' shape)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {ann : Nat → Option Nat} {Γ : Context}
  {K : Key} {q first nu ty recTy : F} {name recName : List F} {large : Bool} {u : Level}

/-- A rank whose distance to a larger one was range checked. -/
theorem rank_lt {child parent : F} (small : child.val < 2 ^ 28)
    (gap : (-1 + parent + child * -1).val < 2 ^ 28) : child.val < parent.val :=
  Instantiation.lt_of_split small gap (by grind)

theorem val_le {x y : F} (small : x.val < 2 ^ 28) (gap : (x * -1 + y).val < 2 ^ 28) : x.val ≤ y.val := by
  have sum : x + (x * -1 + y) = y := by grind
  rw [← sum, Judgment.Normal.add_val small gap]
  exact Nat.le_add_right _ _

/-- What the field row establishes about a field type at the former's level. -/
structure FieldOk (ann : Nat → Option Nat) (Γ : Context) (nu former : Nat) (result : Level)
    (domain : VLean.Expr) : Prop where
  closed : Closed nu domain
  independent : Occurs domain [.const former []] false
  formed : ∃ l, HasSort Γ domain l ∧ Leq l result
  bare : Strips ann domain domain
  positive : Core.Pos result

/-- A field request below the first rank of the block checks the field in the
context before the block. -/
theorem fieldOk_of_request (set : Setting key params pvs heights traces events d)
    (H : Header traces events d K q first nu ty recTy name recName large u)
    (reads : FieldReads traces events d ann) (routing : Judgment.Routing key params pvs traces events)
    (below : Point.Below key params pvs traces events (d.reading traces) Γ first.val)
    {ctor domain rank : F} (sent : ((54, [K.former, ctor, domain, rank]), (1 : F)) ∈ events)
    (early : (-1 + first + rank * -1).val < 2 ^ 28) :
    FieldOk ann Γ nu.val (d.slot K.former) u (readExpr d traces domain) := by
  have store := set.store
  obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
    (bus_of_inventory set.checked (bus := 54) (members := [ctorField]) (by simp [buses])) (by decide) sent
  obtain rfl := List.mem_singleton.mp among
  obtain ⟨former, recursor, ctors, plain, head, major, prop⟩ := K
  simp only [ctorField, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl, rfl⟩ := message
  -- the level of the block
  have slot := slot_of_live live (id := 29) (start := 30) (by decide)
  obtain ⟨_, nus, tys, _⟩ := slot.agree store H.former
  have sort := node_sort store live (id := 32) (start := 114) (by decide) (by decide)
  rw [show cell r.cur (114 + 1) = cell r.cur 84 from live.column (rhs := c 84) (by decide),
    show cell r.cur 32 = ty from tys, H.sort] at sort
  have level : u = d.readLevel (cell r.cur 84) := VLean.Expr.sort.inj sort
  -- the bounds of the field type
  obtain ⟨lbr, fvb, lpb, lpbBound⟩ := node_attributes store live (id := 4) (start := 5) (by decide)
  rw [show cell r.cur (5 + 4) = 0 from live.poly (e := c 9) (by decide)] at lbr
  rw [show cell r.cur (5 + 5) = 0 from live.poly (e := c 10) (by decide)] at fvb
  have arity : (cell r.cur 11 * -1 + cell r.cur 31).val < 2 ^ 28 :=
    live.bound (s := ⟨c 3, c 11 *ₑ k (-1) +ₑ c 31, 122, 123⟩) (by decide) live.live
  -- ranks
  have rankBound := live.natBound (col := 109) (by decide)
  have before := rank_lt rankBound early
  obtain ⟨checkBound, checked⟩ := routing.ranked (bus := 18) (pre := [cell r.cur 4, cell r.cur 13])
    (by decide)
    (live.request (bus := 18) (message := [c 4, c 13, c 134]) (by decide))
  have checkLt := rank_lt checkBound
    (live.bound (s := ⟨c 3, k (-1) +ₑ c 109 +ₑ (c 134 *ₑ k (-1)), 135, 136⟩) (by decide) live.live)
  have typed := below.check (Nat.lt_trans checkLt before) checked
  have target := node_sort store live (id := 100) (start := 101) (by decide) (by decide)
  rw [show cell r.cur (101 + 1) = cell r.cur 77 from live.column (rhs := c 77) (by decide)] at target
  refine ⟨⟨fvb, lbr, ?_⟩, ?_, ⟨d.readLevel (cell r.cur 77), ⟨_, typed, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [lpb, ← nus]
    exact val_le lpbBound arity
  · have block := list_snoc store live (id := 22) (start := 23) (by decide) (by decide)
    have length := (list_of_live store live (id := 22) (start := 23) (by decide)).1
    rw [show cell r.cur (23 + 3) = 1 from live.column (rhs := k 1) (by decide), block.2,
      List.length_append] at length
    have empty : Arrays.readArray d traces (cell r.cur (23 + 1)) = [] :=
      List.length_eq_zero_iff.mp (by change _ + 1 = 1 at length; omega)
    have entry := node_const store live (id := 91) (start := 92) (by decide) (by decide)
    rw [show cell r.cur (92 + 1) = cell r.cur 29 from live.column (rhs := c 29) (by decide)] at entry
    have absent := reads.occurs (live.request (bus := 47) (message := [c 4, c 22, k 0]) (by decide))
    simp only [total] at absent
    rw [block.2, empty, List.nil_append,
      show cell r.cur (23 + 2) = cell r.cur 91 from live.column (rhs := c 91) (by decide), entry] at absent
    exact occurs_levels absent
  · have equal := live.test (value := c 13 +ₑ (c 100 *ₑ k (-1))) (bit := 137) (inverse := 138) (by decide)
    have gate := live.poly (e := k 1 +ₑ (c 137 *ₑ k (-1)) -ₑ c 139) (by decide)
    simp only [total] at gate
    split at equal
    · next same =>
      simp only [total] at same
      refine .inl ?_
      change readExpr d traces (cell r.cur 13) = _
      rw [show cell r.cur 13 = cell r.cur 100 by grind, target]
    · have on : cell r.cur 139 = 1 := by rw [equal] at gate; grind
      have active : total params r (c 3 *ₑ c 139) = 1 := by
        simp only [total, on, show cell r.cur 3 = 1 from live.live]
        decide
      have asked : ((20, [cell r.cur 13, cell r.cur 100, cell r.cur 140]), (1 : F)) ∈ events := by
        have sent := live.send (it := ⟨20, [c 13, c 100, c 140], c 3 *ₑ c 139, 1⟩) (by decide)
        simpa only [emit, List.map_cons, List.map_nil, total, on, show cell r.cur 3 = 1 from live.live,
          Fin.one_mul] using sent
      obtain ⟨redBound, reduces⟩ := routing.ranked (bus := 20) (pre := [cell r.cur 13, cell r.cur 100])
        (by decide) asked
      have redLt := rank_lt redBound
        (live.bound (s := ⟨c 3 *ₑ c 139, k (-1) +ₑ c 109 +ₑ (c 140 *ₑ k (-1)), 141, 142⟩) (by decide)
          active)
      have red := below.red (Nat.lt_trans redLt before) reduces
      change Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 13)) (readExpr d traces (cell r.cur 100)) at red
      rw [target] at red
      exact .inr red
  · rw [level]
    exact reads.leq (live.request (bus := 22) (message := [c 77, k 0, c 84, k 0, c 143]) (by decide))
  · exact reads.strips (live.request (bus := 79) (message := [c 4, c 4]) (by decide))
  · rw [level, set.level]
    exact Levels.Predicates.pos_of_request store.batch set.levelRows set.predicates
      (live.request (bus := 17) (message := [c 84]) (by decide))

end VLean.K.Family.Constructors
