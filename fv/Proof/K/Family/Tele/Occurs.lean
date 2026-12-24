import Proof.K.Family.Tele.Inventory

/-! Requests on bus 47 of AIR 219 denote the structural relation `Occurs`.
The membership tests at constants use the interpretation of bus 46, whose
only premise concerns the pairs of slots that the tests compare. -/

set_option autoImplicit false
namespace VLean.K.Family.Tele
open Swirl Expressions Core
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (Member on eq need)
open scoped Nested.Occur
open Nested.Occur (bit or2_of_live or3_of_live kind_of_live SlotTests)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem bit_zero {b : Bool} (h : (0 : F) = bit b) : b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

/-- An application, function or product node of the occurrence scan. -/
private theorem node_children (store : Store key params pvs heights traces events d)
    {sel : Nat} {tag : F} {r : Frame} (live : Active params events (occursNode sel tag) r)
    {shape : Expr → Expr → Expr}
    (read : ∀ row id, cell row 9 = tag →
      construct d (readExpr d traces) id row =
        shape (readExpr d traces (cell row 10)) (readExpr d traces (cell row 11))) :
    readExpr d traces (cell r.cur 45) =
      shape (readExpr d traces (cell r.cur 17)) (readExpr d traces (cell r.cur 26)) := by
  obtain ⟨row, src, ht, hx, hy, _⟩ := Nested.Apps.expr_at store live (start := 45)
    (List.mem_cons_self ..)
  have tagAt := kind_of_live live (start := 45) (tag := tag) (List.mem_cons_self ..)
  have x := live.column (col := 47) (rhs := c 17) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have y := live.column (col := 48) (rhs := c 26)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  rw [src, read row _ (ht.trans tagAt), hx, hy, x, y]
  simp only [total]

theorem occurs_of_request (store : Store key params pvs heights traces events d)
    (checked : checkOccurs key = true) (member : Nested.Occur.checkIndMember key = true)
    (tests : SlotTests params events d) {e xs b : F}
    (sent : ((47, [e, xs, b]), (1 : F)) ∈ events) :
    ∃ b', b = bit b' ∧ Occurs (readExpr d traces e) (Arrays.readArray d traces xs) b' := by
  induction rank : sizeOf (readExpr d traces e) using Nat.strong_induction_on generalizing e b with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 47 ≠ 2) sent
    simp only [occursMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    have binary {sel : Nat} {tag : F} {shape : Expr → Expr → Expr}
        (own : Active params events (occursNode sel tag) r)
        (same : (occursNode sel tag).message.map (total params r) = [e, xs, b])
        (read : ∀ row id, cell row 9 = tag → construct d (readExpr d traces) id row =
          shape (readExpr d traces (cell row 10)) (readExpr d traces (cell row 11)))
        (smaller : ∀ x y, sizeOf x < sizeOf (shape x y) ∧ sizeOf y < sizeOf (shape x y))
        (rule : ∀ x y block l r, Occurs x block l → Occurs y block r →
          Occurs (shape x y) block (l || r)) :
        ∃ b', b = bit b' ∧ Occurs (readExpr d traces e) (Arrays.readArray d traces xs) b' := by
      simp only [occursNode, occursRow, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at same
      obtain ⟨rfl, rfl, rfl⟩ := same
      have src := node_children store own read
      have size := smaller (readExpr d traces (cell r.cur 17)) (readExpr d traces (cell r.cur 26))
      rw [← src] at size
      obtain ⟨l, hl, left⟩ := ih _ (rank ▸ size.1)
        (own.request (bus := 47) (message := [c 17, c 38, c 54]) (by simp [occursNode, occursRow])) rfl
      obtain ⟨u, hu, right⟩ := ih _ (rank ▸ size.2)
        (own.request (bus := 47) (message := [c 26, c 38, c 57]) (by simp [occursNode, occursRow])) rfl
      refine ⟨l || u, or2_of_live own (product := 60)
        (fun z hz => by simp only [occursNode, occursRow, List.mem_append]; exact .inr hz) hl hu, ?_⟩
      rw [src]
      exact rule _ _ _ _ _ left right
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact binary live message (shape := .app)
        (fun row id h => by simp [construct, h]) (fun x y => by simp; omega)
        (fun _ _ _ _ _ => .occurs_app _ _ _ _ _)
    · simp only [occursConst, occursRow, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      read_node 3 at 51 with store, live as src
      have slot := live.column (col := 53) (rhs := c 27) (by decide)
      obtain ⟨hit, chain⟩ := Nested.Occur.membership_of_tests store member tests
        (live.request (bus := 46) (message := [c 27, c 20, c 17]) (by decide))
      simp only [total] at slot hit chain
      refine ⟨_, hit, ?_⟩
      rw [src, slot]
      exact .occurs_const _ _ _ _ chain
    · exact binary live message (shape := .lam)
        (fun row id h => by simp [construct, h]) (fun x y => by simp; omega)
        (fun _ _ _ _ _ => .occurs_lam _ _ _ _ _)
    · simp only [occursLeaf, occursRow, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      have t0 := live.test (value := c 25) (bit := 33) (inverse := 34) (by decide)
      have t1 := live.tag (col := 25) (tag := 1) (bit := 35) (inverse := 36) (by decide)
      have t2 := live.tag (col := 25) (tag := 2) (bit := 37) (inverse := 38) (by decide)
      have t9 := live.tag (col := 25) (tag := 9) (bit := 39) (inverse := 40) (by decide)
      have t10 := live.tag (col := 25) (tag := 10) (bit := 41) (inverse := 42) (by decide)
      have sum := live.poly (e := .sub (.add (.add (.add (.add (c 33) (c 35)) (c 37)) (c 39)) (c 41))
        (k 1)) (by decide)
      obtain ⟨row, src, ht, _⟩ := Nested.Apps.expr_at store live (start := 24) (by decide)
      refine ⟨false, rfl, ?_⟩
      have tag : cell r.cur 25 = 0 ∨ cell r.cur 25 = 1 ∨ cell r.cur 25 = 2 ∨ cell r.cur 25 = 9 ∨
          cell r.cur 25 = 10 := by
        by_contra! none
        obtain ⟨n0, n1, n2, n9, n10⟩ := none
        simp only [total, n0, ite_false] at t0
        simp only [total, t0, t1.2 n1, t2.2 n2, t9.2 n9, t10.2 n10] at sum
        exact absurd sum (by decide)
      rw [src]
      refine .occurs_leaf _ _ ?_
      rcases tag with tag | tag | tag | tag | tag <;>
        simp [construct, ht, tag, Core.Primitive.Literal.expr, occurrenceLeaf]
    · simp only [occursProj, occursRow, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      read_node 8 at 27 with store, live as src
      obtain ⟨b', hb, target⟩ := ih _ (rank ▸ (by simp [src, total]))
        (live.request (bus := 47) (message := [c 31, c 20, c 17]) (by decide)) rfl
      refine ⟨b', hb, ?_⟩
      rw [src]
      exact .occurs_proj _ _ _ _ _ target
    · simp only [occursLet, occursRow, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      read_node 7 at 45 with store, live as src
      have a := live.column (col := 47) (rhs := c 17) (by decide)
      have v := live.column (col := 48) (rhs := c 60) (by decide)
      have body := live.column (col := 49) (rhs := c 26) (by decide)
      simp only [total] at a v body
      rw [a, v, body] at src
      obtain ⟨b1, h1, o1⟩ := ih _ (rank ▸ (by simp [src, total]; omega))
        (live.request (bus := 47) (message := [c 17, c 38, c 54]) (by decide)) rfl
      obtain ⟨b2, h2, o2⟩ := ih _ (rank ▸ (by simp [src, total]))
        (live.request (bus := 47) (message := [c 26, c 38, c 57]) (by decide)) rfl
      obtain ⟨b3, h3, o3⟩ := ih _ (rank ▸ (by simp [src, total]; omega))
        (live.request (bus := 47) (message := [c 60, c 38, c 69]) (by decide)) rfl
      refine ⟨b1 || b2 || b3, or3_of_live live (p := 72) (q := 73)
        (fun z hz => by simp only [occursLet, occursRow, List.mem_append]; exact .inr hz) h1 h2 h3, ?_⟩
      rw [src]
      exact .occurs_let _ _ _ _ _ _ _ o1 o2 o3
    · exact binary live message (shape := .pi)
        (fun row id h => by simp [construct, h]) (fun x y => by simp; omega)
        (fun _ _ _ _ _ => .occurs_pi _ _ _ _ _)

/-- The telescope and the formation rule ask only for the absence of the block. -/
theorem absent_of_request (store : Store key params pvs heights traces events d)
    (checked : checkOccurs key = true) (member : Nested.Occur.checkIndMember key = true)
    (tests : SlotTests params events d) {e xs : F}
    (sent : ((47, [e, xs, 0]), (1 : F)) ∈ events) :
    Occurs (readExpr d traces e) (Arrays.readArray d traces xs) false := by
  obtain ⟨b, zero, occurs⟩ := occurs_of_request store checked member tests sent
  exact bit_zero zero ▸ occurs

/-! ### The block's slots are all that matters -/

/-- Arrays with the same slots, whatever their universe arguments. -/
inductive SameSlots : List Expr → List Expr → Prop
  | nil : SameSlots [] []
  | snoc {p q : List Expr} (rest : SameSlots p q) (s : Nat) (us vs : List Level) :
      SameSlots (p ++ [.const s us]) (q ++ [.const s vs])

theorem _root_.VLean.Core.IndMember.of_sameSlots {p q : List Expr} (same : SameSlots p q) {s : Nat} {b : Bool}
    (h : IndMember s p b) : IndMember s q b := by
  induction same generalizing b with
  | nil => exact h
  | snoc rest t us vs ih =>
    generalize whole : (_ ++ [Expr.const t us] : List Expr) = xs at h
    cases h with
    | ind_member_nil => simp at whole
    | ind_member_snoc entry ws _ _ prev =>
      obtain ⟨rfl, last⟩ := List.append_inj' whole rfl
      cases last
      exact .ind_member_snoc _ _ _ _ _ (ih prev)

/-- An occurrence scan depends only on the slots of the block. The stored
block has its constants without universes, while the block of the family
relations applies them to its own parameters. -/
theorem _root_.VLean.Core.Occurs.of_sameSlots {p q : List Expr} (same : SameSlots p q) {e : Expr} {b : Bool}
    (h : Occurs e p b) : Occurs e q b := by
  induction h with
  | occurs_leaf e _ leaf => exact .occurs_leaf e _ leaf
  | occurs_const _ _ _ _ member => exact .occurs_const _ _ _ _ (member.of_sameSlots same)
  | occurs_proj _ _ _ _ _ _ ih => exact .occurs_proj _ _ _ _ _ (ih same)
  | occurs_app _ _ _ _ _ _ _ x y => exact .occurs_app _ _ _ _ _ (x same) (y same)
  | occurs_lam _ _ _ _ _ _ _ x y => exact .occurs_lam _ _ _ _ _ (x same) (y same)
  | occurs_pi _ _ _ _ _ _ _ x y => exact .occurs_pi _ _ _ _ _ (x same) (y same)
  | occurs_let _ _ _ _ _ _ _ _ _ _ x y z => exact .occurs_let _ _ _ _ _ _ _ (x same) (y same) (z same)

end VLean.K.Family.Tele
