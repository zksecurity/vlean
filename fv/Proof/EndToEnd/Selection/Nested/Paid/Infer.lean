import Proof.K.AxiomSets.Prior.Nested.Infer
import Proof.EndToEnd.Selection.Literal.Terms

/-! The literals of a term that a nested certificate types. The inference row
of a literal requests the slot of its type from the view of the certificate on
bus 248. The other rows pass to premises of smaller height, as they do for the
constants in `Proof.K.AxiomSets.Prior.Nested.Infer`. So a literal in an
inferred term comes with a request on bus 248 for the same certificate. -/

set_option autoImplicit false
set_option maxRecDepth 4096
namespace VLean.EndToEnd.Selection.Nested.Paid
open Swirl CoreSoundness Core.Families.Nested.PublicCheck
open K K.Expressions K.Nested
open K.Judgment.Normal (Active provider_of_request)
open K.Nested.Infer hiding AtHeight infer_step lams_step
open K.Nested.Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-! ## Terms -/

/-- Each natural literal of the term gives `N` and each string literal gives
`S`. The type that a free variable carries is excluded. -/
def LitsIn (N S : Prop) : ConLeche.Expr → Prop
  | .lit (.natVal _) => N
  | .lit (.strVal _) => S
  | .app a b | .lam a b | .forallE a b => LitsIn N S a ∧ LitsIn N S b
  | .letE t v b => LitsIn N S t ∧ LitsIn N S v ∧ LitsIn N S b
  | .proj _ _ t => LitsIn N S t
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ => True

theorem lits_of_instantiate1 (N S : Prop) (x : ConLeche.Expr) :
    ∀ (e : ConLeche.Expr) (depth : Nat), LitsIn N S (e.instantiate1 x depth) → LitsIn N S e := by
  intro e
  induction e <;> intro depth h <;> simp_all [ConLeche.Expr.instantiate1, LitsIn] <;> grind

theorem lits_of_instantiateList (N S : Prop) (xs : List ConLeche.Expr) :
    ∀ (e : ConLeche.Expr) (depth : Nat), LitsIn N S (e.instantiateList xs depth) → LitsIn N S e := by
  intro e
  induction e <;> intro depth h <;> simp_all [ConLeche.Expr.instantiateList, LitsIn] <;> grind

/-- The literals of a closed term are those of its translation. -/
theorem safe_of_lits {s : Core.Environment} {N S : Prop} (nat : N → Literal.NatPaid s)
    (str : S → Literal.StringPaid s) {names : Names} {index : Nat → Nat} {e : VLean.Expr}
    (closed : e.fvb = 0) (h : LitsIn N S (term names index e)) : Literal.Safe s e := by
  induction e <;> simp_all [term, LitsIn, Literal.Safe, VLean.Expr.fvb]

/-- The instantiation of universe parameters does not change the literals. -/
theorem safe_of_subst {s : Core.Environment} (lookup : Nat → Option Level) {e : VLean.Expr}
    (h : Literal.Safe s (K.Nested.Substitution.substExpr lookup e)) : Literal.Safe s e := by
  induction e <;> simp_all [K.Nested.Substitution.substExpr, Literal.Safe]

/-! ## Inference rows -/

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {block first b h : F}

/-- The certificate requests the slot of a literal type: 0 for natural
numbers and 1 for strings. -/
def Asked (events : List Event) (block first kind : F) : Prop :=
  ∃ id, ((248, [block, first, kind, id]), (1 : F)) ∈ events

/-- Each literal of the stored term `e` has its request. -/
def Lits (events : List Event) (d : Decoders) (traces : List (Option Trace)) (block first e : F) : Prop :=
  LitsIn (Asked events block first 0) (Asked events block first 1) (readTerm indexNames d traces e)

/-- The literals in the subject of each inference request at a height have
their requests. -/
structure AtHeight (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first b h : F) : Prop where
  infer : ∀ {depth e ty}, Unit events 253 [block, first, b, h, depth, e, ty] →
    Lits events d traces block first e
  lams : ∀ {depth vs e ds j ty}, Unit events 419 [block, first, b, h, depth, vs, e, ds, j, ty] →
    Lits events d traces block first e

theorem infer_step (store : Judgment.Application.Store key params pvs heights traces events d)
    (one : K.Nested.Shift.checkOne key = true) (checked : checkInfer key = true)
    (below : ∀ {h'}, h'.val < h.val → AtHeight events d traces block first b h')
    {depth e ty : F} (sent : Unit events 253 [block, first, b, h, depth, e, ty]) :
    Lits events d traces block first e := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch checked (by decide : 253 ≠ 2) sent
  simp only [inferMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    change [_, _, _, _, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  · -- a sort
    obtain ⟨_, src, tag, _⟩ := Apps.expr_at store live (start := 69) (by decide)
    simp only [Lits, readTerm, src, construct, tag, live.column (col := 70) (rhs := k 2) (by decide), total]
    trivial
  · -- a free variable
    obtain ⟨_, src, tag, _⟩ := Apps.expr_at store live (start := 30) (by decide)
    simp only [Lits, readTerm, src, construct, tag, live.column (col := 31) (rhs := k 1) (by decide), total]
    trivial
  · -- a constant
    obtain ⟨_, src, tag, _⟩ := Apps.expr_at store live (start := 62) (by decide)
    simp only [Lits, readTerm, src, construct, tag, live.column (col := 63) (rhs := k 3) (by decide), total]
    trivial
  · -- an application
    obtain ⟨_, src, tag, fst, snd, _⟩ := Apps.expr_at store live (start := 57) (by decide)
    simp only [Lits, readTerm, src, construct, tag, fst, snd,
      live.column (col := 58) (rhs := k 4) (by decide), live.column (col := 59) (rhs := c 66) (by decide),
      live.column (col := 60) (rhs := c 17) (by decide), total]
    exact ⟨(below (below_at live (lo := 137) (parent := 78) (by decide) (by decide) (by decide))).infer
        (live.request (bus := 253) (message := [c 29, c 75, c 26, c 84, c 45, c 66, c 111]) (by decide)),
      (below (below_at live (lo := 141) (parent := 78) (by decide) (by decide) (by decide))).infer
        (live.request (bus := 253) (message := [c 29, c 75, c 26, c 81, c 45, c 17, c 102]) (by decide))⟩
  · -- a product
    have body := (below (below_at live (lo := 179) (parent := 65) (by decide) (by decide) (by decide))).infer
      (live.request (bus := 253) (message := [c 25, c 62, c 22, c 74, .add (k 1) (c 41), c 87, c 126]) (by decide))
    have opened := K.Nested.Shift.npInst1_of_request store one indexNames
      (live.request (bus := 165) (message := [c 32, c 158, k 0, c 87]) (by decide))
    simp only [Lits, total] at body opened
    rw [opened] at body
    rw [Lits, forall_at indexNames store live (start := 53) (dom := 44) (body := 32)
      (by decide) (by decide) (by decide) (by decide)]
    exact ⟨(below (below_at live (lo := 175) (parent := 65) (by decide) (by decide) (by decide))).infer
        (live.request (bus := 253) (message := [c 25, c 62, c 22, c 68, c 41, c 44, c 117]) (by decide)),
      lits_of_instantiate1 _ _ _ _ _ body⟩
  · -- a function
    have body := (below (below_at live (lo := 189) (parent := 108) (by decide) (by decide) (by decide))).infer
      (live.request (bus := 253) (message := [c 59, c 105, c 56, c 117, .add (k 1) (c 84), c 120, c 141]) (by decide))
    have opened := K.Nested.Shift.npInst1_of_request store one indexNames
      (live.request (bus := 165) (message := [c 66, c 168, k 0, c 120]) (by decide))
    simp only [Lits, total] at body opened
    rw [opened] at body
    rw [Lits, lam_at indexNames store live (start := 96) (dom := 87) (body := 66)
      (by decide) (by decide) (by decide) (by decide)]
    exact ⟨(below (below_at live (lo := 185) (parent := 108) (by decide) (by decide) (by decide))).infer
        (live.request (bus := 253) (message := [c 59, c 105, c 56, c 111, c 84, c 87, c 150]) (by decide)),
      lits_of_instantiate1 _ _ _ _ _ body⟩
  · -- a `let`
    have body := (below (below_at live (lo := 185) (parent := 90) (by decide) (by decide) (by decide))).infer
      (live.request (bus := 253) (message := [c 59, c 87, c 56, c 93, c 75, c 105, c 153]) (by decide))
    have opened := K.Nested.Shift.npInst1_of_request store one indexNames
      (live.request (bus := 165) (message := [c 66, c 162, k 0, c 105]) (by decide))
    simp only [Lits, total] at body opened
    rw [opened] at body
    obtain ⟨_, src, tag, fst, snd, third⟩ := Apps.expr_at store live (start := 78) (by decide)
    simp only [Lits, readTerm, src, construct, tag, fst, snd, third,
      live.column (col := 79) (rhs := k 7) (by decide), live.column (col := 80) (rhs := c 126) (by decide),
      live.column (col := 81) (rhs := c 162) (by decide), live.column (col := 82) (rhs := c 66) (by decide), total]
    exact ⟨(below (below_at live (lo := 179) (parent := 90) (by decide) (by decide) (by decide))).infer
        (live.request (bus := 253) (message := [c 59, c 87, c 56, c 96, c 75, c 126, c 135]) (by decide)),
      (below (below_at live (lo := 183) (parent := 90) (by decide) (by decide) (by decide))).infer
        (live.request (bus := 253) (message := [c 59, c 87, c 56, c 102, c 75, c 162, c 144]) (by decide)),
      lits_of_instantiate1 _ _ _ _ _ body⟩
  · -- a natural literal
    obtain ⟨_, src, tag, _⟩ := Apps.expr_at store live (start := 69) (by decide)
    simp only [Lits, readTerm, src, construct, tag, live.column (col := 70) (rhs := k 9) (by decide), total,
      Core.Primitive.Literal.expr]
    exact ⟨_, live.request (bus := 248) (message := [c 59, c 78, k 0, c 84]) (by decide)⟩
  · -- a string literal
    obtain ⟨_, src, tag, _⟩ := Apps.expr_at store live (start := 69) (by decide)
    simp only [Lits, readTerm, src, construct, tag, live.column (col := 70) (rhs := k 10) (by decide), total]
    exact ⟨_, live.request (bus := 248) (message := [c 59, c 78, k 1, c 84]) (by decide)⟩
  · -- a telescope of functions
    exact (below (below_at live (lo := 119) (parent := 88) (by decide) (by decide) (by decide))).lams
      (live.request (bus := 419) (message := [c 59, c 85, c 56, c 91, c 66, c 112, c 76, c 69, k 0, c 94]) (by decide))

theorem lams_step (store : Judgment.Application.Store key params pvs heights traces events d)
    (list : ∀ {e xs out : F}, Unit events 166 [e, xs, 0, out] → readTerm indexNames d traces out =
      (readTerm indexNames d traces e).instantiateList (readTerms indexNames d traces xs))
    (checked : checkLams key = true)
    (below : ∀ {h'}, h'.val < h.val → AtHeight events d traces block first b h')
    {depth vs e ds j ty : F} (sent : Unit events 419 [block, first, b, h, depth, vs, e, ds, j, ty]) :
    Lits events d traces block first e := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch checked (by decide : 419 ≠ 2) sent
  simp only [lamsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    change [_, _, _, _, _, _, _, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  · have body := (below (below_at live (lo := 122) (parent := 88) (by decide) (by decide) (by decide))).infer
      (live.request (bus := 253) (message := [c 59, c 85, c 56, c 91, c 66, c 97, c 106]) (by decide))
    have opened := list (live.request (bus := 166) (message := [c 76, c 115, k 0, c 97]) (by decide))
    simp only [Lits, total] at body opened
    rw [opened] at body
    exact lits_of_instantiateList _ _ _ _ _ body
  · have domain := (below (below_at live (lo := 168) (parent := 67) (by decide) (by decide) (by decide))).infer
      (live.request (bus := 253) (message := [c 20, c 64, c 17, c 70, c 36, c 39, c 124]) (by decide))
    have opened := list (live.request (bus := 166) (message := [c 99, c 142, k 0, c 39]) (by decide))
    simp only [Lits, total] at domain opened
    rw [opened] at domain
    rw [Lits, lam_at indexNames store live (start := 55) (dom := 99) (body := 27)
      (by decide) (by decide) (by decide) (by decide)]
    exact ⟨lits_of_instantiateList _ _ _ _ _ domain,
      (below (below_at live (lo := 158) (parent := 67) (by decide) (by decide) (by decide))).lams
        (live.request (bus := 419) (message :=
          [c 20, c 64, c 17, c 76, .add (k 1) (c 36), c 82, c 27, c 48, .add (k 1) (c 79), c 133]) (by decide))⟩

/-- **The literals of a certificate.** Each literal in a term that the
certificate types has its request on bus 248. -/
theorem lits_atHeight (store : Judgment.Application.Store key params pvs heights traces events
      (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : K.Nested.Infer.checkInventory key = true) :
    AtHeight events (Arrays.withLevels d traces) traces block first b h := by
  obtain ⟨⟨inferChecked, lamsChecked⟩, _⟩ :=
    (Bool.and_eq_true_iff.mp inventory).imp_left Bool.and_eq_true_iff.mp
  induction rank : h.val using Nat.strong_induction_on generalizing h with
  | ind _ ih =>
    have below {h' : F} (lt : h'.val < h.val) :
        AtHeight events (Arrays.withLevels d traces) traces block first b h' := ih _ (rank ▸ lt) rfl
    exact ⟨infer_step store checks.one inferChecked below,
      lams_step store (fun sent => K.Nested.ArrayOps.npInstL_of_request store checks.list checks.get
        checks.take checks.reverse checks.concat indexNames sent) lamsChecked below⟩

/-- A closed term that the certificate types is safe in each context that pays
for the literal requests of the certificate. -/
theorem safe_of_infer {s : Core.Environment}
    (store : Judgment.Application.Store key params pvs heights traces events d)
    (level : d.readLevel = Levels.read traces) (levels : d.readLevels = Arrays.readLevels traces)
    (checks : HelperChecks key) (inventory : K.Nested.Infer.checkInventory key = true)
    (nat : Asked events block first 0 → Literal.NatPaid s)
    (str : Asked events block first 1 → Literal.StringPaid s) {depth e ty : F}
    (closed : (readExpr d traces e).fvb = 0)
    (sent : Unit events 253 [block, first, b, h, depth, e, ty]) :
    Literal.Safe s (readExpr d traces e) := by
  have same : Arrays.withLevels d traces = d := K.Nested.Typing.withLevels_eq level levels
  rw [← same] at store closed ⊢
  exact safe_of_lits nat str closed ((lits_atHeight store checks inventory).infer sent)

end VLean.EndToEnd.Selection.Nested.Paid
