import Proof.K.Nested.Typing.Judgments
import Proof.Families.NestedPublicLookup
import Proof.TermAdmission.PublicSupport

/-! The constants of a term that a nested certificate types. An inference row
answers bus 253 at the height of its request, and each premise has a smaller
height. The row of a constant reads its slot from the view of the certificate
on bus 240. So each constant of the term is a slot that the view provides.
This needs no meaning of the view and no typing judgment. A bound variable is
opened at a fresh variable or at the value of a `let`, and the constants of a
body remain in the opened body. No row infers a projection, so a certified term
has none and its references are its constants. -/

set_option autoImplicit false
set_option maxRecDepth 4096
namespace VLean.K.AxiomSets.Prior.Nested
open Swirl CoreSoundness Core.Families.Nested Core.Families.Nested.PublicCheck
open Expressions hiding References
open TermAdmission (References)
open Judgment.Normal (Active provider_of_request)
open VLean.K.Nested
open K.Nested.Infer hiding AtHeight infer_step lams_step
open K.Nested.Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-! ## Terms -/

/-- The constants of the term are in `Q`, and it has no projection. The type
that a free variable carries is excluded. -/
def ConstsIn (Q : ConLeche.Name → Prop) : ConLeche.Expr → Prop
  | .const n _ => Q n
  | .proj _ _ _ => False
  | .app a b | .lam a b | .forallE a b => ConstsIn Q a ∧ ConstsIn Q b
  | .letE t v b => ConstsIn Q t ∧ ConstsIn Q v ∧ ConstsIn Q b
  | .bvar _ | .fvar _ _ | .sort _ | .lit _ => True

theorem consts_of_instantiate1 (Q : ConLeche.Name → Prop) (x : ConLeche.Expr) :
    ∀ (e : ConLeche.Expr) (depth : Nat), ConstsIn Q (e.instantiate1 x depth) → ConstsIn Q e := by
  intro e
  induction e <;> intro depth h <;> simp_all only [ConLeche.Expr.instantiate1, ConstsIn]
  case app f a hf ha => exact ⟨hf _ h.1, ha _ h.2⟩
  case lam a b ha hb => exact ⟨ha _ h.1, hb _ h.2⟩
  case forallE a b ha hb => exact ⟨ha _ h.1, hb _ h.2⟩
  case letE t x b ht hx hb => exact ⟨ht _ h.1, hx _ h.2.1, hb _ h.2.2⟩

theorem consts_of_instantiateList (Q : ConLeche.Name → Prop) (xs : List ConLeche.Expr) :
    ∀ (e : ConLeche.Expr) (depth : Nat), ConstsIn Q (e.instantiateList xs depth) → ConstsIn Q e := by
  intro e
  induction e <;> intro depth h <;> simp_all only [ConLeche.Expr.instantiateList, ConstsIn]
  case app f a hf ha => exact ⟨hf _ h.1, ha _ h.2⟩
  case lam a b ha hb => exact ⟨ha _ h.1, hb _ h.2⟩
  case forallE a b ha hb => exact ⟨ha _ h.1, hb _ h.2⟩
  case letE t x b ht hx hb => exact ⟨ht _ h.1, hx _ h.2.1, hb _ h.2.2⟩

/-- The references of a closed term are the slots that its translation names. -/
theorem references_of_consts {P : Nat → Prop} {e : VLean.Expr} (closed : e.fvb = 0)
    (h : ConstsIn (fun n => ∃ i, n = indexNames.constant i ∧ P i) (term indexNames id e)) :
    References P e := by
  induction e <;> simp_all [term, ConstsIn, References, VLean.Expr.fvb]
  case const i us =>
    obtain ⟨j, same, holds⟩ := h
    exact FamilySoundness.NestedPublicSourceCertificate.indexNames_constant_inj same ▸ holds

/-- The instantiation of universe parameters does not change the slots. -/
theorem references_of_subst {P : Nat → Prop} (lookup : Nat → Option Level) {e : VLean.Expr}
    (h : References P (K.Nested.Substitution.substExpr lookup e)) : References P e := by
  induction e <;> simp_all [K.Nested.Substitution.substExpr, References]

theorem fvb_subst (lookup : Nat → Option Level) (e : VLean.Expr) :
    (K.Nested.Substitution.substExpr lookup e).fvb = e.fvb := by
  induction e <;> simp_all [K.Nested.Substitution.substExpr, VLean.Expr.fvb]

/-! ## Inference rows -/

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {block first b h : F}

/-- The slot is one that the view of the certificate provides to a reader. -/
def Viewed (events : List Event) (d : Decoders) (block first : F) (i : Nat) : Prop :=
  ∃ lvl slot arity ty, Unit events 240 [block, first, lvl, slot, arity, ty] ∧ d.slot slot = i

/-- The constants of the stored term `e` are slots of the view. -/
def Names (events : List Event) (d : Decoders) (traces : List (Option Trace)) (block first e : F) : Prop :=
  ConstsIn (fun n => ∃ i, n = indexNames.constant i ∧ Viewed events d block first i)
    (readTerm indexNames d traces e)

/-- The subject of each inference request at a height names only slots of the view. -/
structure AtHeight (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first b h : F) : Prop where
  infer : ∀ {depth e ty}, Unit events 253 [block, first, b, h, depth, e, ty] →
    Names events d traces block first e
  lams : ∀ {depth vs e ds j ty}, Unit events 419 [block, first, b, h, depth, vs, e, ds, j, ty] →
    Names events d traces block first e

theorem infer_step (store : Judgment.Application.Store key params pvs heights traces events d)
    (one : K.Nested.Shift.checkOne key = true) (checked : checkInfer key = true)
    (below : ∀ {h'}, h'.val < h.val → AtHeight events d traces block first b h')
    {depth e ty : F} (sent : Unit events 253 [block, first, b, h, depth, e, ty]) :
    Names events d traces block first e := by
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
    simp only [Names, readTerm, src, construct, tag, live.column (col := 70) (rhs := k 2) (by decide), total]
    trivial
  · -- a free variable
    obtain ⟨_, src, tag, _⟩ := Apps.expr_at store live (start := 30) (by decide)
    simp only [Names, readTerm, src, construct, tag, live.column (col := 31) (rhs := k 1) (by decide), total]
    trivial
  · -- a constant
    obtain ⟨_, src, tag, slot, _⟩ := Apps.expr_at store live (start := 62) (by decide)
    simp only [Names, readTerm, src, construct, tag, slot, live.column (col := 63) (rhs := k 3) (by decide),
      live.column (col := 64) (rhs := c 35) (by decide), total]
    exact ⟨_, rfl, _, _, _, _,
      live.request (bus := 240) (message := [c 28, c 71, c 77, c 35, c 22, c 92]) (by decide), rfl⟩
  · -- an application
    obtain ⟨_, src, tag, fst, snd, _⟩ := Apps.expr_at store live (start := 57) (by decide)
    simp only [Names, readTerm, src, construct, tag, fst, snd,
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
    simp only [Names, total] at body opened
    rw [opened] at body
    rw [Names, forall_at indexNames store live (start := 53) (dom := 44) (body := 32)
      (by decide) (by decide) (by decide) (by decide)]
    exact ⟨(below (below_at live (lo := 175) (parent := 65) (by decide) (by decide) (by decide))).infer
        (live.request (bus := 253) (message := [c 25, c 62, c 22, c 68, c 41, c 44, c 117]) (by decide)),
      consts_of_instantiate1 _ _ _ _ body⟩
  · -- a function
    have body := (below (below_at live (lo := 189) (parent := 108) (by decide) (by decide) (by decide))).infer
      (live.request (bus := 253) (message := [c 59, c 105, c 56, c 117, .add (k 1) (c 84), c 120, c 141]) (by decide))
    have opened := K.Nested.Shift.npInst1_of_request store one indexNames
      (live.request (bus := 165) (message := [c 66, c 168, k 0, c 120]) (by decide))
    simp only [Names, total] at body opened
    rw [opened] at body
    rw [Names, lam_at indexNames store live (start := 96) (dom := 87) (body := 66)
      (by decide) (by decide) (by decide) (by decide)]
    exact ⟨(below (below_at live (lo := 185) (parent := 108) (by decide) (by decide) (by decide))).infer
        (live.request (bus := 253) (message := [c 59, c 105, c 56, c 111, c 84, c 87, c 150]) (by decide)),
      consts_of_instantiate1 _ _ _ _ body⟩
  · -- a `let`
    have body := (below (below_at live (lo := 185) (parent := 90) (by decide) (by decide) (by decide))).infer
      (live.request (bus := 253) (message := [c 59, c 87, c 56, c 93, c 75, c 105, c 153]) (by decide))
    have opened := K.Nested.Shift.npInst1_of_request store one indexNames
      (live.request (bus := 165) (message := [c 66, c 162, k 0, c 105]) (by decide))
    simp only [Names, total] at body opened
    rw [opened] at body
    obtain ⟨_, src, tag, fst, snd, third⟩ := Apps.expr_at store live (start := 78) (by decide)
    simp only [Names, readTerm, src, construct, tag, fst, snd, third,
      live.column (col := 79) (rhs := k 7) (by decide), live.column (col := 80) (rhs := c 126) (by decide),
      live.column (col := 81) (rhs := c 162) (by decide), live.column (col := 82) (rhs := c 66) (by decide), total]
    exact ⟨(below (below_at live (lo := 179) (parent := 90) (by decide) (by decide) (by decide))).infer
        (live.request (bus := 253) (message := [c 59, c 87, c 56, c 96, c 75, c 126, c 135]) (by decide)),
      (below (below_at live (lo := 183) (parent := 90) (by decide) (by decide) (by decide))).infer
        (live.request (bus := 253) (message := [c 59, c 87, c 56, c 102, c 75, c 162, c 144]) (by decide)),
      consts_of_instantiate1 _ _ _ _ body⟩
  · -- a natural literal
    obtain ⟨_, src, tag, _⟩ := Apps.expr_at store live (start := 69) (by decide)
    simp only [Names, readTerm, src, construct, tag, live.column (col := 70) (rhs := k 9) (by decide), total]
    trivial
  · -- a string literal
    obtain ⟨_, src, tag, _⟩ := Apps.expr_at store live (start := 69) (by decide)
    simp only [Names, readTerm, src, construct, tag, live.column (col := 70) (rhs := k 10) (by decide), total]
    trivial
  · -- a telescope of functions
    exact (below (below_at live (lo := 119) (parent := 88) (by decide) (by decide) (by decide))).lams
      (live.request (bus := 419) (message := [c 59, c 85, c 56, c 91, c 66, c 112, c 76, c 69, k 0, c 94]) (by decide))

theorem lams_step (store : Judgment.Application.Store key params pvs heights traces events d)
    (list : ∀ {e xs out : F}, Unit events 166 [e, xs, 0, out] → readTerm indexNames d traces out =
      (readTerm indexNames d traces e).instantiateList (readTerms indexNames d traces xs))
    (checked : checkLams key = true)
    (below : ∀ {h'}, h'.val < h.val → AtHeight events d traces block first b h')
    {depth vs e ds j ty : F} (sent : Unit events 419 [block, first, b, h, depth, vs, e, ds, j, ty]) :
    Names events d traces block first e := by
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
    simp only [Names, total] at body opened
    rw [opened] at body
    exact consts_of_instantiateList _ _ _ _ body
  · have domain := (below (below_at live (lo := 168) (parent := 67) (by decide) (by decide) (by decide))).infer
      (live.request (bus := 253) (message := [c 20, c 64, c 17, c 70, c 36, c 39, c 124]) (by decide))
    have opened := list (live.request (bus := 166) (message := [c 99, c 142, k 0, c 39]) (by decide))
    simp only [Names, total] at domain opened
    rw [opened] at domain
    rw [Names, lam_at indexNames store live (start := 55) (dom := 99) (body := 27)
      (by decide) (by decide) (by decide) (by decide)]
    exact ⟨consts_of_instantiateList _ _ _ _ domain,
      (below (below_at live (lo := 158) (parent := 67) (by decide) (by decide) (by decide))).lams
        (live.request (bus := 419) (message :=
          [c 20, c 64, c 17, c 76, .add (k 1) (c 36), c 82, c 27, c 48, .add (k 1) (c 79), c 133]) (by decide))⟩

/-- **The subjects of a certificate.** A term that the certificate types names
only slots that its view provides. -/
theorem names_atHeight (store : Judgment.Application.Store key params pvs heights traces events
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

/-- A closed term that the certificate types refers only to slots of its view. -/
theorem references_of_infer (store : Judgment.Application.Store key params pvs heights traces events d)
    (level : d.readLevel = Levels.read traces) (levels : d.readLevels = Arrays.readLevels traces)
    (checks : HelperChecks key) (inventory : K.Nested.Infer.checkInventory key = true) {depth e ty : F}
    (closed : (readExpr d traces e).fvb = 0)
    (sent : Unit events 253 [block, first, b, h, depth, e, ty]) :
    References (Viewed events d block first) (readExpr d traces e) := by
  have same : Arrays.withLevels d traces = d := K.Nested.Typing.withLevels_eq level levels
  rw [← same] at store closed ⊢
  exact references_of_consts closed ((names_atHeight store checks inventory).infer sent)

end VLean.K.AxiomSets.Prior.Nested
