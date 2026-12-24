import Proof.K.Nested.RootWalk.Premises

/-! `NpCtorEntry`, `NpContainer` and `NpContainerRes`, buses 284 to 286: the
constructors of a stored container and its parameter count. -/

set_option autoImplicit false
namespace VLean.K.Nested.RootWalk
open Swirl Expressions CoreSoundness
open Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (Member Split on eq need natural)
open Infer (Bundle Unit readE readA)
open Select (name readL)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-! ## The constructor test on a type -/

/-- The constant which heads a type past its first `n` binders. -/
def resultHead (n : Nat) (e : ConLeche.Expr) : Option ConLeche.Name :=
  match e.stripPis n with
  | some (_, body) => match body.getAppFn with
    | .const m _ => some m
    | _ => none
  | none => none

theorem nestCtorEntry_ctor (C : ConLeche.Name) (cv : ConLeche.ConstantVal) (np nf : Nat)
    (parent : ConLeche.Name) :
    ConLeche.nestCtorEntry C (.ctorInfo cv np nf parent) =
      if resultHead (np + nf) cv.type = some C then some (cv, np, nf) else none := by
  simp only [ConLeche.nestCtorEntry, resultHead]
  split
  · rename_i _ body stripped
    simp only [stripped]
    split <;> simp_all
  · simp_all

private def headName : ConLeche.Expr → Option ConLeche.Name
  | .const m _ => some m
  | _ => none

private theorem headName_term {N N' : Names} (same : N.constant = N'.constant) (e : VLean.Expr) :
    headName (term N id e).getAppFn = headName (term N' id e).getAppFn := by
  induction e with
  | app f a hf _ => simpa [term, ConLeche.Expr.getAppFn] using hf
  | _ => simp [term, ConLeche.Expr.getAppFn, headName, same]

private theorem resultHead_eq (n : Nat) (e : ConLeche.Expr) :
    resultHead n e = (e.stripPis n).bind fun x => headName x.2.getAppFn := by
  unfold resultHead
  cases e.stripPis n with
  | none => rfl
  | some x => obtain ⟨_, body⟩ := x; simp only [Option.bind]; cases body.getAppFn <;> rfl

/-- The test does not see the names of universe parameters. -/
theorem resultHead_names {N N' : Names} (same : N.constant = N'.constant) (n : Nat) (e : VLean.Expr) :
    resultHead n (term N id e) = resultHead n (term N' id e) := by
  rw [resultHead_eq, resultHead_eq]
  induction n generalizing e with
  | zero => simpa [ConLeche.Expr.stripPis] using headName_term same e
  | succ n ih =>
    cases e
    case pi a b =>
      have rest := ih b
      simp only [term, ConLeche.Expr.stripPis] at rest ⊢
      revert rest
      cases (term N id b).stripPis n <;> cases (term N' id b).stripPis n <;> simp
    all_goals simp [term, ConLeche.Expr.stripPis]

theorem stripPis_short : ∀ (n : Nat) (e : ConLeche.Expr), e.piBinders.1.length < n →
    e.stripPis n = none
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, e, h => by
    cases e
    case forallE a b =>
      simp only [ConLeche.Expr.piBinders, List.length_cons] at h
      simp [ConLeche.Expr.stripPis, stripPis_short n b (by omega)]
    all_goals simp [ConLeche.Expr.stripPis]

/-! ## The rows -/

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {K : Block} {block first : F}

/-- The entry of a stored constant as a constructor of `C`. -/
def entryOf (find? : ConLeche.Name → Option ConLeche.ConstantInfo) (C n : ConLeche.Name) :
    Option (ConLeche.ConstantVal × Nat × Nat) :=
  (find? n).bind (ConLeche.nestCtorEntry C)

private theorem entry_of_view {find? : ConLeche.Name → Option ConLeche.ConstantInfo}
    (views : Views events d traces block first B find?) {i u ty np nf parent : F}
    (sent : Unit events 242 [block, first, 0, i, u, ty, np, nf, parent]) (C : ConLeche.Name) :
    ∃ cv, (resultHead (np.val + nf.val) (readE B d traces ty) = some C →
        entryOf find? C (name d i) = some (cv, np.val, nf.val)) ∧
      (resultHead (np.val + nf.val) (readE B d traces ty) ≠ some C →
        entryOf find? C (name d i) = none) := by
  obtain ⟨cv, parent', found, type⟩ := views.ctor sent
  have same : resultHead (np.val + nf.val) cv.type =
      resultHead (np.val + nf.val) (readE B d traces ty) := by
    rw [type]
    exact resultHead_names (N := declarationNames indexNames cv.levelParams) (N' := B.names) rfl _ _
  refine ⟨cv, ?_⟩
  rw [entryOf, found, Option.bind_some, nestCtorEntry_ctor, ← same]
  exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

private theorem headed_of_requests
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) {ty n ds body head args : F}
    (strip : Unit events 199 [ty, n, ds, body]) (spine : Unit events 15 [body, head, args]) :
    resultHead n.val (readE B d traces ty) = headName (readE B d traces head) := by
  have stripped := Tele.npStrip_of_request store checks.strip checks.apart.infer.concat B.names strip
  have head := (Apart.spine_of_request (B := B) store checks.apart spine).1
  rw [resultHead_eq, readE, stripped, Option.bind_some]
  exact congrArg headName head

/-- Every NpCtorEntry request computes con-leche's `nestCtorEntry` on the
stored constant. -/
theorem npCtorEntry_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkEntry key = true)
    (slots : Function.Injective d.slot) (views : Views events d traces block first B K.find?)
    {C i ok nPc nF : F} (sent : Unit events 284 [block, first, C, i, ok, nPc, nF]) :
    (ok = 1 ∧ ∃ cv, entryOf K.find? (name d C) (name d i) = some (cv, nPc.val, nF.val)) ∨
      (ok = 0 ∧ entryOf K.find? (name d C) (name d i) = none) := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 284 ≠ 2) sent
  simp only [entryMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl | rfl
  all_goals
    change [_, _, _, _, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  · obtain ⟨cv, hit, miss⟩ := entry_of_view views (live.request (bus := 242)
      (message := [c 96, c 143, k 0, c 155, c 93, c 209, c 182, c 179, c 185]) (by decide))
      (name d (cell r.cur 112))
    have head := headed_of_requests (B := B) store checks
      (live.request (bus := 199) (message := [c 209, c 179 +ₑ c 182, c 136, c 103]) (by decide))
      (live.request (bus := 15) (message := [c 103, c 146, c 86]) (by decide))
    have read := (Select.expr_const store live (start := 146) (by decide)).2
      (live.column (rhs := k 3) (by decide))
    have slot : cell r.cur 148 = cell r.cur 112 := live.column (rhs := c 112) (by decide)
    simp only [total] at hit head
    refine .inl ⟨rfl, cv, hit ?_⟩
    rw [Select.val_add_small (live.natBound (col := 179) (by decide))
      (live.natBound (col := 182) (by decide))] at head
    rw [head, readE, Shift.readTerm, read]
    simp only [term, headName]
    rw [show cell r.cur (146+2) = cell r.cur 112 from slot]
    rfl
  · obtain ⟨cv, hit, miss⟩ := entry_of_view views (live.request (bus := 242)
      (message := [c 96, c 143, k 0, c 155, c 93, c 209, c 182, c 179, c 185]) (by decide))
      (name d (cell r.cur 112))
    have head := headed_of_requests (B := B) store checks
      (live.request (bus := 199) (message := [c 209, c 179 +ₑ c 182, c 136, c 103]) (by decide))
      (live.request (bus := 15) (message := [c 103, c 146, c 86]) (by decide))
    have read := (Select.expr_const store live (start := 146) (by decide)).2
      (live.column (rhs := k 3) (by decide))
    have test := live.test (value := c 112 *ₑ k (-1) +ₑ c 148) (bit := 218) (inverse := 219) (by decide)
    have differ : cell r.cur 148 ≠ cell r.cur 112 := by
      intro same
      have clear := live.poly (e := c 218) (by decide)
      rw [ite_eq_left (by simp only [total]; grind)] at test
      simp only [total] at clear
      exact absurd (clear.symm.trans test) (by decide)
    simp only [total] at miss head
    refine .inr ⟨rfl, miss ?_⟩
    rw [Select.val_add_small (live.natBound (col := 179) (by decide))
      (live.natBound (col := 182) (by decide))] at head
    rw [head, readE, Shift.readTerm, read]
    exact fun same => differ (Select.name_injective slots (Option.some.inj same))
  · obtain ⟨cv, hit, miss⟩ := entry_of_view views (live.request (bus := 242)
      (message := [c 96, c 143, k 0, c 155, c 93, c 209, c 182, c 179, c 185]) (by decide))
      (name d (cell r.cur 112))
    have head := headed_of_requests (B := B) store checks
      (live.request (bus := 199) (message := [c 209, c 179 +ₑ c 182, c 136, c 103]) (by decide))
      (live.request (bus := 15) (message := [c 103, c 146, c 86]) (by decide))
    have read := (Select.expr_const store live (start := 146) (by decide)).1
    have test := live.test (value := k (-3) +ₑ c 147) (bit := 218) (inverse := 219) (by decide)
    have differ : cell r.cur 147 ≠ 3 := by
      intro same
      have clear := live.poly (e := c 218) (by decide)
      rw [ite_eq_left (by simp only [total, same]; decide)] at test
      simp only [total] at clear
      exact absurd (clear.symm.trans test) (by decide)
    simp only [total] at miss head
    refine .inr ⟨rfl, miss ?_⟩
    rw [Select.val_add_small (live.natBound (col := 179) (by decide))
      (live.natBound (col := 182) (by decide))] at head
    rw [head, readE, Shift.readTerm]
    intro same
    cases value : readExpr (Arrays.withLevels d traces) traces (cell r.cur 146) with
    | const i us => exact differ (read i us value).1
    | _ => rw [value] at same; cases same
  · obtain ⟨cv, hit, miss⟩ := entry_of_view views (live.request (bus := 242)
      (message := [c 89, c 127, k 0, c 130, c 86, c 196, c 160, c 157, c 163]) (by decide))
      (name d (cell r.cur 96))
    obtain ⟨binders, count⟩ := Tele.npPiAll_of_request store checks.piAll checks.apart.infer.concat
      B.names (live.request (bus := 201) (message := [c 196, c 154, c 120, c 187]) (by decide))
    have few := lt_of_gap (right := cell r.cur 157 + cell r.cur 160)
      (live.natBound (col := 154) (by decide))
      (live.bound (s := ⟨c 79, k (-1) +ₑ c 154 *ₑ k (-1) +ₑ c 157 +ₑ c 160, 205, 206⟩) (by decide)
        live.live) (by simp only [total]; grind)
    simp only [total] at miss binders count
    refine .inr ⟨rfl, miss ?_⟩
    rw [Select.val_add_small (live.natBound (col := 157) (by decide))
      (live.natBound (col := 160) (by decide)), count] at few
    have short : (readE B d traces (cell r.cur 196)).stripPis
        ((cell r.cur 160).val + (cell r.cur 157).val) = none :=
      stripPis_short _ _ (by rw [readE, binders]; exact few)
    rw [resultHead, short]
    simp
  · refine .inr ⟨rfl, ?_⟩
    have missing := views.notCtor (live.request (bus := 244)
      (message := [c 86, c 117, c 120, k 2]) (by decide))
    simp only [total] at missing
    unfold entryOf
    cases found : K.find? (name d (cell r.cur 120)) with
    | none => rfl
    | some ci =>
      cases ci <;> try rfl
      exact absurd found (missing _ _ _ _)

end VLean.K.Nested.RootWalk
