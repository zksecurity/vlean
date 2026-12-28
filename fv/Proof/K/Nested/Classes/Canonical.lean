import Proof.K.Nested.Classes.Prefix

/-! The two substitutions of the class resolution rules: the replacement of a key's free
variables by the opened parameters (`NpMap` operation 7), con-leche's `targetCanonParams`,
and a stored former type at the class's levels (`NpLInst`). The class may give more levels
than the type has parameters; the extra ones are never read. -/

set_option autoImplicit false
namespace VLean.K.Nested.Classes
open Swirl Expressions Core.Families.Nested
open Core.Families.Nested.PublicCheck
open CoreSoundness (term level declarationNames)
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (on eq need natural)
open Shift (readTerm readTerms)
open Tables (blockNames)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness} {rows : ClassRows}
  {slotClass : Nat → Nat}

/-- The entries of a replacement table, when none is the store's sentinel. -/
private theorem table_params (names : CoreSoundness.Names) (table : List VLean.Expr)
    (openers : ∀ x ∈ table.map (term names id), x ≠ .bvar 0) (i : Nat) :
    (Apps.tableLookup table i).map (term names id) = (table.map (term names id))[i]? := by
  rw [Apps.tableLookup, List.getElem?_map]
  cases found : table[i]? with
  | none => rfl
  | some x =>
    have real : x ≠ .bvar 0 := by
      rintro rfl
      exact openers _ (List.mem_map_of_mem (List.mem_of_getElem? found)) rfl
    rw [Option.bind_some, Apps.withoutSentinel_of_ne real]

/-- A unit NpMap request with operation 7 moves every entry to the opened parameters.
Only its rows for the empty array and for operation 7 can provide the request. -/
theorem canonParams_of_request (store : Store key params pvs heights traces events d)
    (helpers : HelperChecks key) (names : CoreSoundness.Names) {n1 n2 n3 table la xs ys : F}
    (openers : ∀ x ∈ readTerms names d traces table, x ≠ .bvar 0)
    (sent : ((175, [7, n1, n2, n3, table, la, xs, ys]), (1 : F)) ∈ events) :
    readTerms names d traces ys = (readTerms names d traces xs).map
      (ConLeche.targetCanonParams (readTerms names d traces table)) := by
  induction rank : (Arrays.readArray d traces xs).length using Nat.strong_induction_on
      generalizing xs ys with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch helpers.map (by decide) sent
    simp only [Close.mapMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _, _, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨op, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    case inr.inr.inr.inr.inr.inr.inr.inr.inl =>
      have empty := nil_row store live (start := 122) (by decide) (by decide)
      have left := snoc_row store live (start := 138) (prior := 122) (entry := 129)
        (by decide) (by decide) (by decide) (by decide)
      have right := snoc_row store live (start := 168) (prior := 122) (entry := 159)
        (by decide) (by decide) (by decide) (by decide)
      have input := Judgment.Stuck.readsConcat store helpers.infer.concat
        (live.request (bus := 60) (message := [c 138, c 152, c 145]) (by decide))
      have output := Judgment.Stuck.readsConcat store helpers.infer.concat
        (live.request (bus := 60) (message := [c 168, c 182, c 175]) (by decide))
      have head := Apps.npRepF_conLeche_of_request store helpers.infer.get helpers.repF names
        (live.request (bus := 176) (message := [c 129, c 100, c 159]) (by decide))
      simp only [total, left, right, empty, List.nil_append, List.singleton_append] at input output head
      have tail := ih _ (rank ▸ (by simp [input, total])) (live.request (bus := 175)
        (message := [k 7, c 113, c 116, c 119, c 100, c 107, c 152, c 182]) (by decide)) rfl
      simp only [total] at tail
      change (Arrays.readArray d traces (cell r.cur 175)).map (term names id) =
        ((Arrays.readArray d traces (cell r.cur 145)).map (term names id)).map _
      rw [output, input]
      simp only [List.map_cons]
      refine congrArg₂ List.cons ?_ tail
      rw [head, ConLeche.targetCanonParams]
      exact congrArg (fun f => ConLeche.Expr.replaceFVars f _)
        (funext (table_params names _ openers))
    case inl =>
      have src := nil_row store live (start := 125) (by decide) (by decide)
      have out := nil_row store live (start := 132) (by decide) (by decide)
      change (Arrays.readArray d traces (cell r.cur 132)).map _ =
        ((Arrays.readArray d traces (cell r.cur 125)).map _).map _
      simp [src, out]
    all_goals exact ((by decide : ¬ _) op).elim

private theorem subst_formals (vs : List ConLeche.Level) (n start i : Nat) (inside : i < n)
    (enough : n ≤ vs.length) :
    ConLeche.Level.subst.go ((List.range' start n).map (ConLeche.Name.num .anonymous)) vs
      (.num .anonymous (start + i)) = vs[i]'(Nat.lt_of_lt_of_le inside enough) := by
  induction n generalizing vs start i with
  | zero => omega
  | succ n ih =>
    cases vs with
    | nil => simp at enough
    | cons u us =>
      cases i with
      | zero => simp [List.range'_succ, ConLeche.Level.subst.go]
      | succ i =>
        have ne : start ≠ start + (i + 1) := by omega
        simpa [List.range'_succ, ConLeche.Level.subst.go, ne,
          show start + 1 + i = start + (i + 1) by omega] using
            ih us (start + 1) i (by omega) (by simpa using enough)

private theorem level_formals (N : CoreSoundness.Names) (us : List Level) {n : Nat}
    (enough : n ≤ us.length) (u : Level) (bound : Core.lpb u ≤ n) :
    level N (Substitution.substLevel (Substitution.positionalLookup us) u) =
      ConLeche.Level.subst (formals n) (us.map (level N))
        (level (declarationNames N (formals n)) u) := by
  induction u with
  | param i =>
    have inside : i < n := by simpa [Core.lpb] using bound
    have go := subst_formals (us.map (level N)) n 0 i inside (by simpa using enough)
    rw [Nat.zero_add, ← List.range_eq_range'] at go
    simp only [level, declarationNames, ConLeche.Level.subst, Substitution.substLevel,
      Substitution.positionalLookup]
    rw [show (formals n)[i]?.getD .anonymous = ConLeche.Name.num .anonymous i by
      simp [formals, inside]]
    rw [show formals n = (List.range n).map (ConLeche.Name.num .anonymous) from rfl, go]
    simp [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside enough)]
  | _ => simp_all [Substitution.substLevel, Core.lpb, level, ConLeche.Level.subst, Nat.max_le]

/-- A template instantiated at an array of at least as many levels as its arity. -/
theorem term_formals (N : CoreSoundness.Names) (us : List Level) {n : Nat}
    (enough : n ≤ us.length) (e : VLean.Expr) (bound : Core.exprLpb e ≤ n) :
    term N id (Substitution.substExpr (Substitution.positionalLookup us) e) =
      (term (declarationNames N (formals n)) id e).instantiateLevelParams (formals n)
        (us.map (level N)) := by
  induction e with
  | const slot levels =>
    have every := FamilySoundness.NestedSourceView.foldr_lpb_le
      (by simpa [Core.exprLpb] using bound)
    simp only [Substitution.substExpr, term, ConLeche.Expr.instantiateLevelParams, List.map_map]
    refine congrArg₂ ConLeche.Expr.const rfl (List.map_congr_left ?_)
    intro u hu
    exact level_formals N us enough u (every u hu)
  | sort u =>
    simp only [Substitution.substExpr, term, ConLeche.Expr.instantiateLevelParams]
    exact congrArg _ (level_formals N us enough u (by simpa [Core.exprLpb] using bound))
  | proj s i x ih =>
    simp only [Substitution.substExpr, term, ConLeche.Expr.instantiateLevelParams]
    exact congrArg _ (ih (by simpa [Core.exprLpb] using bound))
  | _ => simp_all [Substitution.substExpr, Core.exprLpb, term,
      ConLeche.Expr.instantiateLevelParams, Nat.max_le]

/-- A unit NpLInst request at a former type of the source view. -/
theorem formerType_of_request {d : Decoders}
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (helpers : HelperChecks key) (large : Bool) {ty us out : F} {n : Nat}
    (enough : n ≤ (Arrays.readLevels traces us).length)
    (bound : Core.exprLpb (readExpr (Arrays.withLevels d traces) traces ty) ≤ n)
    (sent : ((174, [ty, us, out]), (1 : F)) ∈ events) :
    readTerm (blockNames large) (Arrays.withLevels d traces) traces out =
      (encode (formals n) (readExpr (Arrays.withLevels d traces) traces ty)).instantiateLevelParams
        (formals n) ((Arrays.readLevels traces us).map (level (blockNames large))) := by
  have inst := Substitution.npLInst_of_request store helpers.infer.levels helpers.infer.get
    helpers.infer.levelConcat helpers.infer.levelSubst helpers.infer.levelArray
    helpers.infer.levelExpr sent
  change readExpr (Arrays.withLevels d traces) traces out = _ at inst
  rw [readTerm, inst]
  exact term_formals _ _ enough _ bound

end VLean.K.Nested.Classes
