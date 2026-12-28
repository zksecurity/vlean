import Proof.EndToEnd.Selection.Pins.Code

/-! Codes do not see the names of level parameters. A parameter is written as
its position in the owner's parameter list, so renaming the list and the term
together leaves the code unchanged. The code must be good: a parameter outside
the list is not renamed, and the new list may capture it. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder.Pin
open ConLeche

/-! ## Good codes -/

theorem foldl_pair_good (fields : List Code) : ∀ start : Code,
    (fields.foldl Code.pair start).good = (start.good && fields.all Code.good) := by
  induction fields with
  | nil => simp
  | cons c cs ih => intro start; simp [ih, Code.good, Bool.and_assoc]

@[simp] theorem obj_good {tag : Nat} {fields : List Nat} {args : List Code} :
    (obj tag fields args).good = args.all Code.good := by
  simp [obj, chain, foldl_pair_good, Code.good]

@[simp] theorem pack_good {tag : Nat} {xs : List Nat} {initial : List Code} :
    (pack tag xs initial).good = initial.all Code.good := by
  simp [pack, Code.good]

theorem name_good (n : Name) : (name n).good = true := by
  induction n with
  | anonymous => simp [name]
  | str p s ih => simp [name, ih]
  | num p k ih => simp [name, ih]

/-! ## Renaming level parameters -/

variable {ps qs : List Name}

/-- Substitution sends the parameter at a position to the new name there. -/
theorem subst_go_param : ∀ {ps qs : List Name} {n : Name} {i : Nat}, qs.length = ps.length →
    ps.idxOf? n = some i →
    ∃ q, qs[i]? = some q ∧ ConLeche.Level.subst.go ps (qs.map ConLeche.Level.param) n = .param q
  | [], _, _, _, _, at_ => by simp at at_
  | _ :: _, [], _, _, len, _ => by simp at len
  | p :: ps, q :: qs, n, i, len, at_ => by
    rw [List.idxOf?_cons] at at_
    by_cases eq : p = n
    · simp only [eq, beq_self_eq_true, ite_true, Option.some.injEq] at at_
      subst at_
      exact ⟨q, rfl, by simp [ConLeche.Level.subst.go, eq]⟩
    · simp only [beq_iff_eq, eq, ite_false, Option.map_eq_some_iff] at at_
      obtain ⟨j, at_, rfl⟩ := at_
      obtain ⟨r, get, go⟩ := subst_go_param (by simpa using len) at_
      exact ⟨r, by simpa using get, by simpa [ConLeche.Level.subst.go, eq] using go⟩

/-- Among distinct names, a name is found at the position it occupies. -/
theorem idxOf?_of_getElem? (nd : qs.Nodup) {i : Nat} {q : Name} (get : qs[i]? = some q) :
    qs.idxOf? q = some i := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp get
  rw [List.idxOf?_eq_some_iff]
  refine ⟨lt, by simp, fun j before => ?_⟩
  simpa using fun same => absurd (nd.getElem_inj.mp same) (Nat.ne_of_lt before)

theorem level_atLps (nd : qs.Nodup) (len : qs.length = ps.length) {u : ConLeche.Level}
    (ok : (level ps u).good = true) :
    level qs (ConLeche.Level.subst ps (qs.map ConLeche.Level.param) u) = level ps u := by
  induction u with
  | zero => rfl
  | succ u ih => simp_all [level, ConLeche.Level.subst]
  | max u v ihu ihv => simp_all [level, ConLeche.Level.subst]
  | imax u v ihu ihv => simp_all [level, ConLeche.Level.subst]
  | param n =>
    cases at_ : ps.idxOf? n with
    | none => simp [level, at_, Code.good] at ok
    | some i =>
      obtain ⟨q, get, go⟩ := subst_go_param len at_
      simp [level, ConLeche.Level.subst, go, at_, idxOf?_of_getElem? nd get]

theorem levels_atLps (nd : qs.Nodup) (len : qs.length = ps.length) {us : List ConLeche.Level}
    (ok : (levels ps us).good = true) :
    levels qs (us.map (ConLeche.Level.subst ps (qs.map ConLeche.Level.param))) = levels ps us := by
  have each : ∀ u ∈ us, (level ps u).good = true := by simpa [levels] using ok
  have same : (us.map (ConLeche.Level.subst ps (qs.map ConLeche.Level.param))).map (level qs) =
      us.map (level ps) := by
    rw [List.map_map]
    exact List.map_congr_left fun u mem => level_atLps nd len (each u mem)
  simp only [levels, same, List.length_map]

/-- The code of a term survives a renaming of its level parameters. -/
theorem expr_atLps {local_ : Local} {self : SelfTypes} {e : ConLeche.Expr} (nd : qs.Nodup)
    (len : qs.length = ps.length) (ok : (expr local_ self ps e).good = true) :
    expr local_ self qs (e.instantiateLevelParams ps (qs.map ConLeche.Level.param)) =
      expr local_ self ps e := by
  induction e with
  | bvar => rfl
  | lit l => cases l <;> rfl
  | fvar => simp [expr, Code.good] at ok
  | sort u =>
    have good : (level ps u).good = true := by simpa [expr] using ok
    simp only [expr, Expr.instantiateLevelParams, level_atLps nd len good]
  | const n us =>
    have good : (levels ps us).good = true := by
      cases at_ : self.lookup n <;> simp_all [expr]
    simp only [expr, Expr.instantiateLevelParams, levels_atLps nd len good]
  | app | lam | forallE | letE | proj => simp_all [expr, Expr.instantiateLevelParams]

/-- The code of a constant's type survives a renaming of its level parameters. -/
theorem type_atLps {local_ : Local} {self : SelfTypes} {cv : ConstantVal} (nd : qs.Nodup)
    (len : qs.length = cv.levelParams.length) (ok : (type local_ self cv).good = true) :
    type local_ self (cv.atLps qs) = type local_ self cv :=
  expr_atLps nd len ok

end VLean.EndToEnd.Encoder.Pin
