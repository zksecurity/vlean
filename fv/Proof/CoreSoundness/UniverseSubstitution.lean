import Spec.CoreSoundness.UniverseSubstitution
import Proof.CoreSoundness.Levels
import ConLeche.Verify.Level

set_option autoImplicit false

namespace VLean.CoreSoundness
open VLean.Core

private theorem paramValue (names : Names) (φ : ConLeche.Name → Nat) (ps : List ConLeche.Name)
    (us : List Level) (nd : ps.Nodup) (len : us.length = ps.length) (i : Nat) (u : Level)
    (h : us[i]? = some u) :
    ConLeche.Level.substFn φ ps (us.map (level names)) (ps[i]?.getD .anonymous) =
      (level names u).eval φ := by
  induction ps generalizing i us with
  | nil => simp_all
  | cons p ps ih =>
    cases us with
    | nil => simp at len
    | cons x xs =>
      simp at len
      cases i with
      | zero => simp at h; subst x; simp [ConLeche.Level.substFn]
      | succ i =>
        simp at h
        have bi := (List.getElem?_eq_some_iff.mp h).1
        have bp : i < ps.length := len ▸ bi
        have ne : p ≠ ps[i] := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ List.getElem_mem bp)
        simpa [ConLeche.Level.substFn, bp, ne] using ih xs (List.nodup_cons.mp nd).2 len i h

private theorem levelInst (names : Names) (φ : ConLeche.Name → Nat) (ps : List ConLeche.Name)
    (us : List Level) (nd : ps.Nodup) (len : us.length = ps.length) {a b : Level}
    (h : LInstLS a us b) :
    (level names b).eval φ =
      ((level (declarationNames names ps) a).subst ps (us.map (level names))).eval φ := by
  rw [ConLeche.Level.eval_subst, readLevel, readLevel]
  apply substituteLevel _ h
  intro i x hx
  simpa [declarationNames, readLevel] using paramValue names φ ps us nd len i x (lookupLevel hx)

private theorem listInst (names : Names) (φ : ConLeche.Name → Nat) (ps : List ConLeche.Name)
    (us : List Level) (nd : ps.Nodup) (len : us.length = ps.length) {xs ys : List Level}
    (h : LInstAS xs us ys) :
    ys.map (fun v => numberLevel ((level names v).eval φ)) =
    xs.map (fun u => numberLevel (((level (declarationNames names ps) u).subst ps
      (us.map (level names))).eval φ)) := by
  induction h with
  | linstas_nil => rfl
  | linstas_snoc _ _ _ _ _ _ e ih => simp [ih len, levelInst names φ ps _ nd len e]

private theorem closedSubst (n m : Names) (ps : List ConLeche.Name) (us : List ConLeche.Level)
    (u : Level) (bound : lpb u = 0) : level n u = (level m u).subst ps us := by
  induction u <;> simp_all [lpb, level, ConLeche.Level.subst]

private theorem parameterSubstitution (n : Names) (ps : List ConLeche.Name) (us : List Level)
    (distinct : ps.Nodup) (arity : us.length = ps.length) (i : Nat) (v : Level)
    (found : us[i]? = some v) :
    ConLeche.Level.subst.go ps (us.map (level n)) (ps[i]?.getD .anonymous) = level n v := by
  induction ps generalizing us i with
  | nil => simp_all
  | cons p ps ih =>
    cases us with
    | nil => simp at arity
    | cons x xs =>
      simp at arity
      cases i with
      | zero => simp at found; subst v; simp [ConLeche.Level.subst.go]
      | succ i =>
        simp at found
        have bi := (List.getElem?_eq_some_iff.mp found).1
        have bp : i < ps.length := arity ▸ bi
        have ne : p ≠ ps[i] := fun eq => (List.nodup_cons.mp distinct).1 (eq ▸ List.getElem_mem bp)
        simpa [ConLeche.Level.subst.go,bp,ne] using ih xs (List.nodup_cons.mp distinct).2 arity i found

private theorem plainLevel (n : Names) (ps : List ConLeche.Name) (us : List Level)
    (distinct : ps.Nodup) (arity : us.length = ps.length) {a b : Level} (h : LInstL a us b) :
    level n b = (level (declarationNames n ps) a).subst ps (us.map (level n)) := by
  induction h with
  | linstl_skip _ _ bound => exact closedSubst _ _ _ _ _ bound
  | linstl_param _ _ _ entry => exact (parameterSubstitution n ps _ distinct arity _ _ (lookupLevel entry)).symm
  | _ => simp_all [level, ConLeche.Level.subst]

private theorem plainLevels (n : Names) (ps : List ConLeche.Name) (us : List Level)
    (distinct : ps.Nodup) (arity : us.length = ps.length) {xs ys : List Level} (h : LInstA xs us ys) :
    ys.map (level n) = xs.map (fun x => (level (declarationNames n ps) x).subst ps (us.map (level n))) := by
  induction h with
  | linsta_nil => rfl
  | linsta_snoc _ _ _ _ _ _ entry ih => simp [ih arity, plainLevel n ps _ distinct arity entry]

private theorem memberBound {u : Level} {us : List Level} (h : u ∈ us) :
    lpb u ≤ us.foldr (fun l b => max (lpb l) b) 0 := by
  induction us with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | mem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih mem) (Nat.le_max_right _ _)

private theorem closedTemplate (n : Names) (ps : List ConLeche.Name) (us : List Level)
    (r : Nat → Nat) (e : Expr) (fv : e.fvb = 0) (lp : exprLpb e = 0) :
    term n r e = (term (declarationNames n ps) id e).instantiateLevelParams ps (us.map (level n)) := by
  induction e <;> simp_all [Expr.fvb, exprLpb, term, declarationNames,
    ConLeche.Expr.instantiateLevelParams, List.map_map, Function.comp_def]
  case sort u => apply closedSubst; assumption
  case const c ls =>
    intro u hu
    apply closedSubst
    have := memberBound hu
    omega

theorem plainView (n : Names) (index : Nat → Nat) (ps : List ConLeche.Name) (us : List Level)
    (distinct : ps.Nodup) (arity : us.length = ps.length) {e out : Expr} (h : LInst e us out) :
    term n index out = (term (declarationNames n ps) id e).instantiateLevelParams ps (us.map (level n)) := by
  induction h with
  | linst_skip e us fv lp => exact closedTemplate n ps us index e fv lp
  | linst_sort _ _ _ _ h => exact congrArg ConLeche.Expr.sort (plainLevel n ps _ distinct arity h)
  | linst_const c _ _ _ _ h =>
    simpa [term, ConLeche.Expr.instantiateLevelParams, declarationNames, List.map_map, Function.comp_def] using
      congrArg (ConLeche.Expr.const (n.constant c)) (plainLevels n ps _ distinct arity h)
  | _ => simp_all [term, ConLeche.Expr.instantiateLevelParams, declarationNames]

theorem universeView (names : Names) (φ : ConLeche.Name → Nat) (ps : List ConLeche.Name)
    (us : List Level) (nd : ps.Nodup) (len : us.length = ps.length)
    {e out : Expr} (h : LInstS e us out) (r : Nat → Nat) :
    atAssignment φ (term names r out) =
      atAssignment φ ((term (declarationNames names ps) id e).instantiateLevelParams ps
        (us.map (level names))) := by
  induction h with
  | linsts_skip e us fv lp => rw [closedTemplate names ps us r e fv lp]
  | linsts_sort _ _ _ _ h => simp [term, atAssignment, ConLeche.Expr.instantiateLevelParams,
      levelInst names φ ps _ nd len h]
  | linsts_const _ _ _ _ _ h =>
    simp [term, atAssignment, ConLeche.Expr.instantiateLevelParams, List.map_map, Function.comp_def,
      declarationNames, listInst names φ ps _ nd len h]
  | _ => simp_all [term, atAssignment, ConLeche.Expr.instantiateLevelParams, declarationNames]

theorem universeAgreement (names : Names) (φ : ConLeche.Name → Nat)
    (ps : List ConLeche.Name) (us : List Level) (nodup : ps.Nodup) (arity : us.length = ps.length)
    (e out : Expr) (h : LInstS e us out) :
    atAssignment φ (term names id out) =
      atAssignment φ ((term (declarationNames names ps) id e).instantiateLevelParams ps
        (us.map (level names))) :=
  universeView names φ ps us nodup arity h id

end VLean.CoreSoundness
