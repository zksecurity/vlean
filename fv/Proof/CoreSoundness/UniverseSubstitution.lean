import Spec.CoreSoundness.UniverseSubstitution
import Proof.CoreSoundness.Levels
import ConLeche.Verify.Level

set_option autoImplicit false

namespace VLean.CoreSoundness
open VLean.Core VLean.Inclusion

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
  | _ => simp_all [term, atAssignment, ConLeche.Expr.instantiateLevelParams]

theorem instantiateUniverses (names : Names) (φ : ConLeche.Name → Nat)
    (ps : List ConLeche.Name) (us : List Level) (nodup : ps.Nodup) (arity : us.length = ps.length)
    (e out : Expr) (h : LInstS e us out) :
    atAssignment φ (term names id out) =
      atAssignment φ ((term (declarationNames names ps) id e).instantiateLevelParams ps
        (us.map (level names))) :=
  universeView names φ ps us nodup arity h id

end VLean.CoreSoundness
