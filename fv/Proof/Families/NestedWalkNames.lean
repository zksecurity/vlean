import Proof.Families.NestedLiteralRename
import Proof.Families.NestedFiniteRename

/-!
Structural name transport for the public positivity certificate. Levels,
local depths, binder counts and fuel stay fixed. These lemmas use only
injectivity of the constant-name map; the finite extension lemma supplies
such a map on the names actually used by a certificate.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedWalkNames
open ConLeche VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedGeneratorRename VLean.FamilySoundness.NestedLiteralRename

theorem contains_map_injective (c : Name → Name) (inj : Function.Injective c)
    (names : List Name) (n : Name) : (names.map c).contains (c n) = names.contains n := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨x,hx,heq⟩
    exact inj heq ▸ hx
  · intro hn
    exact ⟨n,hn,rfl⟩

theorem nestOcc_rename (c : Name → Name) (inj : Function.Injective c)
    (names : List Name) (lo hi : Nat) (e : Expr) :
    (renameExpr c id e).nestOcc (names.map c) lo hi = e.nestOcc names lo hi := by
  induction e <;> simp_all [renameExpr,Expr.nestOcc,contains_map_injective c inj,inj.eq_iff]

theorem depth_rename (c : Name → Name) (e : Expr) : (renameExpr c id e).depth = e.depth := by
  induction e <;> simp_all [renameExpr,Expr.depth]

theorem fuel_rename (c : Name → Name) (e : Expr) :
    whnfWalkFuel (renameExpr c id e) = whnfWalkFuel e := by
  simp [whnfWalkFuel,depth_rename]

theorem replaceFVars_rename (c : Name → Name) (f : Nat → Option Expr) (e : Expr) :
    renameExpr c id (e.replaceFVars f) =
      (renameExpr c id e).replaceFVars (fun i => (f i).map (renameExpr c id)) := by
  induction e with
  | fvar i ty => cases h : f i <;> simp [Expr.replaceFVars,renameExpr,h]
  | _ => simp_all [Expr.replaceFVars,renameExpr]

theorem phApp_rename (c : Name → Name) (b n : Nat) (e : Expr) :
    (renameExpr c id e).phApp? b n = (e.phApp? b n).map (fun p => (c p.1,p.2)) := by
  induction e generalizing n with
  | const C us => cases n <;> simp [Expr.phApp?,renameExpr,renameLevels_id]
  | app f a ihf _ =>
    cases n <;> cases a <;> simp [Expr.phApp?,renameExpr,ihf]
    split <;> rfl
  | _ => simp [Expr.phApp?,renameExpr]

theorem appHole_rename (c : Name → Name) (f f' : Name → List Level → Option Expr)
    (agree : ∀ n us, f' (c n) us = (f n us).map (renameExpr c id))
    (b n : Nat) (e : Expr) :
    (renameExpr c id e).appHole? f' b n = (e.appHole? f b n).map (renameExpr c id) := by
  simp only [Expr.appHole?,phApp_rename]
  cases h : e.phApp? b n <;> simp [agree,h]

theorem replaceApps_rename (c : Name → Name) (f f' : Name → List Level → Option Expr)
    (agree : ∀ n us, f' (c n) us = (f n us).map (renameExpr c id))
    (b n : Nat) (e : Expr) :
    renameExpr c id (e.replaceApps f b n) = (renameExpr c id e).replaceApps f' b n := by
  induction e with
  | app a x iha ihx =>
    have h := appHole_rename c f f' agree b n (.app a x)
    simp only [renameExpr] at h
    simp only [Expr.replaceApps,renameExpr]
    rw [h]
    cases hopt : (Expr.app a x).appHole? f b n <;> simp [hopt,renameExpr,iha,ihx]
  | const C us =>
    have h := appHole_rename c f f' agree b n (.const C us)
    simp only [renameExpr,renameLevels_id] at h
    simp only [Expr.replaceApps,renameExpr,renameLevels_id]
    rw [h]
    cases hopt : (Expr.const C us).appHole? f b n <;> simp [hopt,renameExpr,renameLevels_id]
  | _ => simp_all [Expr.replaceApps,renameExpr]

theorem findIdx_map_injective (c : Name → Name) (inj : Function.Injective c)
    (names : List Name) (n : Name) :
    (names.map c).findIdx? (· == c n) = names.findIdx? (· == n) := by
  simp only [List.findIdx?_map]
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  change (c x == c n) = true ↔ (x == n) = true
  simp only [beq_iff_eq]
  exact inj.eq_iff

theorem canonSub_rename (c : Name → Name) (inj : Function.Injective c)
    (names : List Name) (us : List Level) (n : Nat) (C : Name) (vs : List Level) :
    nestCanonSub (names.map c) us n (c C) vs =
      (nestCanonSub names us n C vs).map (renameExpr c id) := by
  simp only [nestCanonSub,findIdx_map_injective c inj]
  split <;> simp [Option.map_map,Function.comp_def,renameExpr,renameLevel_id]

theorem canonCrest_rename (c : Name → Name) (inj : Function.Injective c)
    (names : List Name) (us : List Level) (n : Nat) (cty : Expr) :
    nestCanonCrest (names.map c) us n (renameExpr c id cty) =
      (nestCanonCrest names us n cty).map (renameExpr c id) := by
  have phs : (nestPhs n).map (renameExpr c id) = nestPhs n := by
    simp [nestPhs,List.map_map,Function.comp_def,renameExpr,renameLevel_id]
  have inst := renameExpr_instPisWith c id (nestPhs n) cty
  rw [phs] at inst
  simp only [nestCanonCrest,← inst,Option.map_map]
  congr 1
  funext e
  exact (replaceApps_rename c _ _ (canonSub_rename c inj names us n) 0 n e).symm

theorem crest_rename (c : Name → Name) (inj : Function.Injective c)
    (names : List Name) (us : List Level) (ds holes : List Expr) (cty : Expr) :
    nestCrest (names.map c) us (ds.map (renameExpr c id)) (holes.map (renameExpr c id))
      (renameExpr c id cty) = (nestCrest names us ds holes cty).map (renameExpr c id) := by
  simp only [nestCrest,List.length_map,canonCrest_rename c inj,Option.map_map]
  congr 1
  funext e
  change (renameExpr c id e).replaceFVars _ = renameExpr c id (e.replaceFVars _)
  rw [replaceFVars_rename]
  congr 1
  funext i
  simp [nestKeyMap]
  split <;> rfl

end VLean.FamilySoundness.NestedWalkNames
