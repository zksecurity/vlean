import Proof.Families.RawFits
import Proof.Families.IndexedPublicReads
import Proof.TermAdmission.PublicIotaBridge
import ConLeche.Model.RuleEqsSound

set_option autoImplicit false
namespace VLean.TermAdmission.PublicIotaBridge
open ConLeche ConLeche.Model ConLeche.Sem ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [SetTheory V] {M : Name → List Nat → V} {φ : LevelParam → Nat}
  {σ : Nat → V}

/-- Lifting the binder domains skips the same ambient slots at each
successive cutoff, leaving the fields' previously bound values alone. -/
theorem evalTele_liftDomains (ds : List ConLeche.Expr) (skip cutoff : Nat) (ρ : BVarIdx → V) :
    evalTele M φ σ ds.length ρ
      ((ds.mapIdx fun i d => d.liftLooseBVars skip (cutoff + i)).foldr .forallE (.sort .zero)) =
    evalTele M φ σ ds.length (liftV skip cutoff ρ) (ds.foldr .forallE (.sort .zero)) := by
  induction ds generalizing cutoff ρ with
  | nil => rfl
  | cons a ds ih =>
    simp only [List.mapIdx_cons, Nat.add_zero, List.length_cons,List.foldr_cons,evalTele,eval_liftLooseBVars]
    congr 1
    funext x
    rw [push_liftV]
    simpa only [Nat.add_assoc,Nat.add_comm 1] using ih (cutoff+1) (push x ρ)

omit [SetTheory V] in
theorem liftV_skip_suffix (xs ys : List V) (ρ : BVarIdx → V) :
    liftV ys.length 0 (pushList (xs ++ ys) ρ) = pushList xs ρ := by
  funext i
  rw [liftV_zero,pushList_append]
  change pushList ys (pushList xs ρ) (i+ys.length) = pushList xs ρ i
  rw [pushList_ge ys _ _ (by omega),Nat.add_sub_cancel]

/-- At the full prefix, the transported minor domains fit exactly when the
unlifted domains fit under the prefix through that minor's declaration. -/
theorem fits_liftDomains {ds : List ConLeche.Expr} {xs ys fs : List V} (B D : ConLeche.Expr) :
    FitsS (evalTele M φ σ ds.length (pushList (xs ++ ys) ρ₀)
      ((ds.mapIdx fun i d => d.liftLooseBVars ys.length i).foldr .forallE B)) fs ↔
    FitsS (evalTele M φ σ ds.length (pushList xs ρ₀) (ds.foldr .forallE D)) fs := by
  have first := evalTele_foldr_body (M := M) (φ := φ) (σ := σ)
    (ds.mapIdx fun i d => d.liftLooseBVars ys.length i) B (.sort .zero) (pushList (xs ++ ys) ρ₀)
  rw [List.length_mapIdx] at first
  rw [first,evalTele_foldr_body _ D (.sort .zero)]
  have hl := evalTele_liftDomains (M := M) (φ := φ) (σ := σ) ds ys.length 0 (pushList (xs ++ ys) ρ₀)
  simp only [Nat.zero_add,liftV_skip_suffix] at hl
  rw [hl]

/-- Read the instantiated version of a constructor's fields from a fit of
the original telescope. The parameters evaluate to exactly the argument
values used to fit that original telescope. -/
theorem fits_ctor_instantiation {ctorTy body : ConLeche.Expr} {pd fd : List ConLeche.Expr}
    {r : ConLeche.Expr} {np nf : Nat} {params : List ConLeche.Expr} {ps fs : List V} {ρ : BVarIdx → V}
    (cut : ctorTy.stripPis np = some (pd,body))
    (fields : (body.instantiateLift params.reverse).stripPis nf = some (fd,r))
    (shape : (body.stripPis nf).isSome = true) (closed : body.looseBVarsBounded np = true)
    (len : ps.length = np) (read : params.map (eval M φ σ ρ) = ps)
    (fit : FitsS (evalTele M φ σ (np+nf) ρ₀ ctorTy) (ps ++ fs)) :
    FitsS (evalTele M φ σ fd.length ρ (fd.foldr .forallE r)) fs := by
  obtain ⟨ty,lent⟩ := stripPis_eq_foldr np cut
  obtain ⟨inst,lenf⟩ := stripPis_eq_foldr nf fields
  have fitFields : FitsS (evalTele M φ σ nf (pushList ps ρ₀) body) fs := by
    obtain ⟨⟨raw,r'⟩,rawRead⟩ := Option.isSome_iff_exists.mp shape
    obtain ⟨bodyEq,lr⟩ := stripPis_eq_foldr nf rawRead
    have arity : np + nf = (pd ++ raw).length := by simp [lent,lr]
    rw [ty,bodyEq,← List.foldr_append,arity] at fit
    have fit' := ((fitsS_foldr_append pd raw r' ρ₀ ps fs) (len.trans lent.symm)).mp fit
    rw [← bodyEq] at fit'
    exact fitsS_len lr fit'.2
  have arity : params.length = np := by
    have eq := congrArg List.length read
    simpa only [List.length_map,len] using eq
  have il (i : Nat) (hi : i < np) : ilV M φ σ params.reverse 0 ρ i = pushList ps ρ₀ i := by
    rw [pushList_lt _ _ _ (by omega)]
    simp only [ilV,Nat.not_lt_zero,ite_false,Nat.sub_zero,List.length_reverse,arity,hi,↓reduceDIte,Nat.add_zero]
    have argLen : i < params.reverse.length := by simpa [arity] using hi
    have readAt := congrArg (fun vals : List V => vals.reverse[i]?) read
    simp only [← List.map_reverse,List.getElem?_map,List.getElem?_eq_getElem argLen,Option.map_some] at readAt
    rw [List.getD_eq_getElem?_getD,← readAt]
    rfl
  rw [lenf,← inst,evalTele_instantiateLift _ _ _ _ _ shape,
    evalTele_congr_ρ _ shape closed il]
  exact fitFields

/-- The remaining field obligation can be stated solely at the raw
constructor telescope, before substituting the recursor parameters. -/
theorem FieldTransfer.ofRawTelescope {pre ds' ds pd : List ConLeche.Expr}
    {ctorTy body result : ConLeche.Expr} {np nf : Nat}
    (cut : ctorTy.stripPis np = some (pd,body))
    (bare : (body.stripPis nf).isSome = true) (bounded : body.looseBVarsBounded np = true)
    (fields : (body.instantiateLift
      ((List.range np).map (fun i => ConLeche.Expr.bvar (pre.length-1-i))).reverse).stripPis nf =
      some (ds,result))
    (parameters : np ≤ pre.length)
    (fitRaw : ∀ φ (xs fs : List V), xs.length = pre.length →
      FitsS (evalTele M φ σ₀ pre.length ρ₀ (pre.foldr .forallE (.sort .zero))) xs →
      FitsS (evalTele M φ σ₀ ds'.length (pushList xs ρ₀) (ds'.foldr .forallE (.sort .zero))) fs →
      FitsS (evalTele M φ σ₀ (np+nf) ρ₀ ctorTy) (xs.take np ++ fs)) :
    FieldTransfer M pre ds' ds := by
  intro B ψ vs source
  let xs := vs.take pre.length
  let fs := vs.drop pre.length
  have sourceSize := source.length_eq
  have xsLen : xs.length = pre.length := by
    change (vs.take pre.length).length = pre.length
    simp only [List.length_take,List.length_append] at sourceSize ⊢
    omega
  have join : xs ++ fs = vs := List.take_append_drop _ _
  rw [← join] at source ⊢
  obtain ⟨px,fx⟩ := (fitsS_foldr_append pre ds' B ρ₀ xs fs xsLen).mp source
  rw [evalTele_foldr_body _ _ (.sort .zero)] at px fx
  have pref := fitRaw ψ xs fs xsLen px fx
  have parLen : (xs.take np).length = np := by simp [xsLen,Nat.min_eq_left parameters]
  let ps : List ConLeche.Expr := (List.range np).map (fun i => .bvar (pre.length-1-i))
  have parRead : ps.map (eval M ψ σ₀ (pushList xs ρ₀)) = xs.take np := by
    apply List.ext_getElem (by simp [ps,parLen])
    intro i hi _
    simp only [ps,List.getElem_map,List.getElem_range,eval_bvar]
    rw [pushList_rev _ _ xsLen i (by simp [ps] at hi; omega)]
    simp only [List.getElem_take]
  have next := fits_ctor_instantiation cut fields bare bounded parLen parRead pref
  apply (fitsS_foldr_append pre ds B ρ₀ xs fs xsLen).mpr
  rw [evalTele_foldr_body pre _ (.sort .zero),evalTele_foldr_body ds B result]
  exact ⟨px,next⟩

end VLean.TermAdmission.PublicIotaBridge

namespace VLean.TermAdmission
open ConLeche ConLeche.Model ConLeche.Sem ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- After the already opened prefix, the next domain still denotes the
same field telescope, read at the corresponding stack of prefix values. -/
theorem OpensAs.nextDomainTele {V : Type _} [SetTheory V]
    {M : Name → List Nat → V} {φ : LevelParam → Nat} {σ : Nat → V}
    {xs : List ConLeche.Expr} {t A B : ConLeche.Expr}
    (opened : OpensAs xs t (.forallE A B)) (nf : Nat) (isPi : (A.stripPis nf).isSome = true) :
    ∃ pre A' B', t.stripPis xs.length = some (pre,.forallE A' B') ∧
      (A'.stripPis nf).isSome = true ∧
      ∀ ρ : BVarIdx → V, evalTele M φ σ nf (pushList (xs.map (eval M φ σ ρ)) ρ) A' =
        evalTele M φ σ nf ρ A := by
  induction xs generalizing t with
  | nil =>
    cases opened
    exact ⟨[],A,B,rfl,isPi,fun _ => rfl⟩
  | cons x xs ih =>
    cases opened with
    | @cons _ tail _ dom dep walk =>
      obtain ⟨ps,C,D,read,cPi,ev⟩ := ih walk
      have stripped : ((tail.instantiate1 (.fvar dep dom)).stripPis (xs.length+1)).isSome = true := by
        obtain ⟨eq,len⟩ := stripPis_eq_foldr _ read
        have arity : (ps ++ [C]).length = xs.length+1 := by simp [len]
        rw [← arity,eq]
        change ((ps.foldr ConLeche.Expr.forallE ([C].foldr ConLeche.Expr.forallE D)).stripPis (ps ++ [C]).length).isSome = true
        rw [← List.foldr_append]
        rw [stripPis_foldr]
        rfl
      have raw := ConLeche.Verify.stripPis_instantiate1_fvar_isSome_rev (xs.length+1) (e := tail) 0 stripped
      obtain ⟨⟨doms,res⟩,hraw⟩ := Option.isSome_iff_exists.mp raw
      obtain ⟨last,hpre,hn⟩ := Core.Families.stripPis_split xs.length hraw
      cases last <;> try contradiction
      case forallE X Y =>
        have inst := (ConLeche.Expr.stripPis_instantiate1_eq _ 0 hpre read).1
        obtain ⟨domain,_⟩ := ConLeche.Expr.forallE.inj inst
        have bare : (X.stripPis nf).isSome = true := by
          exact ConLeche.Verify.stripPis_instantiate1_fvar_isSome_rev nf (0+xs.length) (domain ▸ cPi)
        refine ⟨dom :: doms.take xs.length,X,Y,by simp [ConLeche.Expr.stripPis,hpre],bare,?_⟩
        intro ρ
        have law := (evalTele_instantiate1 (M := M) (φ := φ) (σ := σ) (a := .fvar dep dom)
          rfl nf X (0+xs.length) (pushList (xs.map (eval M φ σ ρ)) ρ) bare).2.1
        rw [domain] at ev
        rw [← ev ρ,law]
        have stack := pushList_instE (σ dep) (xs.map (eval M φ σ ρ)) 0 ρ
        rw [List.length_map] at stack
        simp only [eval_fvar]
        rw [← stack,instE_zero]
        rfl

end VLean.TermAdmission
