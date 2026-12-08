import Proof.Families.FieldValues
import Proof.Families.RecursiveTelescopeEquality
import Proof.Families.RecursiveOpening
import Proof.Families.RecursiveWalkData
import ConLeche.Model.Inductives.BlockEvalKit

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

private theorem sameIndex {T : Nat → Type _} (f : ∀ i, T i) {i j : Nat} (same : i = j) : HEq (f i) (f j) := by
  cases same
  rfl

/-- The parameter-instantiated constructor reads the actual domains from
its raw opening at every prefix. The heterogeneous equality carries the
domain count supplied by that opening. -/
theorem fieldOpeningTelescope {V : Type _} [ConLeche.SetTheory V]
    (n : Names) (idx : Nat → Nat) {params fields domains : List Expr} {body : ConLeche.Expr}
    (opening : FieldOpeningAt n idx params fields domains body)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (ps : List V)
    (count : ps.length = params.length) (scope : body.fvarsBelow params.length) :
    HEq (evalTele M φ (fun i => ps.getD i empty) fields.length ConLeche.ρ₀ body)
      (teleOfDom (fun i prior _ => eval M φ (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
        (term n idx (domains.getD i (.sort .zero))).eraseFVarTys) [] 0 domains.length []) := by
  let erase := fun e => (term n idx e).eraseFVarTys
  have variables (i : Nat) (x : ConLeche.Expr) (hit : (fields.map erase)[i]? = some x) :
      ∃ A, x = .fvar (ps.length+i) A := by
    obtain ⟨a,atField,eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ hit)
    subst x
    refine ⟨ConLeche.Expr.sort .zero,?_⟩
    rw [count]
    exact opening.1 _ _ (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact atField)
  have read := domainsAtVariables M φ ConLeche.ρ₀ (fun i => ps.getD i empty) variables
    (count.symm ▸ scope) opening.2
  have selected (i : Nat) : (domains.map erase).getD i (erase (.sort .zero)) =
      erase (domains.getD i (.sort .zero)) := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases domains[i]? <;> rfl
  have opened := openedDomainValues M φ ps (domains.map erase) (erase (.sort .zero))
  have equal := read.2.2.symm.trans (heq_of_eq opened)
  simp only [selected] at equal
  have fieldCount : (fields.map erase).length = fields.length := by simp
  have domainCount : (domains.map erase).length = domains.length := by simp
  have left := sameIndex (fun k => evalTele M φ (fun i => ps.getD i empty) k ConLeche.ρ₀ body) fieldCount.symm
  have right := sameIndex (fun k => teleOfDom (fun i prior _ => eval M φ
    (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
    (term n idx (domains.getD i (.sort .zero))).eraseFVarTys) [] 0 k []) domainCount
  exact left.trans (equal.trans right)

/-- The stored constructor's field telescope is the flat reading of the
actual raw domains extracted by the term certificate. -/
theorem RecursiveOpening.rawTelescopeValue {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (closed : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (ps : List V) (count : ps.length = params.length) :
    let T := (ctor.toConstant.translate names (familyFormals b.numUniverses)).type
    HEq (evalTele M φ ConLeche.σ₀ ctor.numFields (pushList ps ConLeche.ρ₀) (piBody params.length T))
      (teleOfDom (fun i prior _ => eval M φ (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
        (term (declarationNames names b.recFormals) opening.depths
          (opening.fieldDomains.getD i (.sort .zero))).eraseFVarTys)
        [] 0 opening.fieldDomains.length []) := by
  intro T
  let frame := fun i => ps.getD i empty
  have spine : (T.stripPis (params.length+ctor.numFields)).isSome = true := by rw [opening.stored]; rfl
  have arguments : ∀ a ∈ ConLeche.nestPhs params.length, a.looseBVarsBounded 0 = true := by
    intro a mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    rfl
  have parameters : (ConLeche.nestPhs params.length).map (eval M φ frame ConLeche.ρ₀) = ps := by
    rw [nestPhs_map_eval]
    have same : frame = ConLeche.Model.crestVal ps [] := by
      funext i
      simp only [frame,ConLeche.Model.crestVal,List.append_nil]
    rw [same]
    exact range_map_crestVal count
  have instantiated := (ConLeche.Sem.evalTele_instPisWith (M := M) (φ := φ) frame
    (ConLeche.nestPhs params.length) ConLeche.ρ₀ ctor.numFields opening.opens arguments
    (by simpa only [nestPhs_length] using spine)).1
  rw [parameters,nestPhs_length] at instantiated
  have bodyClosed := ConLeche.Expr.not_hasFvar_of_fvarsBelow_zero (ConLeche.Model.Rules.fvarsBelow_piBody params.length
    (ConLeche.Expr.WScoped.of_not_hasFvar (d := 0) closed).fvarsBelow)
  have equal := (evalTele_fvar_irrel (M := M) (φ := φ) ConLeche.σ₀ frame ctor.numFields
    (pushList ps ConLeche.ρ₀) bodyClosed).trans instantiated.symm
  have scope := (wscoped_instPisWith_phs closed opening.opens).fvarsBelow
  have read := fieldOpeningTelescope (declarationNames names b.recFormals) opening.depths opening.frame M φ ps count scope
  rw [opening.fieldCount] at read
  exact (heq_of_eq equal).trans read

/-- The raw field reading at the declaration's recorded field count. -/
theorem RecursiveOpening.rawTelescopeEq {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (closed : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (ps : List V) (count : ps.length = params.length) :
    let T := (ctor.toConstant.translate names (familyFormals b.numUniverses)).type
    evalTele M φ ConLeche.σ₀ ctor.numFields (pushList ps ConLeche.ρ₀) (piBody params.length T) =
      teleOfDom (fun i prior _ => eval M φ (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
        (term (declarationNames names b.recFormals) opening.depths
          (opening.fieldDomains.getD i (.sort .zero))).eraseFVarTys)
        [] 0 ctor.numFields [] := by
  intro T
  have read := opening.rawTelescopeValue closed M φ ps count
  obtain ⟨motive,recApp,hyps,calls,bit,fold⟩ := opening.walkedCertificate
  have size : opening.fieldDomains.length = ctor.numFields := fold.domainLength.trans opening.fieldCount
  have resize := sameIndex (fun k => teleOfDom (fun i prior _ => eval M φ
    (fun j => (ps ++ prior).getD j empty) ConLeche.ρ₀
    (term (declarationNames names b.recFormals) opening.depths
      (opening.fieldDomains.getD i (.sort .zero))).eraseFVarTys) [] 0 k []) size
  exact eq_of_heq (read.trans resize)

end VLean.Core.Families
