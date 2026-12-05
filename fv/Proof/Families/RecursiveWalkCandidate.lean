import Proof.Families.RecursiveModelTransfer
import Proof.Families.RecursiveWalkUniform

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Read a uniformly constrained walked term in the canonical hole frame
using the actual candidate model. This equation needs no field fit; the
raw-to-walked equation is applied separately at valid prefixes. -/
theorem uniformCandidateReading {V : Type _} [ConLeche.SetTheory V]
    {e : Expr} {block params : List Expr} {us : List Level} (uniform : Uniform e block params us)
    (n : Names) (idx : Nat → Nat) (injective : Function.Injective n.constant) (d : BlockData V)
    (names : memberNames n block = d.names) (levels : us.map (level n) = d.lps.map ConLeche.Level.param)
    (numParams : params.length = d.nP) (numNames : d.names.length = d.k)
    (canonical : params.map (fun x => (term n idx x).eraseFVarTys) = ConLeche.nestPhs params.length)
    (M M' : ConLeche.Name → List Nat → V)
    (agree : ∀ c, d.names.contains c = false → M c = M' c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, M c = M' c)
    (φ : ConLeche.Name → Nat) (ps prior : List V) (X : Nat → V) (count : ps.length = d.nP)
    (read : ∀ i, i < d.k → appList (M' (d.names.getD i .anonymous) (d.lps.map φ)) ps =
      d.toLfp.holeVal φ ps X i) (ρ : Nat → V) :
    let σ := blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior
    eval M φ σ ρ ((term n idx e).eraseFVarTys.replaceApps
      (ConLeche.nestCanonSub d.names (d.lps.map .param) d.nP) 0 d.nP) =
      eval M' φ σ ρ (term n idx e) := by
  intro σ
  have clear := Uniform.crestClear uniform n idx injective canonical
  rw [names,levels,numParams] at clear
  rw [evalClearTotal d.names agree literals φ σ _ clear ρ]
  rw [candidateReplaceValue d numNames M' φ ps prior X count read]
  exact (eval_erasedEq σ (erasedEq_eraseFVarTys (term n idx e)) ρ).symm

/-- The parameter portion of the stored field opening remains canonical
when one member-hole slot is inserted before the fields. -/
theorem FieldOpeningAt.parametersCanonical {n idx params fields domains body}
    (opening : FieldOpeningAt n idx params fields domains body) :
    params.map (fun x => (term n (recursiveDepth params.length 1 idx) x).eraseFVarTys) =
      ConLeche.nestPhs params.length := by
  apply List.ext_getElem
  · simp [ConLeche.nestPhs]
  · intro i hi _
    have lt : i < params.length := by simpa using hi
    have atAll : (params ++ fields)[i]? = some params[i] := by
      rw [List.getElem?_append_left lt,List.getElem?_eq_getElem lt]
    have placed := opening.1 i params[i] atAll
    cases eq : params[i] <;> simp [eq,term,ConLeche.Expr.eraseFVarTys,ConLeche.Expr.replaceFVars] at placed
    case fvar d A =>
      have index : idx d = i := placed
      simp [ConLeche.nestPhs,term,eq,recursiveDepth,index,lt,ConLeche.Expr.eraseFVarTys,ConLeche.Expr.replaceFVars]

/-- The selected walk of an actual constructor has the candidate value
in the fixed-point operator's canonical frame. -/
theorem RecursiveOpening.candidateWalkedValue {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant) (numParams : params.length = b.numParams)
    {field domain walked : Expr}
    (walk : FieldWalk opening.annotation Γ b member params opening.minimumDepth opening.recursiveFields field domain walked)
    {V : Type _} [ConLeche.SetTheory V] (M M' : ConLeche.Name → List Nat → V)
    (normal : ConLeche.Expr) (result : ConLeche.Level) (isorts : List (List ConLeche.Level))
    (agree : ∀ c, [names.constant member.former.index].contains c = false → M c = M' c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, M c = M' c)
    (φ : ConLeche.Name → Nat) (ps prior : List V) (X : Nat → V) (count : ps.length = b.numParams)
    (read : let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
      appList (M' (names.constant member.former.index) ((familyFormals b.numUniverses).map φ)) ps =
        d.toLfp.holeVal φ ps X 0) :
    let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
    let σ := blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior
    eval M φ σ ConLeche.ρ₀ (opening.walkedTerm walked) =
      eval M' φ σ ConLeche.ρ₀ (term (declarationNames names b.recFormals)
        (recursiveDepth params.length 1 opening.depths) walked) := by
  intro d σ
  let ns := declarationNames names b.recFormals
  let idx := recursiveDepth params.length 1 opening.depths
  have uniform := FieldWalk.uniform walk opening.parameterDepthBound
  have named : memberNames ns [recursiveFamily b member] = d.names := by
    simp [memberNames,recursiveFamily,d,BlockData.ofRun,BlockData.ofStored,singleBlock,
      ConLeche.BlockShape.memberNames,Constant.translate,ns,declarationNames]
  have arity : params.length = d.nP := numParams
  have familyLevels : (universes b.numUniverses b.large.toNat).map (VLean.CoreSoundness.level ns) =
      d.lps.map ConLeche.Level.param := selectedFormals b names
  have equation := uniformCandidateReading uniform ns idx injective d named familyLevels arity
    (by change 1 = 1; rfl) (FieldOpeningAt.parametersCanonical opening.frame)
    M M' agree literals φ ps prior X count (by
      intro i valid
      have zero : i = 0 := by change i < 1 at valid; omega
      subst i
      exact read) ConLeche.ρ₀
  have namedD : d.names = [names.constant member.former.index] := rfl
  have levelsD : d.lps = familyFormals b.numUniverses := rfl
  dsimp only [σ]
  rw [← arity] at equation ⊢
  simpa only [RecursiveOpening.walkedTerm,namedD,levelsD,ns,idx] using equation

end VLean.Core.Families
