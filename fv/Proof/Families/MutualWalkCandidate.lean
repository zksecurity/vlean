import Proof.Families.MutualCandidateTelescope
import Proof.Families.MutualSeparation
import Proof.Families.RecursiveWalkCandidate

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- The parameter portion of the stored field opening remains canonical
for any number of member holes inserted before the fields. -/
theorem FieldOpeningAt.parametersCanonicalK {n idx params fields domains body}
    (opening : FieldOpeningAt n idx params fields domains body) (holes : Nat) :
    params.map (fun x => (term n (recursiveDepth params.length holes idx) x).eraseFVarTys) =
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

theorem mutualBlockData_names {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level)
    (isorts : List (List ConLeche.Level)) :
    (BlockData.ofRun M (mutualBlock b n normalized result) isorts).names = blockFormerNames b n :=
  mutualBlock_memberNames b n normalized result

theorem mutualBlockData_k {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level)
    (isorts : List (List ConLeche.Level)) :
    (BlockData.ofRun M (mutualBlock b n normalized result) isorts).k = b.members.length :=
  mutualBlock_k b n normalized result

/-- A walked term uniform over the whole block has, in the fixed-point
operator's canonical frame, the value of its raw translation in the actual
candidate model. All member formers are read at the candidate's parameters;
the models agree totally away from the former names and on literal guards. -/
theorem MutualOpening.candidateUniformValue {b L i member c cl G n}
    (o : MutualOpening b L i member c cl G n)
    (injective : Function.Injective n.constant) (numParams : L.params.length = b.numParams)
    {walked : Expr}
    (uniform : Uniform walked (blockHeads b) L.params (universes b.numUniverses b.large.toNat))
    {V : Type _} [ConLeche.SetTheory V] (M M' : ConLeche.Name → List Nat → V)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (isorts : List (List ConLeche.Level))
    (agree : ∀ c, (blockFormerNames b n).contains c = false → M c = M' c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, M c = M' c)
    (φ : ConLeche.Name → Nat) (ps prior : List V) (X : Nat → V) (count : ps.length = b.numParams)
    (read : ∀ k (hk : k < b.members.length),
      appList (M' (n.constant b.members[k].former.index) ((familyFormals b.numUniverses).map φ)) ps =
        (BlockData.ofRun M (mutualBlock b n normalized result) isorts).toLfp.holeVal φ ps X k) :
    let d := BlockData.ofRun M (mutualBlock b n normalized result) isorts
    let σ := blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) prior
    eval M φ σ ConLeche.ρ₀ (o.walkedTerm walked) =
      eval M' φ σ ConLeche.ρ₀ (term (declarationNames n b.recFormals)
        (recursiveDepth L.params.length b.members.length o.depths) walked) := by
  intro d σ
  let ns := declarationNames n b.recFormals
  let idx := recursiveDepth L.params.length b.members.length o.depths
  have lt : i < b.members.length := (List.getElem?_eq_some_iff.mp o.memberAt).1
  have namesD : d.names = blockFormerNames b n := mutualBlockData_names M b n normalized result isorts
  have kD : d.k = b.members.length := mutualBlockData_k M b n normalized result isorts
  have levelsD : d.lps = familyFormals b.numUniverses :=
    mutualBlock_lps b n normalized result (by omega)
  have named : memberNames ns (blockHeads b) = d.names := by
    rw [namesD]; exact memberNames_blockHeads b ns
  have arity : L.params.length = d.nP := numParams
  have familyLevels : (universes b.numUniverses b.large.toNat).map (VLean.CoreSoundness.level ns) =
      d.lps.map ConLeche.Level.param := by rw [levelsD]; exact selectedFormals b n
  have numNames : d.names.length = d.k := by rw [namesD,kD]; simp [blockFormerNames]
  have equation := uniformCandidateReading uniform ns idx injective d named familyLevels arity
    numNames (FieldOpeningAt.parametersCanonicalK o.frame b.members.length)
    M M' (by rw [namesD]; exact agree) literals φ ps prior X count (by
      intro k valid
      rw [kD] at valid
      have name : d.names.getD k .anonymous = n.constant b.members[k].former.index := by
        rw [namesD]; simp [blockFormerNames,List.getD_eq_getElem?_getD,valid]
      rw [name,levelsD]
      exact read k valid) ConLeche.ρ₀
  dsimp only [σ]
  rw [← arity] at equation ⊢
  rw [namesD,levelsD] at equation
  exact equation

end VLean.Core.Families
