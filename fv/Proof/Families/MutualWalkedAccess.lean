import Proof.Families.MutualTeleAcc
import Proof.Families.MutualEndpointsTyped

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower

/-- Endpoint typing of every recursive walked field, from the candidate
readings of the whole block. -/
theorem MutualOpening.candidateEndpointsTyped {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (injective : Function.Injective names.constant) (numParams : L.params.length = b.numParams)
    (closed : (c.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (isorts : List (List ConLeche.Level))
    (φ : ConLeche.Name → Nat) (ps : List V) (count : ps.length = b.numParams)
    (candidates : ∀ X, InTupleSpace
      ((BlockData.ofRun M (mutualBlock b names normalized result) isorts).w φ)
      (BlockData.ofRun M (mutualBlock b names normalized result) isorts).toLfp.N
      ((BlockData.ofRun M (mutualBlock b names normalized result) isorts).toLfp.idx φ ps) X →
      Nonempty (MutualCandidateReading opening M normalized result isorts φ ps X)) :
    let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
    let Dom := fun j => evalF M φ (opening.walkedTerm (cl.walked.getD j (.sort .zero)))
    opening.EndpointsTyped M φ (fun j => underTeleF Dom (d.nP+d.k) 0 j
      (liftRel d.nP d.k ps [] (d.toLfp.accRel φ ps))) := by
  intro d Dom j bound domain terminal cursor args argDomains hit view _ uniform
  exact opening.endpointsTyped injective numParams closed M normalized result isorts φ ps count
    candidates bound hit view uniform (opening.argumentBase j) (Nat.le_max_left _ _)

/-- The whole accessibility telescope of a mutual constructor, with
endpoint typing discharged from the candidate readings. Field smallness
remains an explicit input. -/
theorem MutualOpening.candidateWalkedAccessible {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (injective : Function.Injective names.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (numParams : L.params.length = b.numParams)
    (closed : (c.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (isorts : List (List ConLeche.Level))
    (φ : ConLeche.Name → Nat) (ps : List V) (count : ps.length = b.numParams)
    (candidates : ∀ X, InTupleSpace
      ((BlockData.ofRun M (mutualBlock b names normalized result) isorts).w φ)
      (BlockData.ofRun M (mutualBlock b names normalized result) isorts).toLfp.N
      ((BlockData.ofRun M (mutualBlock b names normalized result) isorts).toLfp.idx φ ps) X →
      Nonempty (MutualCandidateReading opening M normalized result isorts φ ps X))
    (Q : Nat → Nat → Prop)
    (levels : ∀ q arity, Q q arity → q < L.params.length + b.members.length)
    (targets : ∀ t (h : t < b.members.length), Q (L.params.length + t) b.members[t].numIndices)
    (pointFree : let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
      d.w φ ≠ 0 → PtFreeOnF Q (liftRel d.nP d.k ps [] (d.toLfp.accRel φ ps)))
    (small : let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
      let Dom := fun j => evalF M φ (opening.walkedTerm (cl.walked.getD j (.sort .zero)))
      ∀ j, j < c.numFields → ∀ σ τ, underTeleF Dom (d.nP+d.k) 0 j
        (liftRel d.nP d.k ps [] (d.toLfp.accRel φ ps)) σ τ → SmallAt (d.w φ) (Dom j σ)) :
    let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
    let Dom := fun j => evalF M φ (opening.walkedTerm (cl.walked.getD j (.sort .zero)))
    TeleAccF (d.w φ) (opening.selectedBound M φ (d.w φ)) Q Dom (d.nP+d.k) 0 c.numFields
      (liftRel d.nP d.k ps [] (d.toLfp.accRel φ ps)) :=
  opening.walkedAccessible injective distinct numParams M normalized result isorts φ ps Q levels targets
    pointFree (opening.candidateEndpointsTyped injective numParams closed M normalized result isorts
      φ ps count candidates) small

end VLean.Core.Families
