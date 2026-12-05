import Proof.Families.MutualCandidateRead
import Proof.Families.MutualEndpointFrames
import Proof.Families.RecursivePrefixFrames

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower

/-- Both sides of the recursive accessibility relation are typed in
models of their own sized candidates, at the same walked field domains. -/
theorem MutualOpening.endpointsTyped {b L i member ctor cl Γ names}
    (opening : MutualOpening b L i member ctor cl Γ names)
    (injective : Function.Injective names.constant) (numParams : L.params.length = b.numParams)
    (closed : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (isorts : List (List ConLeche.Level))
    (φ : ConLeche.Name → Nat) (ps : List V) (count : ps.length = b.numParams)
    (candidates : ∀ X, InTupleSpace
      ((BlockData.ofRun M (mutualBlock b names normalized result) isorts).w φ)
      (BlockData.ofRun M (mutualBlock b names normalized result) isorts).toLfp.N
      ((BlockData.ofRun M (mutualBlock b names normalized result) isorts).toLfp.idx φ ps) X →
      Nonempty (MutualCandidateReading opening M normalized result isorts φ ps X))
    {position : Nat} (bound : position < ctor.numFields)
    {domain terminal cursor : Expr} {args argDomains : List Expr}
    (hit : cl.domains[position]? = some domain)
    (view : MutualFieldView opening.annotation Γ b L.params
      (max (arrayFvb cl.fields) (arrayFvb L.prefixVars)) domain terminal args argDomains cursor)
    (uniform : Uniform terminal (blockHeads b) L.params (universes b.numUniverses b.large.toNat))
    (base : Nat) (later : L.params.length+b.members.length+position ≤ base) :
    let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
    let Dom := fun k => evalF M φ (opening.walkedTerm (cl.walked.getD k (.sort .zero)))
    let R := underTeleF Dom (d.nP+d.k) 0 position (liftRel d.nP d.k ps [] (d.toLfp.accRel φ ps))
    let W := opening.walkedTerm (closeArguments args argDomains terminal)
    ∀ σ τ, recursiveUnder base (recursiveSpineDomains M φ args.length base W) R σ τ →
      IsTy (evalF M φ (openRestE W base args.length) σ) ∧
      IsTy (evalF M φ (openRestE W base args.length) τ) := by
  intro d Dom R W
  have symmetric : R.Symm := underTeleFSymm Dom (d.nP+d.k) 0 position _
    (liftRelSymm d.nP d.k ps [] (d.toLfp.accRel φ ps) (fun _ _ h => d.toLfp.accRel_symm h))
  have left : ∀ σ₀ τ₀, R σ₀ τ₀ → ∀ σ,
      SpineReach base (recursiveSpineDomains M φ args.length base W) σ₀ σ →
        IsTy (evalF M φ (openRestE W base args.length) σ) := by
    intro σ₀ τ₀ relation σ reach
    obtain ⟨X,prior,sized,length,frame,prefixFit⟩ := underTeleFCandidatePrefix d.toLfp φ ps Dom
      ctor.numFields position (Nat.le_of_lt bound) σ₀ τ₀ relation
    obtain ⟨reading⟩ := candidates X sized
    have fit := reading.prefixFit injective numParams closed count prior (by omega) prefixFit
    rw [length] at fit
    rw [frame] at reach
    exact opening.endpointFramesTyped injective numParams reading.model reading.agreements φ reading.formed
      reading.shared hit view uniform M normalized result isorts reading.away reading.literals
      ps prior X count reading.parameters fit base later σ reach
  apply recursiveUnderTyped R base _ _ left
  intro σ₀ τ₀ relation τ reach
  exact left τ₀ σ₀ (symmetric σ₀ τ₀ relation) τ reach

end VLean.Core.Families
