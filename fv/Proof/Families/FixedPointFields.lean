import Proof.Families.ParameterScope
import ConLeche.Model.Inductives.BlockRead

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory.Tower

-- The two models here are the actual prefix and the former stage. The
-- family data uses the first model while the constructor is checked in
-- the second. Reference locality and agreement identify their parameters.
theorem PlainConstructor.fixedPointFields {Γ ΓF ΓR : Context} {roles : Roles}
    {ann : Nat → Option Nat} {b : Block} {member : Member} {c : Constructor}
    {params pre pd : List Expr} {motive minor shifted z : Expr} {w l : Level} {erased : Bool}
    (family : PlainMember roles ann Γ b member)
    (shift : LInst member.former.type (universes b.numUniverses b.large.toNat) shifted)
    (opening : Opens ann Γ false 0 shifted params pd z)
    (ctor : PlainConstructor ann ΓF ΓR b member c params pre motive minor l erased)
    (levels : BlockLevel w l)
    (fClosed : Closed b.numUniverses member.former.type) (cClosed : Closed b.numUniverses c.type)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {E EF : ConLeche.Env} (m : EnvModel V E)
    (mF : EnvModel V EF) (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n E)
    (old : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n EF) (stageF : CoreSoundness.Recursive.Agreements ΓF.1 ΓF.2 n EF)
    (agree : AgreeOn E m.M mF.M)
    (literals : ∀ nm ∈ ConLeche.litGuardNames, m.M nm = mF.M nm)
    (cl : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (φ : ConLeche.Name → Nat) :
    let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
    let normalized := preparedFormer b n member.former.type params w
    let result := preparedLevel b n w
    let pars := teleS m.M φ params.length normalized
    TeleEq (teleS mF.M φ params.length T) pars ∧
    ∀ ps, FitsS pars ps → (∃ η, result.eval η ≠ 0) →
      TeleIn (result.eval φ) (evalTele mF.M φ ConLeche.σ₀ c.numFields
        (pushList ps ConLeche.ρ₀) (piBody params.length T)) := by
  intro T normalized result pars
  let ps := familyFormals b.numUniverses
  let ns := declarationNames n b.recFormals
  let ψ := restrictLv ps φ
  have eqPrior := preparedParameters (w := w) fClosed family.formed shift opening n m ag φ
  obtain ⟨_,_,ck,_⟩ := family.formed
  have refs := TermAdmission.closedCheckResolves m (agreementsAtFormals (Γ := Γ) ag ps).environment ck fClosed.1
  have kept := Locality.plainKept shift (resolvedNames (declarationNames n ps) _ id refs)
  have carry := parameterTele_agree ns params (opening.parameterReferences cl kept)
    (fun c h => agree _ h) literals ψ emptyWorld ConLeche.σ₀
  change TeleEq pars (parameterTele m.M ψ ns emptyWorld ConLeche.σ₀ params) at eqPrior
  rw [carry] at eqPrior
  obtain ⟨shape,size⟩ := ctor.fieldTelescope family shift opening fClosed cClosed n mF old stageF ψ
  have types : T.allLevelParamsDefined ps = true :=
    templateLevels n ps _ (by simpa [ps,familyFormals] using cClosed.2.2)
  have agrees (p) (hp : p ∈ ps) : φ p = ψ p := by simp [ψ,restrictLv,hp]
  refine ⟨?_,?_⟩
  · rw [show teleS mF.M φ params.length T = teleS mF.M ψ params.length T from evalTele_congr_φ agrees _ _ types]
    exact teleEq_trans shape eqPrior.symm
  · intro values fit positive
    obtain ⟨η,hw⟩ := positive
    rw [show result.eval φ = (level ns w).eval ψ from formalLevel_eval ..,levels.eval ns ψ,
      evalTele_congr_φ agrees c.numFields _ (piBody_allLevelParamsDefined params.length types)]
    refine size values (eqPrior.fitsS_iff.mp fit) ⟨restrictLv ps η,?_⟩
    rwa [← levels.eval ns,← formalLevel_eval ps η (level ns w)]

end VLean.Core.Families
