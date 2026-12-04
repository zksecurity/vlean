import Proof.AdmissionSoundness.RecursorMotiveLevel

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
open ConLeche (Name ConstantVal RecRule Level)
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

-- This is the fit contract on every stored equation, including at the
-- collapsed Prop carrier. The result and the major domain come from the
-- published type at exactly the prefix length used by that equation.
theorem publishedRuleFit {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j)
    (decode : ∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b)
    {g : FamilyGroupContext} {rec : Cell} {pubs : List Publication} (sealRow : Admission s j pubs)
    (out : (⟨1,.free,.familyGroup g rec⟩ : Publication) ∈ pubs)
    {f : FamilyContext} {o : Nat} (pos : MemberPosition s j g 0 o f)
    (unindexed : f.indexCount.val = 0) (n : Names)
    {V : Type _} [ConLeche.SetTheory V] {E F : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k) (own : LfpOwn E D)
    (former : D.member 0 = n.constant f.ind.val) (universes : D.lps = formals s f.ind)
    (paramCount : D.nP = (s.terms f.params).length) (noIdx : D.nIdx 0 = 0)
    (preLength : (s.terms f.pre).length = D.nP + 1 + D.nctors 0)
    (cv : ConstantVal) (type : cv.type = familyRecType s n f)
    (params : cv.levelParams = familyRecFormals s f)
    (resolved : cv.type.constsResolve E = true) (levels : cv.type.allLevelParamsDefined cv.levelParams = true)
    (graded : ∀ ψ, WellDenoted m.M ψ ConLeche.σ₀ ConLeche.ρ₀ cv.type)
    (split : ∀ ψ, (plainRecursorFamily m D recorded member ψ cv.type
      (if f.large = 1 then ψ ((declarationNames n cv.levelParams).levelParam 0) else 0)).Split)
    (extended : EnvExtS E F) {M : Name → List Nat → V} (agree : AgreeOn E m.M M)
    (φ : Name → Nat) {rl : RecRule} {idx : Nat} (ordinal : idx < D.nctors 0)
    (owner : rl.ctor = D.ctorName 0 idx) (fields : rl.nfields = D.nF 0 idx) (plain : rl.fire = .plain) :
    RecRuleFit F M φ cv (D.nP+1+D.nctors 0) (D.nP+1+D.nctors 0) rl := by
  let grade (ψ : Name → Nat) := if f.large = 1 then ψ ((declarationNames n cv.levelParams).levelParam 0) else 0
  obtain ⟨_,ds,result⟩ := publishedRecursorResult v groups ctors decode sealRow out pos unindexed n
  obtain ⟨head,b,major⟩ := publishedMajorPrefix v groups ctors decode sealRow out pos unindexed n
  rw [← type,preLength,← paramCount] at result
  rw [← type,preLength,← paramCount,← former,← universes] at major
  have formals (q : Name) (hq : q ∈ D.lps) : q ∈ cv.levelParams := by
    rw [universes] at hq
    rw [params,familyRecFormals]
    split <;> simp [hq]
  have fit := plainRuleTelescope m D recorded member cv grade extended agree own resolved levels graded
    major φ ordinal owner fields plain noIdx formals
  apply genRecRuleFitL split (by decide : 0 < 1)
    (plainRuleSpine m D recorded member cv grade agree resolved levels result φ)
    (recRuleLevelsS_plain plain) fit.1
    (plainRuleFit m D recorded member cv grade extended agree own φ ordinal owner fields plain noIdx formals) fit.2
  intro us len pre ix rest body u peel tail level
  rw [Nat.sub_self] at tail level
  change (cv.type.instantiateLevelParams cv.levelParams us).stripPis (D.nP+1+D.nctors 0) = _ at peel
  rw [← preLength,type,params] at peel
  rw [params] at len
  change u.eval φ = grade (Level.assign cv.levelParams (lv φ us))
  simpa only [grade,params] using publishedMotiveLevel v groups ctors decode sealRow out pos unindexed n
    us φ len peel tail level

end VLean.AdmissionSoundness
