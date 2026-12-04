import Proof.AdmissionSoundness.MinorBranch
import ConLeche.Model.Inductives.StackHolePt

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

-- The graded major domain contains the supplied major. Off its parameter
-- domain a stored former yields either the empty set or the proof point.
theorem formerParameterFit {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    {D : LfpDatum V} (recorded : D ∈ m.lfpBlocks) {i : Nat} (member : i < D.k)
    (ψ : ConLeche.Name → Nat) (ps : List V) (size : ps.length = D.nP) {x : V}
    (inhabits : x ∈ˢ appList (m.M (D.member i) (D.lps.map ψ)) ps)
    (graded : IsTy (appList (m.M (D.member i) (D.lps.map ψ)) ps)) : FitsS (D.params ψ) ps := by
  apply ((m.lfp_ok D recorded).1.parsFit i member ψ ps).mp
  apply Classical.byContradiction
  intro absent
  rcases appList_junk_of_no_fit _ (m.member_mem_tower recorded member ψ) size absent with h | h
  · exact not_mem_empty x (h ▸ inhabits)
  · exact graded.ne_pt h

theorem publishedParameterFit {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j)
    (decode : ∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b)
    {g : FamilyGroupContext} {rec : Cell} {pubs : List Publication} (sealRow : Admission s j pubs)
    (out : (⟨1,.free,.familyGroup g rec⟩ : Publication) ∈ pubs)
    {f : FamilyContext} {o : Nat} (pos : MemberPosition s j g 0 o f)
    (unindexed : f.indexCount.val = 0) (n : Names)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (owner : D.member 0 = n.constant f.ind.val) (levels : D.lps = formals s f.ind)
    (np : D.nP = (s.terms f.params).length) (φ : ConLeche.Name → Nat)
    (σ ρ : Nat → V) (args : List V) (major : V)
    (typed : WellDenoted m.M φ σ ρ (familyRecType s n f))
    (fit : FitsS (evalTele m.M φ σ ((s.terms f.pre).length+1) ρ (familyRecType s n f)) (args ++ [major])) :
    FitsS (D.params φ) (args.take D.nP) := by
  obtain ⟨hm,grade,_,_⟩ := publishedMotiveSpine v groups ctors decode sealRow out pos unindexed n φ σ ρ args major fit
  have layout := (sealedPositions v groups ctors sealRow out).choose_spec.2.2.1
  obtain ⟨_,_,hp,_,hpre,_,_⟩ := pos.groupArrays
  have size := fit.length_eq
  simp only [hpre,layout,List.length_append,List.length_singleton] at size
  have len : D.nP ≤ args.length := by rw [np,hp]; omega
  apply formerParameterFit m recorded member φ _ (by simp [List.length_take,len]) (x := major)
  · simpa only [owner,levels,np] using hm
  · simpa only [owner,levels,np] using grade typed

end VLean.AdmissionSoundness
