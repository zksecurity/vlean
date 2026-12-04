import Proof.AdmissionSoundness.MotiveTyping
import Proof.AdmissionSoundness.RecursorDomain
import Proof.Families.Recursor

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open ConLeche (Name)
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

open VLean.AdmissionRules VLean.Core VLean.CoreSoundness in
theorem publishedRecursorTyped {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j)
    (decode : ∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b)
    {g : FamilyGroupContext} {rec : Cell} {pubs : List Publication} (sealRow : Admission s j pubs)
    (out : (⟨1,.free,.familyGroup g rec⟩ : Publication) ∈ pubs)
    {f : FamilyContext} {o : Nat} (pos : MemberPosition s j g 0 o f)
    (unindexed : f.indexCount.val = 0) (n : Names) {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (params : (s.terms f.params).length = D.nP) (pre : (s.terms f.pre).length = D.nP+1+D.nctors 0)
    (ψ : Name → Nat) (ℓ : Nat)
    (split : (plainRecursorFamily m D recorded member ψ (familyRecType s n f) ℓ).Split) :
    ((plainRecursorFamily m D recorded member ψ (familyRecType s n f) ℓ).fam split).leaf 0 ∈ˢ
      evalS m.M ψ (familyRecType s n f) := by
  obtain ⟨_,ds,result⟩ := publishedRecursorResult v groups ctors decode sealRow out pos unindexed n
  rw [params,pre] at result
  exact plainRecursorTyped m D recorded member ψ _ ℓ split result

-- Firing the sealed equation at the recorded constructor computes its minor
-- on precisely the stored fields. The argument works at both carrier grades.
theorem plainRecursorIota {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (ψ : Name → Nat) (type rhs : ConLeche.Expr) (ℓ j : Nat)
    (split : (plainRecursorFamily m D recorded member ψ type ℓ).Split)
    (equation : MinorEquation rhs (D.nP+1+D.nctors 0) (D.nP+1+j))
    (xs fs : List V) (pre : xs.length = D.nP+1+D.nctors 0) (fields : fs.length = equation.fields.length)
    (rhsFit : FitsS (openTele m.M ψ ConLeche.ρ₀ ConLeche.σ₀ 0 equation.domains) (xs ++ fs))
    (args : FitsS (D.params ψ) (xs.take D.nP))
    (ctor : D.HFits ψ (xs.take D.nP) (D.carrier ψ (xs.take D.nP))
      (ptAt (D.u 0 ψ) (mkTower ([] : List V))) 0 j fs)
    (recFit : FitsS (evalTele m.M ψ ConLeche.σ₀ (D.nP+1+D.nctors 0+1) ConLeche.ρ₀ type)
      (xs ++ [appList (m.M (D.ctorName 0 j) (D.lps.map ψ)) (xs.take D.nP ++ fs)])) :
    let G := plainRecursorFamily m D recorded member ψ type ℓ
    let x := appList (m.M (D.ctorName 0 j) (D.lps.map ψ)) (xs.take D.nP ++ fs)
    appList ((G.fam split).leaf 0) (xs ++ [x]) =
      appList (evalS m.M ψ rhs) (xs ++ fs) := by
  let G := plainRecursorFamily m D recorded member ψ type ℓ
  let x := appList (m.M (D.ctorName 0 j) (D.lps.map ψ)) (xs.take D.nP ++ fs)
  have size : G.rP = xs.length := pre.symm
  have fit : FitsS (G.T 0) (xs ++ [x]) := recFit
  have atIdx := (GenFam.split_mem (G := G) split (c := 0) (by decide) fit).1
  rw [size,List.take_length,List.drop_length] at atIdx
  have idx := TgtCls.idx_of_mem_Is atIdx
  have inject := (m.lfp_ok D recorded).1.ctor 0 (Nat.lt_of_lt_of_le member (m.lfp_ok D recorded).1.kN)
    j ψ (xs.take D.nP) fs (G.C.tupOf 0 []) args idx ctor
  have dec : ((G.fam split).kit xs).Dec (tagged 0 (G.C.tupOf 0 []) x) (0,j,fs) :=
    ⟨Nat.zero_lt_succ _,ctor.1,_,atIdx,ctor,congrArg (tagged 0 (G.C.tupOf 0 [])) inject⟩
  have value := equation.applyMinor m.M ψ ConLeche.σ₀ ConLeche.ρ₀ xs fs pre fields rhsFit
  have fit' : FitsS ((G.fam split).T 0) (xs ++ [] ++ [x]) := by
    rw [List.append_nil]
    exact fit
  have res := recLeaf_iota_rule (G.fam split) (c := 0) (j := j) (is := []) (Rv := evalS m.M ψ rhs)
    (by decide) pre fit' dec (by
      change appList (evalS m.M ψ rhs) (xs ++ fs) =
        appList (xs.getD (D.nP+1+j) empty) (fs ++ [])
      simpa using value)
  simpa only [List.append_nil] using res

end VLean.AdmissionSoundness
