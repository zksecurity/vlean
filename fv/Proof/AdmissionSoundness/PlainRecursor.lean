import Proof.AdmissionSoundness.MotiveTyping
import Proof.AdmissionSoundness.RecursorDomain
import ConLeche.Model.Inductives.GenRecFinal
import ConLeche.Model.Inductives.GenExtraRows
import ConLeche.Model.RuleEqsSound

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open ConLeche (Name)
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

-- The recursor has parameters, one motive, one minor per constructor and
-- one major. Its motive and minor are read at their actual binder positions.
noncomputable def plainRecursorFamily {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (ψ : Name → Nat) (type : ConLeche.Expr) (ℓ : Nat) :
    GenFam V m.M 1 (fun _ => D.nP + 1 + D.nctors 0) where
  C := TgtCls.single D ψ (fun xs => xs.take D.nP) (fun _ => 0) (fun _ _ => True)
  ok := ⟨fun _ _ => (m.lfp_ok D recorded).1,fun _ _ => member⟩
  ℓ := ℓ
  rP := D.nP + 1 + D.nctors 0
  hrP := fun _ _ => Nat.le_refl _
  T := fun _ => evalTele m.M ψ ConLeche.σ₀ _ ConLeche.ρ₀ type
  mot := fun xs _ _ x => app (xs.getD D.nP empty) x
  mn := fun xs _ j => xs.getD (D.nP+1+j) empty
  ihd := fun _ _ _ _ => []

-- The graph recursion uses only the constructor selected by the fixed
-- point's case analysis. FamilyHyps installed no recursive calls, so the
-- induction step has no predecessors, also when the carrier lies in Prop.
private theorem plainClassInd {M : Name → List Nat → V} {K : Nat} {nT : Nat → Nat}
    (G : GenFam V M K nT) (xs : List V) (noCalls : ∀ c j fs, G.ihd xs c j fs = []) :
    G.C.ClassInd K (G.call xs) xs := by
  intro P step x hx
  obtain ⟨e,he⟩ := TgtCls.dec_of_mem G.ok hx
  apply step x hx ⟨e,he,?_⟩
  intro y hy
  obtain ⟨q,hq,_⟩ := (mem_famPred.mp hy).2
  rw [noCalls] at hq
  contradiction

-- The motive and minor readouts below are applications of the stored terms
-- at this fitting spine. The recorded constructor law identifies the value
-- in the minor's target with the tagged injection of the fixed point.
theorem plainRecursorSplit {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (unindexed : D.nIdx 0 = 0) (ψ : Name → Nat) (type : ConLeche.Expr) (ℓ : Nat)
    (row : ∀ (xs : List V) (major : V),
      FitsS (evalTele m.M ψ ConLeche.σ₀ (D.nP+1+D.nctors 0+1) ConLeche.ρ₀ type) (xs ++ [major]) →
      let ps := xs.take D.nP
      let carrier := appList (m.M (D.member 0) (D.lps.map ψ)) ps
      FitsS (D.params ψ) ps ∧ major ∈ˢ carrier ∧
      (∀ a, a ∈ˢ carrier → app (xs.getD D.nP empty) a ∈ˢ (univ ℓ : V)) ∧
      (∀ j is fs, is ∈ˢ D.idx ψ ps 0 → D.HFits ψ ps (D.carrier ψ ps) is 0 j fs →
        appList (xs.getD (D.nP+1+j) empty) fs ∈ˢ
          app (xs.getD D.nP empty) (appList (m.M (D.ctorName 0 j) (D.lps.map ψ)) (ps ++ fs))) ∧
      (ℓ ≠ 0 → D.w ψ = 0 → D.nctors 0 ≤ 1 ∧
        ∀ j is fs, D.HFits ψ ps (D.carrier ψ ps) is 0 j fs → ∀ x ∈ fs, x = pt)) :
    (plainRecursorFamily m D recorded member ψ type ℓ).Split := by
  let G := plainRecursorFamily m D recorded member ψ type ℓ
  intro c hc xs x fit
  obtain rfl : c = 0 := by omega
  have len := fit.length_eq
  change (xs ++ [x]).length = D.nP+1+D.nctors 0+1 at len
  have hlen : xs.length = D.nP+1+D.nctors 0 := by simpa using len
  change G.Good (xs.take G.rP) ∧ G.C.Live (xs.take G.rP) 0 ∧
    FitsS (G.C.ids (xs.take G.rP) 0) (xs.drop G.rP) ∧ _
  have rp : G.rP = xs.length := hlen.symm
  rw [rp,List.take_length,List.drop_length,List.append_nil]
  obtain ⟨params,major,motive,minor,license⟩ := row xs x fit
  have live : G.C.Live xs 0 := ⟨trivial,params⟩
  have none : FitsS (G.C.ids xs 0) [] := FitsS_nil_of_len_zero _ unindexed
  refine ⟨GenFam.good_of ?_ ?_ ?_ ?_ (plainClassInd G xs (fun _ _ _ => rfl)),live,none,major⟩
  · intro c hc hl is hi a ha
    obtain rfl : c = 0 := by omega
    obtain rfl : is = [] := List.length_eq_zero_iff.mp (hi.length_eq.trans unindexed)
    rw [← TgtCls.former_eq G.ok hc hl hi,List.append_nil] at ha
    exact motive a ha
  · intro c hc j hj i fs hi hf q hq
    contradiction
  · intro c hc j hj i fs hi hf hs len _
    obtain rfl : c = 0 := by omega
    obtain rfl : hs = [] := List.length_eq_zero_iff.mp len
    rw [List.append_nil]
    have atIndex := TgtCls.idx_of_mem_Is hi
    have constructed := (m.lfp_ok D recorded).1.ctor 0 (G.ok.lt_N hc) j ψ (xs.take D.nP) fs i params atIndex hf
    have branch := minor j i fs atIndex hf
    rw [constructed] at branch
    exact branch
  · intro wide c hc prop i _ j fs k gs hfs hgs
    obtain rfl : c = 0 := by omega
    obtain ⟨one,erased⟩ := license wide prop
    have jf : j < D.nctors 0 := hfs.1
    have kg : k < D.nctors 0 := hgs.1
    obtain rfl : j = k := by omega
    refine ⟨rfl,?_⟩
    have lf := hfs.2.1.length_eq
    have lg := hgs.2.1.length_eq
    calc fs = List.replicate (D.nF 0 j) pt := List.eq_replicate_iff.mpr ⟨lf,erased j i fs hfs⟩
         _ = gs := (List.eq_replicate_iff.mpr ⟨lg,erased j i gs hgs⟩).symm

-- At a fitting spine the stored codomain reads the motive and the major
-- from the same argument list used by the semantic recursor.
theorem plainRecursorBody {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (ψ : Name → Nat) (type : ConLeche.Expr) (ℓ : Nat) {ds : List ConLeche.Expr}
    (result : type.stripPis (D.nP+1+D.nctors 0+1) =
      some (ds,.app (.bvar (D.nP+1+D.nctors 0-D.nP)) (.bvar 0)))
    (as : List V) (fit : FitsS (teleS m.M ψ (D.nP+1+D.nctors 0+1) type) as) :
    (plainRecursorFamily m D recorded member ψ type ℓ).B 0 as =
      bodyS m.M ψ (D.nP+1+D.nctors 0+1) type as := by
  let pre := D.nP+1+D.nctors 0
  have len : as.length = pre+1 := fit.length_eq
  have shorter : as.dropLast.length = pre := by simp [len]
  have hn : D.nP < pre := by dsimp [pre]; omega
  unfold bodyS
  rw [piBody_of_stripPis _ _ result,eval_app,eval_bvar,eval_bvar]
  change app ((as.dropLast.take pre).getD D.nP empty) (as.getLastD pt) = _
  rw [List.take_of_length_le (Nat.le_of_eq shorter)]
  congr 1
  · have h := pushList_rev as ConLeche.ρ₀ len D.nP (by omega)
    rw [show pre+1-1-D.nP = pre-D.nP by omega] at h
    rw [h]
    have h' := fit.eq_dropLast
    have idx : as[D.nP]? = some as[D.nP] := by simp [show D.nP < as.length by omega]
    conv at idx => lhs; rw [h',List.getElem?_append_left (by omega)]
    simp [List.getD_eq_getElem?_getD,idx]
  · have h := pushList_rev as ConLeche.ρ₀ len pre (by omega)
    rw [show pre+1-1-pre = 0 by omega] at h
    rw [h]
    have h' := fit.eq_dropLast
    have idx : as[pre]? = some as[pre] := by simp [show pre < as.length by omega]
    conv at idx => lhs; rw [h',List.getElem?_append_right (by omega),shorter,Nat.sub_self]
    exact Option.some.inj idx

-- The result equation is read off the body of the published type. The same
-- recorded fixed point supplies the graph leaf and its telescope.
theorem plainRecursorTyped {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (ψ : Name → Nat) (type : ConLeche.Expr) (ℓ : Nat)
    (split : (plainRecursorFamily m D recorded member ψ type ℓ).Split)
    {ds : List ConLeche.Expr}
    (result : type.stripPis (D.nP+1+D.nctors 0+1) =
      some (ds,.app (.bvar (D.nP+1+D.nctors 0-D.nP)) (.bvar 0))) :
    ((plainRecursorFamily m D recorded member ψ type ℓ).fam split).leaf 0 ∈ˢ evalS m.M ψ type := by
  let G := plainRecursorFamily m D recorded member ψ type ℓ
  apply recLeaf_const_ty (G.fam split) (c := 0) (by decide)
  · rw [result]; rfl
  · exact TeleEq.refl _
  · exact plainRecursorBody m D recorded member ψ type ℓ result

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
