import ConLeche.Model.Inductives.GenRecFinal
import ConLeche.Model.Inductives.GenExtraRows
import ConLeche.Model.RuleEqsSound

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche (Name)
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

-- The recursor has parameters, one motive, one minor per constructor and
-- one major. Its motive and minor are read at their actual binder positions.
noncomputable def recursorFamilyWith {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (ψ : Name → Nat) (type : ConLeche.Expr) (ℓ : Nat)
    (calls : List V → Nat → Nat → List V → List (GenIh V)) :
    GenFam V m.M 1 (fun _ => D.nP + 1 + D.nctors 0) where
  C := TgtCls.single D ψ (fun xs => xs.take D.nP) (fun _ => 0) (fun _ _ => True)
  ok := ⟨fun _ _ => (m.lfp_ok D recorded).1,fun _ _ => member⟩
  ℓ := ℓ
  rP := D.nP + 1 + D.nctors 0
  hrP := fun _ _ => Nat.le_refl _
  T := fun _ => evalTele m.M ψ ConLeche.σ₀ _ ConLeche.ρ₀ type
  mot := fun xs _ _ x => app (xs.getD D.nP empty) x
  mn := fun xs _ j => xs.getD (D.nP+1+j) empty
  ihd := calls

noncomputable abbrev plainRecursorFamily {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (ψ : Name → Nat) (type : ConLeche.Expr) (ℓ : Nat) :
    GenFam V m.M 1 (fun _ => D.nP + 1 + D.nctors 0) :=
  recursorFamilyWith m D recorded member ψ type ℓ (fun _ _ _ _ => [])

-- The graph recursion uses only the constructor selected by the fixed
-- point's case analysis. Plain fields contribute no recursive calls, so the
-- induction step has no predecessors, also when the carrier lies in Prop.
theorem plainClassInd {M : Name → List Nat → V} {K : Nat} {nT : Nat → Nat}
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
    {calls : List V → Nat → Nat → List V → List (GenIh V)}
    (split : (recursorFamilyWith m D recorded member ψ type ℓ calls).Split)
    {ds : List ConLeche.Expr}
    (result : type.stripPis (D.nP+1+D.nctors 0+1) =
      some (ds,.app (.bvar (D.nP+1+D.nctors 0-D.nP)) (.bvar 0))) :
    ((recursorFamilyWith m D recorded member ψ type ℓ calls).fam split).leaf 0 ∈ˢ evalS m.M ψ type := by
  let G := recursorFamilyWith m D recorded member ψ type ℓ calls
  apply recLeaf_const_ty (G.fam split) (c := 0) (by decide)
  · rw [result]; rfl
  · exact TeleEq.refl _
  · exact plainRecursorBody m D recorded member ψ type ℓ result

end VLean.TermAdmission
