import Proof.Families.DirectGenerator

set_option autoImplicit false
namespace VLean.Core.Families
open VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- At every fitting spine the stored motive and minors give a branch of the
semantic recursor. Its only possible call is on the sole recursive field. -/
theorem directRecursiveSplit {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (np : D.nP = 0) (ni : D.nIdx 0 = 0)
    (ψ : ConLeche.Name → Nat) (type : ConLeche.Expr) (ℓ : Nat) (recursive : Nat → Bool)
    (self : ∀ Y j t fs, recursive j = true → D.HFits ψ [] Y t 0 j fs →
      fs.getD 0 empty ∈ˢ app (Y 0) (unitAt (D.u 0 ψ)))
    (row : ∀ (xs : List V) (major : V),
      FitsS (evalTele m.M ψ ConLeche.σ₀ (D.nP+1+D.nctors 0+1) ConLeche.ρ₀ type) (xs ++ [major]) →
      let carrier := m.M (D.member 0) (D.lps.map ψ)
      major ∈ˢ carrier ∧
      (∀ a, a ∈ˢ carrier → app (xs.getD 0 empty) a ∈ˢ (univ ℓ : V)) ∧
      (∀ j is fs, is ∈ˢ D.idx ψ [] 0 → D.HFits ψ [] (D.carrier ψ []) is 0 j fs →
        ∀ hs : List V, hs.length = (directCallData recursive j fs).length →
        (recursive j = true → hs.getD 0 empty ∈ˢ app (xs.getD 0 empty) (fs.getD 0 empty)) →
        appList (xs.getD (1+j) empty) (fs ++ hs) ∈ˢ
          app (xs.getD 0 empty) (appList (m.M (D.ctorName 0 j) (D.lps.map ψ)) fs)) ∧
      (ℓ ≠ 0 → D.w ψ = 0 → D.nctors 0 ≤ 1 ∧
        ∀ j is fs, D.HFits ψ [] (D.carrier ψ []) is 0 j fs → ∀ x ∈ fs, x = pt)) :
    (directRecursorFamily m D recorded member ψ type ℓ recursive).Split := by
  let G := directRecursorFamily m D recorded member ψ type ℓ recursive
  intro c hc xs x fit
  obtain rfl : c = 0 := by omega
  have len := fit.length_eq
  change (xs ++ [x]).length = D.nP+1+D.nctors 0+1 at len
  have hlen : xs.length = D.nP+1+D.nctors 0 := by simpa using len
  change G.Good (xs.take G.rP) ∧ G.C.Live (xs.take G.rP) 0 ∧
    FitsS (G.C.ids (xs.take G.rP) 0) (xs.drop G.rP) ∧ _
  have rp : G.rP = xs.length := hlen.symm
  rw [rp,List.take_length,List.drop_length,List.append_nil]
  obtain ⟨major,motive,minor,license⟩ := row xs x fit
  have emp : xs.take D.nP = [] := by simp [np]
  have params : FitsS (D.params ψ) [] := FitsS_nil_of_len_zero _ np
  have live : G.C.Live xs 0 := ⟨trivial,by rw [show G.C.ps 0 xs = [] from emp]; exact params⟩
  have none : FitsS (G.C.ids xs 0) [] := FitsS_nil_of_len_zero _ ni
  have fitting {j is fs} (hf : G.C.fit xs 0 is j fs) :
      D.HFits ψ [] (D.carrier ψ []) is 0 j fs := by
    change D.HFits ψ (xs.take D.nP) (D.carrier ψ (xs.take D.nP)) is 0 j fs at hf
    rwa [emp] at hf
  have index {i} (hi : i ∈ˢ G.C.Is xs 0) : i ∈ˢ D.idx ψ [] 0 := by
    rw [TgtCls.Is_of live,show G.C.ps 0 xs = [] from emp] at hi
    exact hi
  refine ⟨GenFam.good_of ?_ ?_ ?_ ?_ (directClassInd m D recorded member ψ type ℓ recursive xs np ni
      (fun Y _ j t fs => self Y j t fs)),live,none,?_⟩
  · intro c hc hl is hi a ha
    obtain rfl : c = 0 := by omega
    obtain rfl : is = [] := List.length_eq_zero_iff.mp (hi.length_eq.trans ni)
    rw [← TgtCls.former_eq G.ok hc hl hi,show G.C.ps 0 xs = [] from emp] at ha
    change app (xs.getD D.nP empty) a ∈ˢ (univ ℓ : V)
    rw [np]
    exact motive a ha
  · intro c hc j hj i fs hi hf q hq
    obtain rfl : c = 0 := by omega
    change q ∈ directCallData recursive j fs at hq
    cases h : recursive j with
    | false => simp [directCallData,h] at hq
    | true =>
      have rowIn : q ∈ [directIH fs] := by simpa [directCallData,h] using hq
      obtain rfl := List.mem_singleton.mp rowIn
      refine ⟨by change 0 < 1; decide,fun bs _ => tagged_mem_unionSet (by change 0 < 1; decide)
        (TgtCls.tupOf_mem_Is live none) ?_⟩
      change fs.getD 0 empty ∈ˢ app (D.carrier ψ (xs.take D.nP) 0) (unitAt (D.u 0 ψ))
      rw [emp]
      exact self _ j i fs h (fitting hf)
  · intro c hc j hj i fs hi hf hs len calls
    obtain rfl : c = 0 := by omega
    have read : recursive j = true → hs.getD 0 empty ∈ˢ app (xs.getD 0 empty) (fs.getD 0 empty) := by
      intro recursiveHere
      change hs.length = (directCallData recursive j fs).length at len
      simp only [directCallData,recursiveHere,ite_true,List.length_singleton] at len
      obtain ⟨ih,rfl⟩ := List.length_eq_one_iff.mp len
      have got := calls 0 (directIH fs) ih
        (by change (directCallData recursive j fs)[0]? = _; simp [directCallData,recursiveHere]) rfl
      change ih ∈ˢ app (xs.getD D.nP empty) (fs.getD 0 empty) at got
      rw [np] at got
      exact got
    have constructed := (m.lfp_ok D recorded).1.ctor 0 (G.ok.lt_N hc) j ψ [] fs i params (index hi) (fitting hf)
    have branch := minor j i fs (index hi) (fitting hf) hs len read
    rw [List.nil_append] at constructed
    rw [constructed] at branch
    change appList (xs.getD (D.nP+1+j) empty) (fs ++ hs) ∈ˢ
      app (xs.getD D.nP empty) (D.inj ψ 0 j fs)
    rw [np,Nat.zero_add]
    exact branch
  · intro wide c hc prop i _ j fs k gs hfs hgs
    obtain rfl : c = 0 := by omega
    obtain ⟨one,erased⟩ := license wide prop
    have jf : j < D.nctors 0 := hfs.1
    have kg : k < D.nctors 0 := hgs.1
    obtain rfl : j = k := by omega
    exact ⟨rfl,(List.eq_replicate_iff.mpr ⟨hfs.2.1.length_eq,erased j i fs (fitting hfs)⟩).trans
      (List.eq_replicate_iff.mpr ⟨hgs.2.1.length_eq,erased j i gs (fitting hgs)⟩).symm⟩
  · change x ∈ˢ appList (m.M (D.member 0) (D.lps.map ψ)) (xs.take D.nP)
    rwa [emp]

end VLean.Core.Families
