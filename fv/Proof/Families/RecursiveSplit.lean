import Proof.Families.RecursiveRecursor

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

/-- The semantic recursion step uses the actual generated calls and
hypotheses; its induction comes from the fixed-point call condition. -/
theorem recursiveRecursorSplit {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (ψ : ConLeche.Name → Nat) (type : ConLeche.Expr) (ℓ : Nat)
    (calls : List V → Nat → Nat → List V → List (GenIh V))
    (row : ∀ (xs : List V) (major : V),
      FitsS (evalTele m.M ψ ConLeche.σ₀ (D.nP+1+D.nctors 0+D.nIdx 0+1) ConLeche.ρ₀ type) (xs ++ [major]) →
      let G := recursiveRecursorFamily m D recorded member ψ type ℓ calls
      let rP := D.nP+1+D.nctors 0
      let pre := xs.take rP
      let ps := pre.take D.nP
      let is := xs.drop rP
      let fam := appList (m.M (D.member 0) (D.lps.map ψ))
      FitsS (D.params ψ) ps ∧ FitsS (D.ids 0 ψ ps) is ∧ major ∈ˢ fam (ps ++ is) ∧
      (∀ ys, FitsS (D.ids 0 ψ ps) ys → ∀ a, a ∈ˢ fam (ps ++ ys) →
        appList (pre.getD D.nP empty) (ys ++ [a]) ∈ˢ (univ ℓ : V)) ∧
      (∀ j i fs, i ∈ˢ D.idx ψ ps 0 → D.HFits ψ ps (D.carrier ψ ps) i 0 j fs →
        ∀ hs : List V, hs.length = (calls pre 0 j fs).length →
          (∀ (l : Nat) (q : GenIh V) (h : V), (calls pre 0 j fs)[l]? = some q → hs[l]? = some h →
            h ∈ˢ piTele q.tele (fun bs => G.F pre q.t (G.C.tupOf q.t (q.is bs)) (q.x bs))) →
          appList (pre.getD (D.nP+1+j) empty) (fs ++ hs) ∈ˢ appList (pre.getD D.nP empty)
            (projList (D.nIdx 0) i ++ [appList (m.M (D.ctorName 0 j) (D.lps.map ψ)) (ps ++ fs)])) ∧
      (ℓ ≠ 0 → D.w ψ = 0 → ∀ j k i fs gs, i ∈ˢ D.idx ψ ps 0 →
        D.HFits ψ ps (D.carrier ψ ps) i 0 j fs → D.HFits ψ ps (D.carrier ψ ps) i 0 k gs → j = k ∧ fs = gs) ∧
      GenCallCrest G.C 1 D ψ (fun front => front.take D.nP) calls pre) :
    (recursiveRecursorFamily m D recorded member ψ type ℓ calls).Split := by
  let G := recursiveRecursorFamily m D recorded member ψ type ℓ calls
  intro c hc xs x fit
  obtain rfl : c = 0 := by omega
  let pre := xs.take G.rP
  obtain ⟨params,indices,major,motive,minor,license,crest⟩ := row xs x fit
  have live : G.C.Live pre 0 := ⟨trivial,params⟩
  refine ⟨GenFam.good_of ?_ (recursiveCallLanding m D recorded member ψ type ℓ calls pre crest)
    ?_ ?_ (recursiveClassInd m D recorded member ψ type ℓ calls pre crest),live,indices,major⟩
  · intro c hc hl is hi a ha
    obtain rfl : c = 0 := by omega
    rw [← TgtCls.former_eq G.ok hc hl hi] at ha
    exact motive is hi a ha
  · intro c hc j hj i fs hi hf hs len ih
    obtain rfl : c = 0 := by omega
    have atIndex := TgtCls.idx_of_mem_Is hi
    have value := (m.lfp_ok D recorded).1.ctor 0 (G.ok.lt_N hc) j ψ (pre.take D.nP) fs i params atIndex hf
    have branch := minor j i fs atIndex hf hs len ih
    change appList (pre.getD (D.nP+1+j) empty) (fs ++ hs) ∈ˢ appList (pre.getD D.nP empty)
      (projList (D.nIdx 0) i ++ [appList (m.M (D.ctorName 0 j) (D.lps.map ψ)) (pre.take D.nP ++ fs)]) at branch
    rw [value] at branch
    exact branch
  · intro wide c hc prop i hi j fs k gs hfs hgs
    obtain rfl : c = 0 := by omega
    exact license wide prop j k i fs gs (TgtCls.idx_of_mem_Is hi) hfs hgs

end VLean.TermAdmission
