import Proof.Families.MutualRecursor

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

/-- Read all motives and minors at the common prefix. Simultaneous
fixed-point induction then supplies the mutual recursor's semantic split. -/
theorem mutualRecursorSplit {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks)
    (ψ : ConLeche.Name → Nat) (types : Nat → ConLeche.Expr) (ℓ : Nat)
    (calls : List V → Nat → Nat → List V → List (GenIh V))
    (row : ∀ c, c < D.k → ∀ (xs : List V) (major : V),
      FitsS (evalTele m.M ψ ConLeche.σ₀ (mutualRecursorPrefix D+D.nIdx c+1) ConLeche.ρ₀ (types c))
        (xs ++ [major]) →
      let G := mutualRecursorFamily m D recorded ψ types ℓ calls
      let pre := xs.take (mutualRecursorPrefix D)
      let ps := pre.take D.nP
      let is := xs.drop (mutualRecursorPrefix D)
      FitsS (D.params ψ) ps ∧ FitsS (D.ids c ψ ps) is ∧
      major ∈ˢ appList (m.M (D.member c) (D.lps.map ψ)) (ps ++ is) ∧
      (∀ d, d < D.k → ∀ ys, FitsS (D.ids d ψ ps) ys → ∀ a,
        a ∈ˢ appList (m.M (D.member d) (D.lps.map ψ)) (ps ++ ys) →
        appList (pre.getD (D.nP+d) empty) (ys ++ [a]) ∈ˢ (univ ℓ : V)) ∧
      (∀ d, d < D.k → ∀ j i fs, i ∈ˢ D.idx ψ ps d → D.HFits ψ ps (D.carrier ψ ps) i d j fs →
        ∀ hs : List V, hs.length = (calls pre d j fs).length →
          (∀ (l : Nat) (q : GenIh V) (h : V), (calls pre d j fs)[l]? = some q → hs[l]? = some h →
            h ∈ˢ piTele q.tele (fun bs => G.F pre q.t (G.C.tupOf q.t (q.is bs)) (q.x bs))) →
          appList (pre.getD (mutualMinorOffset D d+j) empty) (fs ++ hs) ∈ˢ
            appList (pre.getD (D.nP+d) empty)
              (projList (D.nIdx d) i ++ [appList (m.M (D.ctorName d j) (D.lps.map ψ)) (ps ++ fs)])) ∧
      (ℓ ≠ 0 → D.w ψ = 0 → ∀ d, d < D.k → ∀ j k i fs gs, i ∈ˢ D.idx ψ ps d →
        D.HFits ψ ps (D.carrier ψ ps) i d j fs → D.HFits ψ ps (D.carrier ψ ps) i d k gs →
        j = k ∧ fs = gs) ∧
      GenCallCrest G.C D.k D ψ (fun front => front.take D.nP) calls pre) :
    (mutualRecursorFamily m D recorded ψ types ℓ calls).Split := by
  let G := mutualRecursorFamily m D recorded ψ types ℓ calls
  intro c hc xs x fit
  let pre := xs.take G.rP
  obtain ⟨params,indices,major,motive,minor,license,crest⟩ := row c hc xs x fit
  have live : G.C.Live pre c := ⟨trivial,params⟩
  refine ⟨GenFam.good_of ?_ (mutualCallLanding m D recorded ψ types ℓ calls pre crest)
    ?_ ?_ (mutualClassInd m D recorded ψ types ℓ calls pre crest),live,indices,major⟩
  · intro d hd hl is hi a ha
    rw [← TgtCls.former_eq G.ok hd hl hi] at ha
    exact motive d hd is hi a ha
  · intro d hd j _ i fs hi hf hs len ih
    have atIndex := TgtCls.idx_of_mem_Is hi
    have value := (m.lfp_ok D recorded).1.ctor d (G.ok.lt_N hd) j ψ (pre.take D.nP) fs i params atIndex hf
    have branch := minor d hd j i fs atIndex hf hs len ih
    change appList (pre.getD (mutualMinorOffset D d+j) empty) (fs ++ hs) ∈ˢ
      appList (pre.getD (D.nP+d) empty)
        (projList (D.nIdx d) i ++ [appList (m.M (D.ctorName d j) (D.lps.map ψ)) (pre.take D.nP ++ fs)]) at branch
    rw [value] at branch
    exact branch
  · intro wide d hd prop i hi j fs k gs hfs hgs
    exact license wide prop d hd j k i fs gs (TgtCls.idx_of_mem_Is hi) hfs hgs

end VLean.TermAdmission
