import Proof.AdmissionSoundness.LocalLayout
import ConLeche.Semantics.EvalGen

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

-- The published right-hand side of a constructor without recursive fields:
-- its minor is at the indicated prefix position and its arguments name
-- exactly the consecutive field positions following the prefix.
structure MinorEquation (rhs : ConLeche.Expr) (npre minor : Nat) where
  domains : List ConLeche.Expr
  annotation : ConLeche.Expr
  fields : List ConLeche.Expr
  layout : domains.length = npre + fields.length
  minorBound : minor < npre
  fieldAt : ∀ (i : Nat) (x : ConLeche.Expr), fields[i]? = some x → ∃ a, x = .fvar (npre+i) a
  body : rhs = ConLeche.closeLams domains 0 (ConLeche.Expr.mkAppN (.fvar minor annotation) fields)

theorem positionEquation {s : Store} {j : Inputs s} (providers : PlainHypsRows s j)
    (decode : ∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b)
    {f : FamilyContext} {ord : Nat} (c : CtorPosition s j f ord) (ordinary : c.recursive = 0)
    (ordered : OrderedBinders (s.terms f.pre)) (minor : Nat)
    (atMinor : (s.terms f.pre)[minor]? = some (s.term c.minor)) (names : Names) :
    ∃ index : Nat → Nat, Function.Injective index ∧
      Nonempty (MinorEquation (term names index (s.term c.rhs)) (s.terms f.pre).length minor) := by
  let pre := s.terms f.pre
  let fs := s.terms c.fields
  obtain ⟨index,ds,inj,len,layout⟩ := consecutiveBinders names (ordered.join c.fieldsAfter)
  have bound := (List.getElem?_eq_some_iff.mp atMinor).1
  have pm : (pre ++ fs)[minor]? = some (s.term c.minor) := by
    rwa [List.getElem?_append_left bound]
  obtain ⟨d,a,vm,depth,_⟩ := layout minor _ pm
  have eq := c.equation decode names index inj
  rw [c.noCalls providers ordinary,List.append_nil,
    closeAt_generated names index _ ds 0 _ len (by simpa using layout)] at eq
  refine ⟨index,inj,⟨⟨ds,term names index a,fs.map (term names index),?_,bound,?_,?_⟩⟩⟩
  · simpa [fs,pre] using len.symm
  · intro i x hx
    rw [List.getElem?_map,Option.map_eq_some_iff] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    have atField : (pre ++ fs)[pre.length+i]? = some y := by
      rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    obtain ⟨k,b,rfl,hk,_⟩ := layout _ _ atField
    exact ⟨_,congrArg (fun z => ConLeche.Expr.fvar z (term names index b)) hk⟩
  · rw [vm] at eq
    simpa [term,depth,fs] using eq

-- The value equation required by the ordinary-minor arm of GenRuleRows.
-- The frame supplies domain scope and a fitting spine, also when the motive
-- lies in Prop. Evaluation reads the stored RHS at the actual minor slot.
theorem MinorEquation.applyMinor {V : Type _} [ConLeche.SetTheory V]
    {rhs : ConLeche.Expr} {npre minor : Nat} (q : MinorEquation rhs npre minor)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (σ ρ : Nat → V)
    (domains : ∀ i a, q.domains[i]? = some a → ConLeche.ScB i a)
    (body : ConLeche.ScB q.domains.length (ConLeche.Expr.mkAppN (.fvar minor q.annotation) q.fields))
    (xs fs : List V) (pre : xs.length = npre) (nf : fs.length = q.fields.length)
    (fit : FitsS (openTele M φ ρ σ 0 q.domains) (xs ++ fs)) :
    appList (eval M φ σ ρ rhs) (xs ++ fs) = appList (xs.getD minor empty) fs := by
  have ok := closeOk_closeLams_of_scoped (i := 0) (by simpa using domains) (by simpa using body)
  rw [q.body,appList_closeLams ρ ok fit,eval_mkAppN_appList,eval_fvar]
  have atMinor := setFs_at (xs ++ fs) (σ := σ) (i := 0) (k := minor) (by simp; have := q.minorBound; omega)
  rw [Nat.zero_add] at atMinor
  rw [atMinor,eval_fvars_setFs (M := M) (φ := φ) σ ρ q.fieldAt (by simp [pre,nf])]
  have drop : (xs ++ fs).drop npre = fs := by rw [← pre,List.drop_left]
  rw [drop,← nf,List.take_length]
  congr 1
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left (pre ▸ q.minorBound)]

end VLean.AdmissionSoundness
