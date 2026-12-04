import Proof.AdmissionSoundness.LocalLayout
import ConLeche.Semantics.EvalGen
import ConLeche.Model.Inductives.GenRuleSyn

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
  domainBounds : ∀ a ∈ domains, a.looseBVarsBounded 0 = true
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
  refine ⟨index,inj,⟨⟨ds,term names index a,fs.map (term names index),?_,?_,bound,?_,?_⟩⟩⟩
  · simpa [fs,pre] using len.symm
  · intro d hd
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hd
    have inRange : i < (pre ++ fs).length := lt_of_lt_of_eq hi len.symm
    have atBinder := List.getElem?_eq_getElem inRange
    obtain ⟨depth,a,eq,_,atD⟩ := layout _ _ atBinder
    rw [List.getElem?_eq_getElem hi] at atD
    rw [Option.some.inj atD]
    apply ConLeche.Expr.looseBVarsBounded_iff.mpr
    rw [boundedTerm, c.binderBounds depth a (eq ▸ List.getElem_mem inRange)]
    exact Nat.le_refl _
  · intro i x hx
    rw [List.getElem?_map,Option.map_eq_some_iff] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    have atField : (pre ++ fs)[pre.length+i]? = some y := by
      rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    obtain ⟨k,b,rfl,hk,_⟩ := layout _ _ atField
    exact ⟨_,congrArg (fun z => ConLeche.Expr.fvar z (term names index b)) hk⟩
  · rw [vm] at eq
    simpa [term,depth,fs] using eq

private theorem MemberOrder.position {s : Store} {j : Inputs s} {g : FamilyGroupContext}
    {fs : List FamilyContext} {count : Nat} (order : MemberOrder s j g fs count) :
    ∀ f ∈ fs, ∃ i o, MemberPosition s j g i o f := by
  induction order with
  | nil => simp
  | snoc _ pos ih =>
    intro f hf
    rcases List.mem_append.mp hf with prev | last
    · exact ih f prev
    · exact List.mem_singleton.mp last ▸ ⟨_,_,pos⟩

-- A constructor's minor ordinal in the entire recursor prefix follows from
-- the group's parameter and motive lengths and its running constructor offset.
theorem sealedMinorEquations {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j) (hyps : PlainHypsRows s j)
    (decode : ∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b)
    {g : FamilyGroupContext} {pubs : List Publication} (sealRow : Admission s j pubs)
    (out : (⟨1,.free,.familyGroup g 0⟩ : Publication) ∈ pubs) (names : Names) :
    ∃ fs, fs.length = (s.terms g.block).length ∧ MemberOrder s j g fs (s.terms g.minors).length ∧
      ∀ f ∈ fs, ∀ i < (s.terms f.ctors).length, ∃ c : CtorPosition s j f i, ∃ index : Nat → Nat,
        Nonempty (MinorEquation (term names index (s.term c.rhs)) (s.terms g.pre).length
          ((s.terms g.params).length + (s.terms g.motives).length + (f.offset.val + i))) := by
  obtain ⟨fs,count,order,flags⟩ := sealedPlainPositions v groups ctors sealRow out
  obtain ⟨_,_,_,prefixEq,_,_⟩ := sealedPositions v groups ctors sealRow out
  refine ⟨fs,count,order,?_⟩
  intro f hf i hi
  obtain ⟨_,_,pos⟩ := order.position f hf
  obtain ⟨c,ordinary⟩ := flags f hf i hi
  obtain ⟨_,_,_,_,pre,_,minors⟩ := pos.groupArrays
  have ordinal := c.atMinor
  rw [minors] at ordinal
  have selected : (s.terms f.pre)[(s.terms g.params).length + (s.terms g.motives).length +
      (f.offset.val + i)]? = some (s.term c.minor) := by
    rw [pre,prefixEq,List.getElem?_append_right (by simp)]
    simpa using ordinal
  have sorted := orderedPrefix v groups ctors sealRow out pos
  obtain ⟨index,_,eq⟩ := positionEquation hyps decode c ordinary.1 (pre ▸ sorted) _ selected names
  exact ⟨c,index,pre ▸ eq⟩

-- Setting a single variable leaves every other index unchanged. In a
-- renumbered trace there can be gaps, so only bound-variable closure
-- is needed for this evaluation identity.
private theorem evalAbstract {V : Type _} [ConLeche.SetTheory V]
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} {d : Nat} (x : V)
    (e : ConLeche.Expr) (k : Nat) (σ ρ : Nat → V) (hb : e.looseBVarsBounded k = true) :
    eval M φ σ (instE k x ρ) (e.abstract1 d k) = eval M φ (setF σ d x) ρ e := by
  induction e generalizing k ρ with
  | bvar i =>
    have lt : i < k := of_decide_eq_true hb
    simp [ConLeche.Expr.abstract1,instE,lt]
  | fvar i a =>
    by_cases h : i = d <;> simp [ConLeche.Expr.abstract1,instE,setF,h]
  | sort | const => rfl
  | lit l => cases l <;> rfl
  | app f a ihf iha =>
    simp only [ConLeche.Expr.looseBVarsBounded,Bool.and_eq_true] at hb
    simp only [ConLeche.Expr.abstract1,eval_app,ihf _ _ hb.1,iha _ _ hb.2]
  | lam a b ia ib | forallE a b ia ib =>
    simp only [ConLeche.Expr.looseBVarsBounded,Bool.and_eq_true] at hb
    simp only [ConLeche.Expr.abstract1,eval_lam,eval_forallE,ia _ _ hb.1]
    congr 1; funext y
    rw [push_instE]; exact ib _ _ hb.2
  | letE t v b _ iv ib =>
    simp only [ConLeche.Expr.looseBVarsBounded,Bool.and_eq_true] at hb
    simp only [ConLeche.Expr.abstract1,eval_letE,iv _ _ hb.1.2]
    rw [push_instE]; exact ib _ _ hb.2
  | proj n i e ih => simp only [ConLeche.Expr.abstract1,eval_proj,ih _ _ hb]

private theorem evalBoundedLams {V : Type _} [ConLeche.SetTheory V]
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    (ρ : Nat → V) (ds : List ConLeche.Expr) (σ : Nat → V) (start : Nat) (b : ConLeche.Expr)
    (hd : ∀ a ∈ ds, a.looseBVarsBounded 0 = true) (hb : b.looseBVarsBounded 0 = true) :
    eval M φ σ ρ (ConLeche.closeLams ds start b) =
      lamTele (openTele M φ ρ σ start ds) (fun xs => eval M φ (setFs σ start xs) ρ b) := by
  induction ds generalizing start σ with
  | nil => rfl
  | cons a xs ih =>
    have tail := fun x hx => hd x (List.mem_cons_of_mem _ hx)
    simp only [ConLeche.closeLams,eval_lam,openTele,lamTele_cons]
    congr 1; funext x
    rw [← instE_zero,evalAbstract _ _ _ _ _ (ConLeche.Model.closeLams_bounded _ _ _ tail hb),
      ih _ _ tail]
    rfl

-- The value equation required by the ordinary-minor arm of GenRuleRows.
-- The frame supplies a fitting spine, also when the motive lies in Prop. Evaluation reads the stored RHS at the actual minor slot.
theorem MinorEquation.applyMinor {V : Type _} [ConLeche.SetTheory V]
    {rhs : ConLeche.Expr} {npre minor : Nat} (q : MinorEquation rhs npre minor)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (σ ρ : Nat → V)
    (xs fs : List V) (pre : xs.length = npre) (nf : fs.length = q.fields.length)
    (fit : FitsS (openTele M φ ρ σ 0 q.domains) (xs ++ fs)) :
    appList (eval M φ σ ρ rhs) (xs ++ fs) = appList (xs.getD minor empty) fs := by
  have body : (ConLeche.Expr.mkAppN (.fvar minor q.annotation) q.fields).looseBVarsBounded 0 = true := by
    apply ConLeche.looseBVarsBounded_mkAppN rfl
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
    obtain ⟨a,atX⟩ := q.fieldAt _ _ (List.getElem?_eq_getElem hi)
    rw [atX]; rfl
  rw [q.body,evalBoundedLams ρ _ _ _ _ q.domainBounds body,appList_lamTele _ fit,eval_mkAppN_appList,eval_fvar]
  have atMinor := setFs_at (xs ++ fs) (σ := σ) (i := 0) (k := minor) (by simp; have := q.minorBound; omega)
  rw [Nat.zero_add] at atMinor
  rw [atMinor,eval_fvars_setFs (M := M) (φ := φ) σ ρ q.fieldAt (by simp [pre,nf])]
  have drop : (xs ++ fs).drop npre = fs := by rw [← pre,List.drop_left]
  rw [drop,← nf,List.take_length]
  congr 1
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left (pre ▸ q.minorBound)]

end VLean.AdmissionSoundness
