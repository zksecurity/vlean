import Proof.Families.DirectRows
import Proof.Families.DirectRecursiveCrest
import Proof.Families.InstallConstructors

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- Constructor readout for a direct recursive block. Plain rows keep
their one-domain closure proof. A recursive row reads the carrier's
one unindexed fibre instead, at every candidate tuple. -/
structure DirectRecursiveRow (p : ConLeche.BlockShape) (j : Nat) (EF : ConLeche.Env)
    (M₀ MF : ConLeche.Name → List Nat → V) (isRecursive : Bool) where
  view : (ConLeche.Name → Nat) → DirectFitView V
  viewTag : ∀ φ, view φ = .recursive ↔ isRecursive = true
  nf : (blkCtor p 0 j).2 ≤ 1
  noVar : (blkCtor p 0 j).1.type.hasFvar = false
  levels : (blkCtor p 0 j).1.type.allLevelParamsDefined p.lps = true
  lbr : (blkCtor p 0 j).1.type.looseBVarsBounded 0 = true
  refs : (blkCtor p 0 j).1.type.constsResolve EF = true
  typed : ∀ φ, WellDenotedTy MF φ ConLeche.σ₀ ConLeche.ρ₀ (blkCtor p 0 j).1.type
  stored : ∃ bs, (blkCtor p 0 j).1.type.stripPis (p.nP + (blkCtor p 0 j).2) =
    some (bs,.const (p.memberNames.getD 0 .anonymous) (p.lps.map .param))
  crest : ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP (blkCtor p 0 j).1.type =
    some (blkCrest p 0 j)
  clear : (blkCrest p 0 j).nestOcc p.memberNames 0 0 = false
  res : blkIdxArgs p 0 j = []
  shape : ∃ domains, (blkCrest p 0 j).stripPis (blkCtor p 0 j).2 = some (domains,.fvar 0 (.sort .zero))
  fit : let D := (BlockData.ofRun M₀ p [[]]).toLfp
    ∀ φ X fs, FitsS (D.fields φ 0 j [] (D.holes φ [] X)) fs ↔
      (view φ).fits (app (X 0) (unitAt (D.u 0 φ))) fs
  rawFit : ∀ φ fs, FitsS (teleS MF φ (blkCtor p 0 j).2 (blkCtor p 0 j).1.type) fs ↔
    (view φ).fits (MF (p.memberNames.getD 0 .anonymous) (p.lps.map φ)) fs
  small : let D := (BlockData.ofRun M₀ p [[]]).toLfp
    ∀ φ, D.w φ ≠ 0 → ∀ X, InTupleSpace (D.w φ) D.N (D.idx φ []) X →
      TeleIn (D.w φ) (D.fields φ 0 j [] (D.holes φ [] X))

/-- The selected direct constructor reads its own minor and equation, in
the order of the declaration. -/
theorem DirectRecursiveMember.constructorAt {roles ann Γ b m}
    (h : DirectRecursiveMember roles ann Γ b m) (j : Fin m.ctors.length) :
    ∃ (l : Level) (minors : List Expr) (flags : List Bool), m.former.type = .sort l ∧
      DirectRecursorShape (withTypes Γ b roles b.entries) b m minors ∧
      flags.length = m.ctors.length ∧ flags.any id = true ∧
      ∃ minor flag, minors[j.val]? = some minor ∧ flags[j.val]? = some flag ∧
        DirectRecursiveConstructor ann Γ (withTypes Γ b roles b.entries) b m l j m.ctors[j] minor flag := by
  obtain ⟨l,minors,flags,sort,_,shape,flagCount,any,rows⟩ := h.shape
  have hm : j.val < minors.length := by rw [shape.minorCount]; exact j.isLt
  have hf : j.val < flags.length := by rw [flagCount]; exact j.isLt
  exact ⟨l,minors,flags,sort,shape,flagCount,any,minors[j.val],flags[j.val],
    List.getElem?_eq_getElem hm,List.getElem?_eq_getElem hf,
    rows j m.ctors[j] _ _ (List.getElem?_eq_getElem j.isLt) (List.getElem?_eq_getElem hm) (List.getElem?_eq_getElem hf)⟩

theorem DirectField.ordinaryRow {ann Γ b member l j field}
    (hj : j < member.ctors.length) (h : DirectField ann Γ b member member.ctors[j] l field)
    (np : b.numParams = 0) (n : Names) (inj : Function.Injective n.constant)
    (closed : Closed b.numUniverses member.ctors[j].type) (formerSort : member.former.type = .sort l)
    {E : ConLeche.Env} (m : EnvModel V E)
    {ci : ConLeche.ConstantInfo}
    (former : ci.toConstantVal = member.former.translate n (familyFormals b.numUniverses))
    (mF : EnvModel V (E.consC ci))
    (hit : (E.consC ci).find? (n.constant member.former.index) = some ci)
    (ag : Agreements Γ.1 Γ.2 n E) (agree : AgreeOn E m.M mF.M)
    (off : AgreeOff (E.consC ci) (directBlock b member n l).memberNames m.M mF.M) :
    Nonempty (DirectRecursiveRow (directBlock b member n l) j (E.consC ci) m.M mF.M false) := by
  obtain ⟨row⟩ := h.constructorAt hj np n inj closed formerSort m former mF hit ag agree off
  let p := directBlock b member n l
  let D := (BlockData.ofRun m.M p [[]]).toLfp
  let c := member.ctors[j]
  let T := (blkCtor p 0 j).1.type
  have nP : p.nP = 0 := np
  have ct := directBlock.ctorAt (b := b) n l j hj
  change blkCtor p 0 j = _ at ct
  have nf : (blkCtor p 0 j).2 = c.numFields := congrArg Prod.snd ct
  obtain ⟨bs,stored⟩ := row.storedResult
  have result : ConLeche.Expr.mkAppN (.const (p.memberNames.getD 0 .anonymous) (p.lps.map .param))
      (ConLeche.structPsAt (blkCtor p 0 j).2 p.nP) =
      .const (p.memberNames.getD 0 .anonymous) (p.lps.map .param) := by
    simp [nP,ConLeche.structPsAt,ConLeche.Expr.mkAppN]
  rw [result] at stored
  have shape : (blkCrest p 0 j).stripPis (blkCtor p 0 j).2 = some (row.ds,.fvar 0 (.sort .zero)) := by
    have readout := row.crest
    change (blkCrest p 0 j).stripPis (blkCtor p 0 j).2 =
      some (row.ds,.fvar (p.nP+0) (.sort .zero)) at readout
    rwa [nP,Nat.add_zero] at readout
  have fieldRead (φ) (X) :
      D.fields φ 0 j [] (D.holes φ [] X) = teleS mF.M φ (blkCtor p 0 j).2 T := by
    have readout := row.fieldValues off [[]] φ [] (D.holes φ [] X) nP.symm row.noVar row.refs
    change D.fields φ 0 j [] (D.holes φ [] X) =
      evalTele mF.M φ ConLeche.σ₀ (blkCtor p 0 j).2 (pushList [] ConLeche.ρ₀) (piBody p.nP T) at readout
    simpa only [nP,piBody,pushList] using readout
  have small (φ) (nz : D.w φ ≠ 0) (X) :
      TeleIn (D.w φ) (D.fields φ 0 j [] (D.holes φ [] X)) :=
    row.small φ [] (FitsS_nil_of_len_zero _ nP) ⟨φ,nz⟩ _
  have smallCount : (blkCtor p 0 j).2 ≤ 1 := by
    rw [nf]
    cases h with
    | nullary count _ => rw [count]; decide
    | field _ _ count _ _ _ _ _ _ _ => rw [count]; exact Nat.le_refl _
  have sub (view : (ConLeche.Name → Nat) → DirectFitView V)
      (never : ∀ φ, view φ ≠ .recursive)
      (raw : ∀ φ fs k, FitsS (teleS mF.M φ (blkCtor p 0 j).2 T) fs ↔ (view φ).fits k fs) :
      Nonempty (DirectRecursiveRow p j (E.consC ci) m.M mF.M false) := by
    refine ⟨⟨view,fun φ => ⟨fun h => False.elim (never φ h),fun h => nomatch h⟩,smallCount,
      row.noVar,row.levels,row.lbr,row.refs,row.wellTyped,⟨bs,stored⟩,row.canonical,row.clear,row.indexFree,
      ⟨row.ds,shape⟩,?_,fun φ fs => raw φ fs _,fun φ nz X _ => small φ nz X⟩⟩
    intro d φ X fs
    change FitsS (D.fields φ 0 j [] (D.holes φ [] X)) fs ↔ _
    rw [fieldRead]
    exact raw φ fs _
  cases h with
  | nullary count eq =>
    apply sub (fun _ => .nullary) (fun _ h => nomatch h)
    intro φ fs k
    rw [nf,count]
    change FitsS (.nil : TeleS V 0) fs ↔ fs = []
    exact ⟨fun h => List.length_eq_zero_iff.mp h.length_eq,fun h => h.symm ▸ trivial⟩
  | field domain shifted count shape cd independent sort bare pos shift =>
    let A := term (declarationNames n (familyFormals b.numUniverses)) id domain
    apply sub (fun φ => .field (evalS mF.M φ A)) (fun _ h => nomatch h)
    intro φ fs k
    have ty : T = .forallE A (term (declarationNames n (familyFormals b.numUniverses)) id
        (.const member.former.index (universes b.numUniverses 0))) := by
      change (blkCtor p 0 j).1.type = _
      rw [ct]
      change term _ id c.type = _
      rw [shape]; rfl
    rw [ty,nf,count]
    change FitsS (.cons (evalS mF.M φ A) (fun _ => .nil)) fs ↔ _
    exact ⟨fun fit => by
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp fit.length_eq
      exact ⟨x,rfl,(FitsS_cons.mp fit).1⟩,
      by rintro ⟨x,rfl,mem⟩; exact FitsS_cons.mpr ⟨mem,trivial⟩⟩

theorem directSelfRow {b : Block} {member : Member} {l : Level} {j : Nat}
    (hj : j < member.ctors.length) (np : b.numParams = 0) (ni : member.numIndices = 0)
    (n : Names) (closed : Closed b.numUniverses member.ctors[j].type)
    (formerSort : member.former.type = .sort l)
    (nf : member.ctors[j].numFields = 1)
    (rawType : let head := Expr.const member.former.index (universes b.numUniverses 0)
      member.ctors[j].type = .pi head head)
    (M₀ : ConLeche.Name → List Nat → V) {EF : ConLeche.Env} (mF : EnvModel V EF)
    {ci : ConLeche.ConstantInfo}
    (former : ci.toConstantVal = member.former.translate n (familyFormals b.numUniverses))
    (hit : EF.find? (n.constant member.former.index) = some ci) :
    Nonempty (DirectRecursiveRow (directBlock b member n l) j EF M₀ mF.M true) := by
  let p := directBlock b member n l
  let c := member.ctors[j]
  let ns := declarationNames n p.lps
  let head := ConLeche.Expr.const (n.constant member.former.index) (p.lps.map .param)
  let T := (blkCtor p 0 j).1.type
  obtain ⟨count,ty,canonical,crest,idx⟩ := directSelfCrest n l j hj np nf rawType
  change (blkCtor p 0 j).1.type = .forallE head head at ty
  have refs : head.constsResolve EF = true := by
    change (EF.find? (n.constant member.former.index)).isSome = true
    rw [hit]; rfl
  have headTy (φ : ConLeche.Name → Nat) (ρ : Nat → V) :
      WellDenotedTy mF.M φ ConLeche.σ₀ ρ head := by
    have length : (p.lps.map ConLeche.Level.param).length = ci.toConstantVal.levelParams.length := by
      rw [former,List.length_map]; rfl
    have mem := (mF.const_at hit length φ ConLeche.σ₀ ρ).2
    have atType := congrArg ConLeche.ConstantVal.type former
    change ci.toConstantVal.type = term ns id member.former.type at atType
    rw [formerSort] at atType
    rw [atType] at mem
    change eval mF.M φ ConLeche.σ₀ ρ head ∈ˢ (univ _ : V) at mem
    exact ⟨by simp [head],IsTy_of_mem_univ mem⟩
  have row := directSelfFieldRead n l j hj np ni nf rawType M₀
  change Nonempty (DirectRecursiveRow p j EF M₀ mF.M true)
  have canonical' : ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP (blkCtor p 0 j).1.type =
      some (blkCrest p 0 j) := by
    change blkCrest p 0 j = _ at crest
    exact canonical.trans (congrArg some crest).symm
  refine ⟨⟨fun _ => .recursive,by simp,Nat.le_of_eq count,?_,?_,?_,?_,?_,?_,canonical',?_,idx,
    ?_,?_,?_,?_⟩⟩
  · rw [ty]; rfl
  · have eq := congrArg (fun pr => pr.1.type) (directBlock.ctorAt (b := b) n l j hj)
    change (blkCtor p 0 j).1.type = term ns id c.type at eq
    rw [eq]
    apply templateLevels
    change exprLpb c.type ≤ (familyFormals b.numUniverses).length
    simpa [familyFormals] using closed.2.2
  · rw [ty]; rfl
  · rw [ty]
    exact Bool.and_eq_true_iff.mpr ⟨refs,refs⟩
  · intro φ
    rw [ty]
    exact ⟨(WD_forallE _ _ _ _ _ _).mpr ⟨(headTy φ _).1,(headTy φ _).2,
      fun x _ => (headTy φ (ConLeche.push x ConLeche.ρ₀)).1,fun x _ => (headTy φ (ConLeche.push x ConLeche.ρ₀)).2⟩,
      IsTy_piV⟩
  · refine ⟨[head],?_⟩
    change (blkCtor p 0 j).1.type.stripPis (p.nP + (blkCtor p 0 j).2) = _
    rw [ty,show p.nP = 0 from np,count]
    rfl
  · change (blkCrest p 0 j).nestOcc p.memberNames 0 0 = false
    rw [crest]; rfl
  · change ∃ domains, (blkCrest p 0 j).stripPis (blkCtor p 0 j).2 =
      some (domains,.fvar 0 (.sort .zero))
    rw [crest,count]
    exact ⟨_,rfl⟩
  · exact fun φ X => (row φ X).1
  · intro φ fs
    change FitsS (teleS mF.M φ (blkCtor p 0 j).2 (blkCtor p 0 j).1.type) fs ↔ _
    rw [count,ty]
    have eq : evalS mF.M φ head = mF.M (p.memberNames.getD 0 .anonymous) (p.lps.map φ) := by
      change mF.M (n.constant member.former.index) ((p.lps.map .param).map (ConLeche.Level.eval φ)) =
        mF.M (n.constant member.former.index) (p.lps.map φ)
      simp [List.map_map,Function.comp_def,ConLeche.Level.eval]
    change FitsS (.cons (evalS mF.M φ head) (fun _ => .nil)) fs ↔ _
    rw [eq]
    exact ⟨fun fit => by
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp fit.length_eq
      exact ⟨x,rfl,(FitsS_cons.mp fit).1⟩,
      by rintro ⟨x,rfl,mem⟩; exact FitsS_cons.mpr ⟨mem,trivial⟩⟩
  · exact fun φ _ X => (row φ X).2

end VLean.Core.Families
