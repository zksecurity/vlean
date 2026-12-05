import Proof.Families.DirectCompute
import Proof.Families.DirectBounds
import Proof.Families.DirectShapeProof
import Proof.Families.DirectRecursiveRows
import Proof.Families.RecursorRecord

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem

theorem DirectRecursiveMember.typeReferences {roles ann Γ b m}
    (h : DirectRecursiveMember roles ann Γ b m)
    {K : Nat → Prop} (former : K m.former.index)
    (ctors : ∀ c ∈ m.ctors, Kept K c.type ∧ K c.index) :
    Kept K m.recursor.type := by
  obtain ⟨l,minors,flags,_,_,shape,numFlags,_,rows⟩ := h.shape
  rw [shape.typeShape]
  refine ⟨⟨former,trivial⟩,keptFold ?_ ⟨former,trivial,trivial⟩⟩
  intro t ht
  obtain ⟨j,atTy⟩ := List.getElem?_of_mem ht
  have valid : j < m.ctors.length := shape.minorCount ▸ (List.getElem?_eq_some_iff.mp atTy).1
  have inFlags : j < flags.length := by rwa [numFlags]
  let c := m.ctors[j]
  have cert := rows j c t flags[j] (List.getElem?_eq_getElem valid) atTy (List.getElem?_eq_getElem inFlags)
  obtain ⟨ty,entry⟩ := ctors c (List.getElem_mem valid)
  generalize flags[j] = bit at cert
  cases cert with
  | ordinary step =>
    obtain ⟨field,form,rfl,_⟩ := step.shape
    cases form with
    | nullary => exact ⟨trivial,entry⟩
    | field domain shifted _ eq _ _ _ _ _ sub =>
      rw [eq] at ty
      exact ⟨plainKept sub ty.1,trivial,entry,trivial⟩
  | recursive _ _ minor _ _ =>
    rw [minor]
    exact ⟨former,⟨trivial,trivial⟩,trivial,entry,trivial⟩

theorem DirectRecursiveMember.replayType {roles ann Γ b member} (h : DirectRecursiveMember roles ann Γ b member)
    (fixed : withColumns Γ b roles = Γ)
    {V : Type _} [ConLeche.SetTheory V] {n E F} (m : EnvModel V F)
    (ag : Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (preserve : ∀ k ci, E.find? k = some ci → F.find? k = some ci)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    (recVacant : F.find? (n.constant member.recursor.index) = none)
    (ctors : let G := withTypes Γ b roles (b.formers ++ b.constructors); Agreements G.1 G.2 n F) :
    let G := withTypes Γ b roles (b.formers ++ b.constructors)
    ∃ u, Core.Check G.1 G.2 member.recursor.type (.sort u) := by
  obtain ⟨_,_,_,_,_,shape,_⟩ := h.shape
  exact replayRecursorTyping h.single fixed m ag owners scope preserve ordinary recVacant ctors
    (fun {_} _ former types _ _ => h.typeReferences former types) shape.formed

private theorem varCallRefs (n : Names) (E : ConLeche.Env)
    (is : List Nat) (head : Expr) (refs : (term n id head).constsResolve E = true) :
    (term n id (apps head (is.map .bvar))).constsResolve E = true := by
  induction is generalizing head with
  | nil => exact refs
  | cons i is ih =>
    exact ih (.app head (.bvar i)) (Bool.and_eq_true_iff.mpr ⟨refs,rfl⟩)

theorem DirectRecursiveMember.ruleSyntax {roles ann Γ b m} (h : DirectRecursiveMember roles ann Γ b m)
    (n : Names) (E : ConLeche.Env) (refs : (m.recursor.translate n b.recFormals).type.constsResolve E = true)
    (recRef : (E.find? (n.constant m.recursor.index)).isSome = true)
    (j : Fin m.ctors.length) :
    let rl := blockRule b n m.ctors[j]
    rl.rhs.constsResolve E = true ∧ (rl.rhs.stripLams (b.recPrefix+rl.nfields)).isSome = true := by
  obtain ⟨l,minors,_,_,shape,_,_,certs⟩ := h.constructorAt j
  obtain ⟨minor,flag,atMinor,_,cert⟩ := certs
  let ns := declarationNames n b.recFormals
  have minorRefs : (term ns id minor).constsResolve E = true := by
    change (term ns id m.recursor.type).constsResolve E = true at refs
    rw [shape.typeShape] at refs
    exact foldedRefs ns E minors _ (Bool.and_eq_true_iff.mp refs).2 minor
      (List.mem_of_getElem? atMinor)
  have presize : b.recPrefix = m.ctors.length+1 := by
    simp [Block.recPrefix,h.single,h.noParams,Block.constructors,List.zipIdx,Nat.add_comm]
  change (term ns id m.ctors[j].rhs).constsResolve E = true ∧
    ((term ns id m.ctors[j].rhs).stripLams (b.recPrefix+m.ctors[j].numFields)).isSome = true
  rw [presize]
  cases cert with
  | ordinary step =>
    obtain ⟨field,form,eq,lams⟩ := step.shape
    refine ⟨LamPrefix.resolves lams ns E refs ?_,LamPrefix.spine lams ns ?_⟩
    · cases form with
      | nullary => rfl
      | field _ _ _ _ _ _ _ _ _ _ =>
        rw [eq] at minorRefs
        exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp minorRefs).1,rfl⟩
    · cases form with
      | nullary count _ => rw [count]; rfl
      | field _ _ count _ _ _ _ _ _ _ => rw [count]; rfl
  | recursive count raw minorShape lams equation =>
    refine ⟨LamPrefix.resolves lams ns E refs ?_,LamPrefix.spine lams ns ?_⟩
    · rw [minorShape] at minorRefs
      exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp minorRefs).1,
        Bool.and_eq_true_iff.mpr ⟨rfl,varCallRefs ns E _ _ recRef⟩⟩
    · rw [count]; rfl

private theorem constLevelBounds (c a n : Nat) :
    exprLpb (.const c (universes n a)) ≤ a+n := by
  have foldBound : ∀ us : List Level, (∀ u ∈ us, lpb u ≤ a+n) →
      us.foldr (fun u b => max (lpb u) b) 0 ≤ a+n := by
    intro us all
    induction us with
    | nil => exact Nat.zero_le _
    | cons u us ih => exact Nat.max_le.mpr ⟨all _ List.mem_cons_self,
      ih (fun v mem => all v (List.mem_cons_of_mem _ mem))⟩
  apply foldBound
  intro u mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  have ht := List.mem_range.mp hi
  change a+i+1 ≤ a+n
  omega

private theorem varCallBounds (head : Expr) (is : List Nat) (b d : Nat)
    (scope : head.fvb = 0) (loose : head.lbr ≤ d) (levels : exprLpb head ≤ b)
    (atIdx : ∀ i ∈ is, i < d) :
    (apps head (is.map .bvar)).fvb = 0 ∧ (apps head (is.map .bvar)).lbr ≤ d ∧
      exprLpb (apps head (is.map .bvar)) ≤ b := by
  induction is generalizing head with
  | nil => exact ⟨scope,loose,levels⟩
  | cons i is ih =>
    have lt := atIdx i List.mem_cons_self
    exact ih (.app head (.bvar i))
      (by simp [Expr.fvb,scope]) (Nat.max_le.mpr ⟨loose,lt⟩)
      (Nat.max_le.mpr ⟨levels,Nat.zero_le _⟩) (fun j mem => atIdx j (List.mem_cons_of_mem _ mem))

theorem DirectRecursiveMember.closedRules {roles ann Γ b m} (h : DirectRecursiveMember roles ann Γ b m)
    (closed : Closed (b.numUniverses+b.large.toNat) m.recursor.type) :
    ∀ c ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs := by
  intro c mem
  obtain ⟨j,hit⟩ := List.getElem?_of_mem mem
  have jc := (List.getElem?_eq_some_iff.mp hit).1
  have hc : m.ctors[j] = c := Option.some.inj ((List.getElem?_eq_getElem jc).symm.trans hit)
  subst c
  obtain ⟨l,minors,flags,_,shape,_,_,minor,flag,atMinor,atFlag,cert⟩ := h.constructorAt ⟨j,jc⟩
  let arity := b.numUniverses+b.large.toNat
  have levelR : exprLpb (minors.foldr Expr.pi (directResult b m)) ≤ arity := by
    have := closed.2.2
    rw [shape.typeShape] at this
    exact (Nat.max_le.mp this).2
  have levelMinor : exprLpb minor ≤ arity := minorLevelBound (List.mem_of_getElem? atMinor) levelR
  have finish {body : Expr} (lams : LamPrefix m.recursor.type m.ctors[j].rhs (m.ctors.length+1) body)
      (fv : body.fvb = 0) (lv : exprLpb body ≤ arity) (bv : body.lbr ≤ m.ctors.length+1) :
      Closed arity m.ctors[j].rhs := by
    have out := LamPrefix.expressionBounds lams closed.1 closed.2.2 (Nat.le_of_eq closed.2.1)
      fv lv (by simpa using bv)
    exact ⟨out.1,Nat.eq_zero_of_le_zero out.2.2,out.2.1⟩
  cases cert with
  | ordinary step =>
    obtain ⟨field,form,eq,read⟩ := step.shape
    apply finish read
    all_goals
      cases form with
      | nullary count raw => simp [directMinorBody,Expr.fvb,Expr.lbr,exprLpb] <;> omega
      | field domain shifted _ _ domainClosed _ _ _ _ shift =>
        have scope := Core.Recursive.plainScope shift
        have loose := (shiftLooseBound shift).trans domainClosed.2.1
        have lv : exprLpb shifted ≤ arity := by
          rw [eq] at levelMinor
          exact (Nat.max_le.mp levelMinor).1
        simp [directMinorBody,Expr.fvb,Expr.lbr,exprLpb,scope,loose,lv] <;> omega
  | recursive count raw eq lams equation =>
    apply finish lams
    all_goals
      let head := Expr.const m.recursor.index (universes arity 0)
      let is := (List.range (m.ctors.length+2)).reverse
      have call := varCallBounds head is arity (m.ctors.length+2) rfl (by simp [head,Expr.lbr])
        (by simpa only [Nat.zero_add] using constLevelBounds m.recursor.index 0 arity)
        (fun i hi => List.mem_range.mp (List.mem_reverse.mp hi))
      have majorLv : exprLpb (directMajor b m) ≤ arity := by
        simpa only [directMajor,Nat.add_comm] using constLevelBounds m.former.index b.large.toNat b.numUniverses
      simp only [directRecursiveBody,Expr.fvb,Expr.lbr,exprLpb]
      first
      | exact call.1
      | exact Nat.max_le.mpr ⟨majorLv,Nat.max_le.mpr ⟨Nat.zero_le _,call.2.2⟩⟩
      | have hl := call.2.1
        change (apps head (is.map .bvar)).lbr ≤ m.ctors.length+2 at hl
        change max 0 (max (max (m.ctors.length-j+1) 1) (apps head (is.map .bvar)).lbr - 1) ≤ _
        omega

end VLean.Core.Families
