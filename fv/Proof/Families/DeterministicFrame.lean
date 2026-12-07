import Proof.Families.IndexedSyntax
import Proof.Families.IndexedRecursorShape
import Proof.Families.DeterministicClosing

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

private theorem openedTerminal {ann Γ r p e xs ds z k u}
    (o : Opens ann Γ r p e xs ds z) (shape : PiTail e k (.sort u))
    (count : k = xs.length) : z = .sort u := by
  induction o generalizing k with
  | nil =>
    cases k <;> try contradiction
    cases shape; rfl
  | @pi e A X B body z d p xs ds head _ _ _ _ _ _ inst tail ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      have eq : e = .pi A B := by
        rcases head with h | ⟨_,red⟩
        · exact h
        · cases shape; exact (noPiRed red).elim
      subst e
      cases shape with
      | pi_tail_step _ _ _ _ rest =>
        exact ih (piTailSubst rest inst) (Nat.succ.inj count)

/-- Syntactic former telescopes have the same nominal opening, even when
their original constant indices and binder depths differ. -/
theorem IndexedFrame.alignFormer {roles ann Γ b m roles' ann' Γ' b' m'}
    (a : IndexedFrame roles ann Γ b m) (b₁ : IndexedFrame roles' ann' Γ' b' m')
    (n n' : Names) (r r' : Nat → Nat)
    (wrappers : ∀ i j, n.constant i = n'.constant j → ann i = ann' j)
    (paramsEq : b.numParams = b'.numParams)
    (spine : ∃ k u, PiTail m.former.type k (.sort u))
    (spine' : ∃ k u, PiTail m'.former.type k (.sort u))
    (identity : term (declarationNames n (familyFormals b.numUniverses)) id m.former.type =
      term (declarationNames n' (familyFormals b'.numUniverses)) id m'.former.type)
    (positions : (a.params ++ a.indices).map (r ∘ localDepth) =
      (b₁.params ++ b₁.indices).map (r' ∘ localDepth)) :
    let ns := declarationNames n b.recFormals
    let ns' := declarationNames n' b'.recFormals
    a.params.map (term ns r) = b₁.params.map (term ns' r') ∧
    a.indices.map (term ns r) = b₁.indices.map (term ns' r') ∧ level ns a.result = level ns' b₁.result := by
  intro ns ns'
  obtain ⟨k,u,raw⟩ := spine
  obtain ⟨k',u',raw'⟩ := spine'
  obtain ⟨v,head⟩ := shiftedFormer raw a.former.shift
  obtain ⟨v',head'⟩ := shiftedFormer raw' b₁.former.shift
  have oa := syntacticOpening ⟨_,_,head⟩ a.former.telescope
  have ob := syntacticOpening ⟨_,_,head'⟩ b₁.former.telescope
  have tyA := translatedShift b n r a.former.shift
  have tyB := translatedShift b' n' r' b₁.former.shift
  have same : term ns r a.shifted = term ns' r' b₁.shifted := tyA.trans (identity.trans tyB.symm)
  obtain ⟨vars,_,terminals⟩ := OpensWith.translateUnique (n := ns) (n' := ns') wrappers oa ob same positions rfl
  rw [List.map_append,List.map_append] at vars
  have firstLen : (a.params.map (term ns r)).length = (b₁.params.map (term ns' r')).length := by
    simp [a.former.paramCount,b₁.former.paramCount,paramsEq]
  have first : a.params.map (term ns r) = b₁.params.map (term ns' r') := by
    have read := congrArg (List.take (a.params.map (term ns r)).length) vars
    rwa [List.take_append_length,List.take_left' firstLen.symm] at read
  have last : a.indices.map (term ns r) = b₁.indices.map (term ns' r') := by
    rw [first] at vars
    exact List.append_cancel_left vars
  have eqA := oa.sortSpine head a.former.resultSort
  have eqB := ob.sortSpine head' b₁.former.resultSort
  rw [openedTerminal oa head eqA.1,openedTerminal ob head' eqB.1,eqA.2,eqB.2] at terminals
  exact ⟨first,last,ConLeche.Expr.sort.inj terminals⟩

theorem IndexedFrame.alignMajor {roles ann Γ b m roles' ann' Γ' b' m'}
    (a : IndexedFrame roles ann Γ b m) (b₁ : IndexedFrame roles' ann' Γ' b' m')
    (n n' : Names) (r r' : Nat → Nat) (nameEq : n.constant m.former.index = n'.constant m'.former.index)
    (levelCount : b.numUniverses = b'.numUniverses) :
    let ns := declarationNames n b.recFormals
    let ns' := declarationNames n' b'.recFormals
    a.params.map (term ns r) = b₁.params.map (term ns' r') →
    a.indices.map (term ns r) = b₁.indices.map (term ns' r') →
    term ns r a.majorType = term ns' r' b₁.majorType := by
  intro ns ns' params indices
  unfold IndexedFrame.majorType apps
  rw [RecursorProof.translateApps,RecursorProof.translateApps,List.map_append,List.map_append,params,indices]
  simp only [term]
  rw [show (universes b.numUniverses b.large.toNat).map (level ns) = _ from selectedFormals b n,
    show (universes b'.numUniverses b'.large.toNat).map (level ns') = _ from selectedFormals b' n',
    show ns.constant m.former.index = ns'.constant m'.former.index from nameEq,levelCount]

theorem IndexedFrame.alignMotive {roles ann Γ b m roles' ann' Γ' b' m'}
    (a : IndexedFrame roles ann Γ b m) (b₁ : IndexedFrame roles' ann' Γ' b' m')
    (n n' : Names) (r r' : Nat → Nat)
    (inj : Function.Injective r) (inj' : Function.Injective r')
    (large : b.large = b'.large) (levelCount : b.numUniverses = b'.numUniverses) :
    let ns := declarationNames n b.recFormals
    let ns' := declarationNames n' b'.recFormals
    term ns r a.majorType = term ns' r' b₁.majorType →
    a.indices.map (term ns r) = b₁.indices.map (term ns' r') →
    term ns r a.motiveType = term ns' r' b₁.motiveType := by
  intro ns ns' major indices
  apply closePiMappedUnique inj inj' a.recursor.motiveShape b₁.recursor.motiveShape _ indices
  have sort : level ns (if b.large then .param 0 else .zero) =
      level ns' (if b'.large then .param 0 else .zero) := by
    have ff : b.recFormals = b'.recFormals := by simp [Block.recFormals,large,levelCount]
    cases flag : b.large <;> simp [ns,ns',declarationNames,flag,← large,ff,level]
  change ConLeche.Expr.forallE (term ns r a.majorType) (.sort _) =
    ConLeche.Expr.forallE (term ns' r' b₁.majorType) (.sort _)
  rw [major,sort]

theorem IndexedFrame.alignRecursor {roles ann Γ b m roles' ann' Γ' b' m'}
    (a : IndexedFrame roles ann Γ b m) (b₁ : IndexedFrame roles' ann' Γ' b' m')
    (n n' : Names) (r r' : Nat → Nat)
    (inj : Function.Injective r) (inj' : Function.Injective r')
    (closed : m.recursor.type.fvb = 0) (closed' : m'.recursor.type.fvb = 0) :
    let ns := declarationNames n b.recFormals
    let ns' := declarationNames n' b'.recFormals
    a.params.map (term ns r) = b₁.params.map (term ns' r') →
    a.indices.map (term ns r) = b₁.indices.map (term ns' r') →
    a.minors.map (term ns r) = b₁.minors.map (term ns' r') →
    term ns r a.motive = term ns' r' b₁.motive → term ns r a.major = term ns' r' b₁.major →
    (m.recursor.translate n b.recFormals).type = (m'.recursor.translate n' b'.recFormals).type := by
  intro ns ns' params indices minors motive major
  apply closePiUnique inj inj' a.recursor.typeShape b₁.recursor.typeShape _ _ closed closed'
  · change term ns r (.app (apps a.motive a.indices) a.major) =
      term ns' r' (.app (apps b₁.motive b₁.indices) b₁.major)
    simp only [term,major]
    unfold apps
    rw [RecursorProof.translateApps,RecursorProof.translateApps,motive,indices]
  · change ((a.prefixVars ++ a.indices) ++ [a.major]).map (term ns r) =
      ((b₁.prefixVars ++ b₁.indices) ++ [b₁.major]).map (term ns' r')
    simp only [IndexedFrame.prefixVars,List.map_append,List.map_cons,List.map_nil,params,indices,minors,motive,major]

theorem OrderedBinders.positions (n : Names) {xs : List Expr} (order : OrderedBinders xs) :
    ∃ r : Nat → Nat, Function.Injective r ∧ xs.map (r ∘ localDepth) = List.range xs.length := by
  obtain ⟨r,ds,inj,_,slots⟩ := consecutiveBinders n order
  refine ⟨r,inj,List.ext_getElem (by simp) ?_⟩
  intro i hi _
  have lt : i < xs.length := by simpa using hi
  obtain ⟨k,A,eq,pos,_⟩ := slots i xs[i] (List.getElem?_eq_getElem lt)
  rw [List.getElem_map,List.getElem_range,eq]
  exact pos

private theorem positionsAppend {xs ys : List Expr} {r : Nat → Nat} {start : Nat}
    (slots : (xs ++ ys).map (r ∘ localDepth) = List.range' start (xs.length+ys.length)) :
    xs.map (r ∘ localDepth) = List.range' start xs.length ∧
    ys.map (r ∘ localDepth) = List.range' (start+xs.length) ys.length := by
  rw [List.map_append,← List.range'_append] at slots
  have front := congrArg (List.take xs.length) slots
  have first : xs.map (r ∘ localDepth) = List.range' start xs.length := by
    simpa only [List.take_left' (List.length_map ..),List.take_left' (List.length_range' ..)] using front
  rw [first,Nat.one_mul] at slots
  exact ⟨first,List.append_cancel_left slots⟩

theorem IndexedFrame.positioned {roles ann Γ b m} (a : IndexedFrame roles ann Γ b m) (n : Names) :
    ∃ r : Nat → Nat, Function.Injective r ∧
      a.params.map (r ∘ localDepth) = List.range b.numParams ∧
      a.indices.map (r ∘ localDepth) = List.range' a.prefixVars.length m.numIndices ∧
      r a.motiveDepth = b.numParams ∧ r a.majorDepth = a.prefixVars.length + m.numIndices ∧
      a.minors.map (r ∘ localDepth) = List.range' (b.numParams+1) m.ctors.length := by
  have ord := orderedOfLocals a.recursor.localOrder
  obtain ⟨r,inj,all⟩ := OrderedBinders.positions n ord
  change ((a.prefixVars ++ a.indices) ++ [a.major]).map (r ∘ localDepth) = _ at all
  rw [List.range_eq_range',List.length_append,List.length_singleton] at all
  obtain ⟨t,major⟩ := positionsAppend all
  rw [List.length_append] at t
  obtain ⟨pre,indices⟩ := positionsAppend t
  change (a.params ++ (a.motive :: a.minors)).map (r ∘ localDepth) =
    List.range' 0 (a.params ++ (a.motive :: a.minors)).length at pre
  rw [List.length_append] at pre
  obtain ⟨ps,tail⟩ := positionsAppend pre
  have motive : r a.motiveDepth = b.numParams := by
    simpa only [List.map_cons,IndexedFrame.motive,localDepth,Function.comp_apply,List.length_cons,
      Nat.zero_add,List.range'_succ,List.cons.injEq,a.former.paramCount] using (List.cons.inj tail).1
  have minors : a.minors.map (r ∘ localDepth) = List.range' (b.numParams+1) m.ctors.length := by
    simpa only [a.former.paramCount,a.minorCount,Nat.zero_add] using (List.cons.inj tail).2
  have majorPos : r a.majorDepth = a.prefixVars.length + m.numIndices := by
    simpa [IndexedFrame.major,localDepth,a.former.indexCount] using (List.cons.inj major).1
  exact ⟨r,inj,by simpa only [List.range_eq_range',a.former.paramCount] using ps,
    by simpa only [Nat.zero_add,a.former.indexCount] using indices,motive,majorPos,minors⟩

end VLean.Core.Families
