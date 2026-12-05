import Proof.Families.MutualPrefixRead
import Proof.Families.RecursiveShape

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

private theorem mutualBindSpine (ks : List Nat) (h : ConLeche.Expr) (as : List ConLeche.Expr) :
    bindLocals ks (h.mkAppN as) = (bindLocals ks h).mkAppN (as.map (bindLocals ks)) := by
  induction as generalizing h with
  | nil => rfl
  | cons a as ih =>
    change bindLocals ks ((ConLeche.Expr.app h a).mkAppN as) = _
    rw [ih,bindApp]
    rfl

private theorem mutualBindVars (ns : Names) (xs vs : List Expr) (ord : OrderedBinders xs) (start : Nat)
    (atPos : ∀ i (hi : i < vs.length), xs[start+i]? = some vs[i]) :
    (vs.map (term ns id)).map (bindLocals (xs.map localDepth)) =
      (List.range vs.length).map (fun i => ConLeche.Expr.bvar (xs.length-1-(start+i))) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have lt : i < vs.length := by simpa using hi
  let x := vs[i]
  have atX : xs[start+i]? = some x := atPos i lt
  have var := ord.locals x (List.mem_of_getElem? atX)
  have atD : (xs.map localDepth)[start+i]? = some (localDepth x) := by simp [List.getElem?_map,atX]
  have pos := bindAt (ord.increasing.imp Nat.ne_of_lt) atD (term ns id (localDomain x))
  simp only [List.getElem_map,List.getElem_range]
  change bindLocals _ (term ns id x) = _
  conv => lhs; arg 2; arg 3; rw [var]
  simpa only [term,id_eq,List.length_map] using pos

/-- The checked recursor of member `i` ends in its own motive, which sits at
slot `numParams + i` of the common prefix, applied to its indices and major. -/
theorem MutualFamily.resultType {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (i : Fin b.members.length) (n : Names) :
    ∃ ds, (b.members[i].recursor.translate n b.recFormals).type.stripPis
        (b.recPrefix + b.members[i].numIndices + 1) = some
      (ds,.app ((ConLeche.Expr.bvar (b.recPrefix + b.members[i].numIndices - (b.numParams + i.val))).mkAppN
        (ConLeche.structPsAt 1 b.members[i].numIndices)) (.bvar 0)) := by
  let ns := declarationNames n b.recFormals
  let ml := family.memberLayout i
  let major := Expr.fvar ml.majorDepth (apps (recursiveFamily b b.members[i]) (L.params ++ ml.indices))
  have checked := (family.memberAt i).recursor
  let xs := L.prefixVars ++ ml.indices ++ [major]
  let ks := xs.map localDepth
  have ord : OrderedBinders xs := orderedOfLocals checked.localOrder
  have distinct := ord.increasing.imp (fun lt => Nat.ne_of_lt lt)
  have nf := family.prefixLength
  have nk : ml.indices.length = b.members[i].numIndices := (family.memberAt i).former.indexCount
  have np := family.paramsCount
  have nx : xs.length = b.recPrefix + b.members[i].numIndices + 1 := by simp [xs,nf,nk,Nat.add_assoc]
  have aM : xs[b.numParams + i.val]? = some ml.motive := by
    have atMotive : L.prefixVars[L.params.length+i.val]? = some ml.motive := by
      rw [L.prefixVars_eq,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [family.motivesCount]; exact i.isLt)]
      exact family.motiveAt i
    have pre : b.numParams + i.val < L.prefixVars.length := (List.getElem?_eq_some_iff.mp (np ▸ atMotive)).1
    change ((L.prefixVars ++ ml.indices) ++ [major])[b.numParams + i.val]? = _
    rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_left pre,← np]
    exact atMotive
  have aJ : xs[b.recPrefix + b.members[i].numIndices]? = some major := by
    change ((L.prefixVars ++ ml.indices) ++ [major])[b.recPrefix + b.members[i].numIndices]? = _
    rw [List.getElem?_append_right (by simp [nf,nk]),List.length_append,nf,nk,Nat.sub_self]
    rfl
  have boundAt (k : Nat) (x : Expr) (h : xs[k]? = some x) :
      bindLocals ks (term ns id x) = .bvar (xs.length-1-k) := by
    have depth : ks[k]? = some (localDepth x) := by simp [ks,List.getElem?_map,h]
    have pr := bindAt distinct depth (term ns id (localDomain x))
    have sh := ord.locals x (List.mem_iff_getElem?.mpr ⟨k,h⟩)
    conv => lhs; rw [sh]
    simpa [ks,term] using pr
  have indexBind : (ml.indices.map (fun x => bindLocals ks (term ns id x))) =
      ConLeche.structPsAt 1 b.members[i].numIndices := by
    apply List.ext_getElem
    · simp [ConLeche.structPsAt,nk]
    · intro k h _
      have inside : k < ml.indices.length := by simpa using h
      simp only [List.getElem_map,ConLeche.structPsAt,List.getElem_range]
      have atI : xs[b.recPrefix + k]? = some ml.indices[k] := by
        change ((L.prefixVars ++ ml.indices) ++ [major])[b.recPrefix+k]? = _
        rw [List.getElem?_append_left (by simp [nf]; omega),List.getElem?_append_right (by rw [nf]; omega),nf,
          Nat.add_sub_cancel_left,List.getElem?_eq_getElem inside]
      rw [boundAt _ _ atI,nx]
      congr 1; omega
  have body : term ns id (.app (apps ml.motive ml.indices) major) =
      .app ((term ns id ml.motive).mkAppN (ml.indices.map (term ns id))) (term ns id major) := by
    simp only [term,apps,RecursorProof.translateApps]
  obtain ⟨ds,h⟩ := closedTail ns xs ord.locals (term ns id (.app (apps ml.motive ml.indices) major))
  have cl := closePiEq (fun _ _ _ _ _ => id) checked.typeShape ns id Function.injective_id
  have hCl : term ns id b.members[i].recursor.type =
      closePiAt ns id xs (term ns id (.app (apps ml.motive ml.indices) major)) := cl
  refine ⟨ds,?_⟩
  change (term ns id b.members[i].recursor.type).stripPis _ = _
  rw [hCl,← nx,h,body,bindApp,mutualBindSpine,List.map_map]
  rw [show (bindLocals ks ∘ term ns id) = (fun x => bindLocals ks (term ns id x)) from rfl, indexBind,
    boundAt _ _ aM,boundAt _ _ aJ,nx]
  congr 5 <;> omega

/-- The major premise of member `i`'s recursor is its own former applied to
the common parameters and its own indices. -/
theorem MutualFamily.majorDomain {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (i : Fin b.members.length) (n : Names) :
    ∃ ds tail, (b.members[i].recursor.translate n b.recFormals).type.stripPis
        (b.recPrefix + b.members[i].numIndices) = some
      (ds,.forallE (ConLeche.Expr.mkAppN (.const (n.constant b.members[i].former.index)
          ((familyFormals b.numUniverses).map .param))
        (((List.range b.numParams).map (fun j => .bvar (b.recPrefix+b.members[i].numIndices-1-j))) ++
          ConLeche.structPsAt 0 b.members[i].numIndices)) tail) := by
  let ns := declarationNames n b.recFormals
  let ml := family.memberLayout i
  let majorType := apps (recursiveFamily b b.members[i]) (L.params ++ ml.indices)
  let major := Expr.fvar ml.majorDepth majorType
  have checked := (family.memberAt i).recursor
  let xs := L.prefixVars ++ ml.indices
  let tt := (term ns id (.app (apps ml.motive ml.indices) major)).abstract1 ml.majorDepth 0
  have ord : OrderedBinders xs := (orderedOfLocals checked.localOrder).left
  have preLen := family.prefixLength
  have idxLen : ml.indices.length = b.members[i].numIndices := (family.memberAt i).former.indexCount
  have np := family.paramsCount
  have len : xs.length = b.recPrefix + b.members[i].numIndices := by simp [xs,preLen,idxLen]
  have hCl : term ns id b.members[i].recursor.type = closePiAt ns id xs (.forallE (term ns id majorType) tt) := by
    have x := closePiEq (fun _ _ _ _ _ => id) checked.typeShape ns id Function.injective_id
    change term ns id b.members[i].recursor.type = closePiAt ns id (xs ++ [major]) _ at x
    rwa [closePiAt,List.foldr_append] at x
  obtain ⟨ds,t,cut⟩ := closedMajor ns xs ord.locals (term ns id majorType) tt
  have head : term ns id majorType = ConLeche.Expr.mkAppN
      (.const (n.constant b.members[i].former.index) ((familyFormals b.numUniverses).map .param))
        ((L.params ++ ml.indices).map (term ns id)) := by
    unfold majorType apps recursiveFamily
    rw [RecursorProof.translateApps]
    simp only [term,show (universes b.numUniverses b.large.toNat).map (level ns) = _ from selectedFormals b n]
    rfl
  have ps := mutualBindVars ns xs L.params ord 0 (fun j lt => by
    change (L.prefixVars ++ ml.indices)[0+j]? = _
    have within : j < L.prefixVars.length := by rw [L.prefixVars_eq]; simp; omega
    rw [Nat.zero_add,List.getElem?_append_left within]
    rw [L.prefixVars_eq,List.getElem?_append_left lt,List.getElem?_eq_getElem lt])
  have ind := mutualBindVars ns xs ml.indices ord b.recPrefix (fun j lt => by
    change (L.prefixVars ++ ml.indices)[b.recPrefix+j]? = _
    rw [List.getElem?_append_right (by rw [preLen]; omega),preLen,Nat.add_sub_cancel_left,List.getElem?_eq_getElem lt])
  have indices : (ml.indices.map (term ns id)).map (bindLocals (xs.map localDepth)) =
      ConLeche.structPsAt 0 b.members[i].numIndices := by
    rw [ind,idxLen,len,ConLeche.structPsAt]
    apply List.map_congr_left
    intro j hj
    have jlt := List.mem_range.mp hj
    congr 1; omega
  change ∃ ds tail, (term ns id b.members[i].recursor.type).stripPis _ = _
  rw [hCl,head]
  have final := cut
  rw [head,bindApps,List.map_append,List.map_append,ps,indices,len,np] at final
  exact ⟨ds,t,by simpa only [List.map_append,Nat.zero_add] using final⟩

end VLean.Core.Families
