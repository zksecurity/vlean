import Proof.Families.IndexedFrame
import Proof.Families.RecursorOpening

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

def IndexedFrame.motive {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m) : Expr :=
  .fvar o.motiveDepth o.motiveType

def IndexedFrame.majorType {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m) : Expr :=
  apps (.const m.former.index (universes b.numUniverses b.large.toNat)) (o.params ++ o.indices)

def IndexedFrame.major {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m) : Expr := .fvar o.majorDepth o.majorType

def IndexedFrame.prefixVars {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m) := o.params ++ o.motive :: o.minors

theorem IndexedFrame.prefixLength {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m) (single : b.members = [m]) :
    o.prefixVars.length = b.recPrefix := by
  simp [prefixVars,Block.recPrefix,Block.constructors,single,o.former.paramCount,o.minorCount,List.zipIdx]
  omega

private theorem bindSpine (ks : List Nat) (h : ConLeche.Expr) (as : List ConLeche.Expr) :
    bindLocals ks (h.mkAppN as) = (bindLocals ks h).mkAppN (as.map (bindLocals ks)) := by
  induction as generalizing h with
  | nil => rfl
  | cons a as ih =>
    change bindLocals ks ((ConLeche.Expr.app h a).mkAppN as) = _
    rw [ih,bindApp]
    rfl

theorem IndexedFrame.resultType {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m)
    (single : b.members = [m]) (n : Names) :
    ∃ ds, (m.recursor.translate n b.recFormals).type.stripPis (b.recPrefix + m.numIndices + 1) = some
      (ds,.app ((ConLeche.Expr.bvar (b.recPrefix + m.numIndices - b.numParams)).mkAppN
        (ConLeche.structPsAt 1 m.numIndices)) (.bvar 0)) := by
  let ns := declarationNames n b.recFormals
  let xs := o.prefixVars ++ o.indices ++ [o.major]
  let ks := xs.map localDepth
  have ord : OrderedBinders xs := orderedOfLocals o.recursor.localOrder
  have distinct := ord.increasing.imp (fun lt => Nat.ne_of_lt lt)
  have nf := o.prefixLength single
  have nk := o.former.indexCount
  have np := o.former.paramCount
  have nx : xs.length = b.recPrefix + m.numIndices + 1 := by simp [xs,nf,nk,Nat.add_assoc]
  have aM : xs[b.numParams]? = some o.motive := by
    have pre : b.numParams < o.prefixVars.length := by simp [IndexedFrame.prefixVars,np]
    change ((o.prefixVars ++ o.indices) ++ [o.major])[b.numParams]? = _
    rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_left pre,← np]
    simp [IndexedFrame.prefixVars]
  have aJ : xs[b.recPrefix + m.numIndices]? = some o.major := by
    simp [xs,← nf,← nk]
  have boundAt (i : Nat) (x : Expr) (h : xs[i]? = some x) :
      bindLocals ks (term ns id x) = .bvar (xs.length-1-i) := by
    have depth : ks[i]? = some (localDepth x) := by simp [ks,List.getElem?_map,h]
    have pr := bindAt distinct depth (term ns id (localDomain x))
    have sh := ord.locals x (List.mem_iff_getElem?.mpr ⟨i,h⟩)
    conv => lhs; rw [sh]
    simpa [ks,term] using pr
  have indexBind : (o.indices.map (fun x => bindLocals ks (term ns id x))) = ConLeche.structPsAt 1 m.numIndices := by
    apply List.ext_getElem
    · simp [ConLeche.structPsAt,nk]
    · intro k h _
      have inside : k < o.indices.length := by simpa using h
      simp only [List.getElem_map,ConLeche.structPsAt,List.getElem_range]
      have atI : xs[b.recPrefix + k]? = some o.indices[k] := by
        change ((o.prefixVars ++ o.indices) ++ [o.major])[b.recPrefix+k]? = _
        rw [List.getElem?_append_left (by simp [nf]; omega),List.getElem?_append_right (by rw [nf]; omega),nf,
          Nat.add_sub_cancel_left,List.getElem?_eq_getElem inside]
      rw [boundAt _ _ atI,nx]
      congr 1; omega
  have body : term ns id (.app (apps o.motive o.indices) o.major) =
      .app ((term ns id o.motive).mkAppN (o.indices.map (term ns id))) (term ns id o.major) := by
    simp only [term,apps,RecursorProof.translateApps]
  obtain ⟨ds,h⟩ := closedTail ns xs ord.locals (term ns id (.app (apps o.motive o.indices) o.major))
  have cl := closePiEq (fun _ _ _ _ _ => id) o.recursor.typeShape ns id Function.injective_id
  have hCl : term ns id m.recursor.type = closePiAt ns id xs (term ns id (.app (apps o.motive o.indices) o.major)) := cl
  refine ⟨ds,?_⟩
  change (term ns id m.recursor.type).stripPis _ = _
  rw [hCl,← nx,h,body,bindApp,bindSpine,List.map_map]
  rw [show (bindLocals ks ∘ term ns id) = (fun x => bindLocals ks (term ns id x)) from rfl, indexBind,
    boundAt _ _ aM,boundAt _ _ aJ,nx]
  congr 5 <;> omega

private theorem bindVars (ns : Names) (xs vs : List Expr) (ord : OrderedBinders xs) (start : Nat)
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

theorem IndexedFrame.majorDomain {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m)
    (single : b.members = [m]) (n : Names) :
    ∃ ds tail, (m.recursor.translate n b.recFormals).type.stripPis (b.recPrefix + m.numIndices) = some
      (ds,.forallE (ConLeche.Expr.mkAppN (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
        (((List.range b.numParams).map (fun j => .bvar (b.recPrefix+m.numIndices-1-j))) ++
          ConLeche.structPsAt 0 m.numIndices)) tail) := by
  let ns := declarationNames n b.recFormals
  let xs := o.prefixVars ++ o.indices
  let tt := (term ns id (.app (apps o.motive o.indices) o.major)).abstract1 o.majorDepth 0
  have ord : OrderedBinders xs := (orderedOfLocals o.recursor.localOrder).left
  have preLen := o.prefixLength single
  have idxLen := o.former.indexCount
  have np := o.former.paramCount
  have len : xs.length = b.recPrefix + m.numIndices := by simp [xs,preLen,idxLen]
  have hCl : term ns id m.recursor.type = closePiAt ns id xs (.forallE (term ns id o.majorType) tt) := by
    have x := closePiEq (fun _ _ _ _ _ => id) o.recursor.typeShape ns id Function.injective_id
    change term ns id m.recursor.type = closePiAt ns id (xs ++ [o.major]) _ at x
    rwa [closePiAt,List.foldr_append] at x
  obtain ⟨ds,t,cut⟩ := closedMajor ns xs ord.locals (term ns id o.majorType) tt
  have head : term ns id o.majorType = ConLeche.Expr.mkAppN
      (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
        ((o.params ++ o.indices).map (term ns id)) := by
    unfold IndexedFrame.majorType apps
    rw [RecursorProof.translateApps]
    simp only [term,show (universes b.numUniverses b.large.toNat).map (level ns) = _ from selectedFormals b n]
    rfl
  have ps := bindVars ns xs o.params ord 0 (fun j lt => by
    change (o.prefixVars ++ o.indices)[0+j]? = _
    rw [Nat.zero_add,List.getElem?_append_left (by simp [IndexedFrame.prefixVars]; omega)]
    simp [IndexedFrame.prefixVars,List.getElem?_append_left lt,List.getElem?_eq_getElem lt])
  have ind := bindVars ns xs o.indices ord b.recPrefix (fun j lt => by
    change (o.prefixVars ++ o.indices)[b.recPrefix+j]? = _
    rw [List.getElem?_append_right (by rw [preLen]; omega),preLen,Nat.add_sub_cancel_left,List.getElem?_eq_getElem lt])
  have indices : (o.indices.map (term ns id)).map (bindLocals (xs.map localDepth)) =
      ConLeche.structPsAt 0 m.numIndices := by
    rw [ind,idxLen,len,ConLeche.structPsAt]
    apply List.map_congr_left
    intro j hj
    have jlt := List.mem_range.mp hj
    congr 1; omega
  change ∃ ds tail, (term ns id m.recursor.type).stripPis _ = _
  rw [hCl,head]
  have final := cut
  rw [head,bindApps,List.map_append,List.map_append,ps,indices,len,np] at final
  exact ⟨ds,t,by simpa only [List.map_append,Nat.zero_add] using final⟩

theorem IndexedFrame.typeReferences {roles ann Γ b m K} (o : IndexedFrame roles ann Γ b m)
    (former : Locality.Kept K m.former.type) (hasFormer : K m.former.index)
    (hasCtor : ∀ c ∈ m.ctors, Locality.Kept K c.type ∧ K c.index)
    (_ : Locality.Closed Γ.1 Γ.2 K)
    (stageF : let G := withTypes Γ b roles b.formers; Locality.Closed G.1 G.2 K) :
    Locality.Kept K m.recursor.type := by
  let pre := o.prefixVars
  have binds := (o.former.telescope.references stageF (Locality.plainKept o.former.shift former) (by simp)).1
  have params x (hx : x ∈ o.params) := binds x (List.mem_append_left _ hx)
  have indices x (hx : x ∈ o.indices) := binds x (List.mem_append_right _ hx)
  have major : Locality.Kept K o.majorType := appsKept hasFormer binds
  have mot : Locality.Kept K o.motive := by
    change Locality.Kept K o.motiveType
    have body : Locality.Kept K (.pi o.majorType (.sort (if b.large then .param 0 else .zero))) := ⟨major,trivial⟩
    exact closePiKept o.recursor.motiveShape body indices
  have minors (x) (hx : x ∈ o.minors) : Locality.Kept K x := by
    obtain ⟨j,hj⟩ := List.getElem?_of_mem hx
    have bound : j < m.ctors.length := by rw [← o.minorCount]; exact (List.getElem?_eq_some_iff.mp hj).1
    let k : Fin m.ctors.length := ⟨j,bound⟩
    obtain ⟨minor,flag,hit,_,cert⟩ := o.constructors k
    obtain rfl : x = minor := Option.some.inj (hj.symm.trans hit)
    let c := m.ctors[k]
    have prev := hasCtor c (List.getElem_mem k.isLt)
    obtain ⟨shifted,fields,pds,domains,resolved,depth,ty,sorts,opening,_,mn,_⟩ := cert.shape
    have vars := (opening.telescope.references stageF (Locality.plainKept opening.shift prev.1)
      (by simpa only [List.take_append_length] using params)).1
    have target := (opening.telescope.references stageF (Locality.plainKept opening.shift prev.1)
      (by simpa only [List.take_append_length] using params)).2.2
    have reaches : ∀ a ∈ resolved, Locality.Kept K a := by
      have all : ∀ as (f : Expr), Locality.Kept K (apps f as) → ∀ a ∈ as, Locality.Kept K a := by
        intro as
        induction as with
        | nil => simp
        | cons a as ih =>
          intro f keep y mem
          rcases List.mem_cons.mp mem with rfl | later
          · have head : ∀ (vs : List Expr) g, Locality.Kept K (apps g vs) → Locality.Kept K g := by
              intro vs; induction vs with
              | nil => exact fun _ h => h
              | cons v vs ih => exact fun g h => (ih (.app g v) h).1
            exact (head as (.app f y) keep).2
          · exact ih (.app f a) keep y later
      exact fun a ha => all (o.params ++ resolved) _ (by simpa using target) a (List.mem_append_right _ ha)
    rw [mn.localExpr]
    change Locality.Kept K ty
    exact closePiKept mn.typeShape ⟨appsKept mot reaches,appsKept prev.2 vars⟩
      (fun a ha => vars _ (List.mem_append_right _ ha))
  apply closePiKept o.recursor.typeShape ⟨appsKept mot indices,major⟩
  intro x mem
  rcases List.mem_append.mp mem with prefixOrIndices | last
  · rcases List.mem_append.mp prefixOrIndices with prefixOnly | indexOnly
    · rcases List.mem_append.mp prefixOnly with param | rest
      · exact params x param
      · rcases List.mem_cons.mp rest with eq | minor
        · exact eq ▸ mot
        · exact minors x minor
    · exact indices x indexOnly
  · obtain rfl := List.mem_singleton.mp last; exact major

end VLean.Core.Families
