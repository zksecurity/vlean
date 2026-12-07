/-
The syntactic reading of a recursor's frame, shared by the indexed, recursive and mutual families.

All three certify their recursor with the same `IndexedRecursorShape`: a prefix `pre` of `rP`
binders (parameters, motives, minors), `nIdx` indices, and a major `.fvar majorDepth majorType`.
Where the families differ is the position `p` of the motive being eliminated into: `numParams` for
an indexed or recursive member and `numParams + memberIndex` for a mutual one.  Everything else of
what `IndexedPublicReads` reads off the stored type is independent of `p`; here it is proved once:

* `SharedRecursorFrame` (a `Prop`): the lengths `pre.length = rP`, `indices.length = nIdx`, the
  motive at slot `p` of the prefix, and `majorType` exactly the family applied to the first
  `numParams` prefix variables and the indices;
* `typeStrip`: the stored type stripped of its `rP + nIdx + 1` binders has the closed local
  domains as its domains and `sharedResultBody rP nIdx p` as its body, whose head is
  `.bvar (rP + nIdx - p)`;
* `iotaFrame_eq`: `iotaFrame` exists, with the first `rP` closed domains as the rule prefix;
* `majorAt`: the major's closed domain is `sharedMajorDom`, a constant head applied to the
  parameter variables `rP + nIdx - 1 - j` and the index variables.

`IndexedFrame.sharedFrame` and `RecursiveFrame.sharedFrame` build the hypotheses from the
certificate (`p = numParams`); `MutualFamily.sharedFrame` does so for member `i`
(`p = numParams + i`).
-/
import Proof.Families.IndexedPublicReads
import Proof.Families.RecursiveShape
import Proof.Families.MutualShape

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

/-- The data a recursor's shape fixes about its frame: the lengths of the prefix and of the indices,
the slot of the eliminated motive in the prefix, and the major's type as the family applied to the
parameters (the first `numParams` prefix variables) and the indices. -/
structure SharedRecursorFrame (ΓR : Context) (b : Block) (m : Member) (pre indices : List Expr)
    (motiveDepth majorDepth : Nat) (motiveType majorType : Expr) (rP nIdx p : Nat) : Prop where
  shape : IndexedRecursorShape ΓR b m pre indices (.fvar motiveDepth motiveType)
    (.fvar majorDepth majorType) majorType motiveType
  preLength : pre.length = rP
  indexLength : indices.length = nIdx
  paramsLe : b.numParams ≤ rP
  motiveSlot : pre[p]? = some (.fvar motiveDepth motiveType)
  majorSpine : majorType = apps (.const m.former.index (universes b.numUniverses b.large.toNat))
    (pre.take b.numParams ++ indices)

/-- The recursor's binders: the prefix, the indices and the major. -/
def sharedLocals (pre indices : List Expr) (majorDepth : Nat) (majorType : Expr) : List Expr :=
  pre ++ indices ++ [.fvar majorDepth majorType]

/-- The recursor's result in its own binders: the motive in slot `p` at the indices and the major. -/
def sharedResultBody (rP nIdx p : Nat) : ConLeche.Expr :=
  .app ((ConLeche.Expr.bvar (rP + nIdx - p)).mkAppN (ConLeche.structPsAt 1 nIdx)) (.bvar 0)

/-- The recursor's major binder's domain: the family at the parameter and index variables. -/
def sharedMajorDom (b : Block) (m : Member) (n : Names) (rP nIdx : Nat) : ConLeche.Expr :=
  ConLeche.Expr.mkAppN (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
    (((List.range b.numParams).map (fun j => .bvar (rP + nIdx - 1 - j))) ++ ConLeche.structPsAt 0 nIdx)

theorem sharedResultBody_getAppFn (rP nIdx p : Nat) :
    (sharedResultBody rP nIdx p).getAppFn = .bvar (rP + nIdx - p) := by
  simp [sharedResultBody,ConLeche.Expr.getAppFn,ConLeche.Expr.getAppFn_mkAppN]

theorem sharedResultBody_getAppArgs (rP nIdx p : Nat) :
    (sharedResultBody rP nIdx p).getAppArgs = ConLeche.structPsAt 1 nIdx ++ [.bvar 0] := by
  simp [sharedResultBody,ConLeche.Expr.getAppArgs_mkAppN,ConLeche.Expr.getAppArgs]

theorem sharedMajorDom_getAppFn (b : Block) (m : Member) (n : Names) (rP nIdx : Nat) :
    (sharedMajorDom b m n rP nIdx).getAppFn =
      .const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param) := by
  simp [sharedMajorDom,ConLeche.Expr.getAppFn_mkAppN,ConLeche.Expr.getAppFn]

theorem sharedMajorDom_getAppArgs (b : Block) (m : Member) (n : Names) (rP nIdx : Nat) :
    (sharedMajorDom b m n rP nIdx).getAppArgs =
      ((List.range b.numParams).map (fun j => .bvar (rP + nIdx - 1 - j))) ++ ConLeche.structPsAt 0 nIdx := by
  simp [sharedMajorDom,ConLeche.Expr.getAppArgs_mkAppN,ConLeche.Expr.getAppArgs]

section Frame
variable {ΓR : Context} {b : Block} {m : Member} {pre indices : List Expr}
  {motiveDepth majorDepth : Nat} {motiveType majorType : Expr} {rP nIdx p : Nat}

theorem SharedRecursorFrame.locals_length
    (F : SharedRecursorFrame ΓR b m pre indices motiveDepth majorDepth motiveType majorType rP nIdx p) :
    (sharedLocals pre indices majorDepth majorType).length = rP + nIdx + 1 := by
  simp [sharedLocals,F.preLength,F.indexLength,Nat.add_assoc]

theorem SharedRecursorFrame.locals_ordered
    (F : SharedRecursorFrame ΓR b m pre indices motiveDepth majorDepth motiveType majorType rP nIdx p) :
    OrderedBinders (sharedLocals pre indices majorDepth majorType) :=
  orderedOfLocals F.shape.localOrder

theorem SharedRecursorFrame.slot_lt
    (F : SharedRecursorFrame ΓR b m pre indices motiveDepth majorDepth motiveType majorType rP nIdx p) :
    p < rP := by
  have := (List.getElem?_eq_some_iff.mp F.motiveSlot).1
  have := F.preLength
  omega

theorem SharedRecursorFrame.locals_motive
    (F : SharedRecursorFrame ΓR b m pre indices motiveDepth majorDepth motiveType majorType rP nIdx p) :
    (sharedLocals pre indices majorDepth majorType)[p]? = some (.fvar motiveDepth motiveType) := by
  have lt : p < pre.length := by have := F.slot_lt; have := F.preLength; omega
  rw [sharedLocals,List.getElem?_append_left (by simp; omega),List.getElem?_append_left lt]
  exact F.motiveSlot

theorem SharedRecursorFrame.locals_major
    (F : SharedRecursorFrame ΓR b m pre indices motiveDepth majorDepth motiveType majorType rP nIdx p) :
    (sharedLocals pre indices majorDepth majorType)[rP + nIdx]? = some (.fvar majorDepth majorType) := by
  have : rP + nIdx = (pre ++ indices).length := by simp [F.preLength,F.indexLength]
  rw [sharedLocals,this]
  simp

private theorem sharedBindSpine (ks : List Nat) (h : ConLeche.Expr) (as : List ConLeche.Expr) :
    bindLocals ks (h.mkAppN as) = (bindLocals ks h).mkAppN (as.map (bindLocals ks)) := by
  induction as generalizing h with
  | nil => rfl
  | cons a as ih =>
    change bindLocals ks ((ConLeche.Expr.app h a).mkAppN as) = _
    rw [ih,bindApp]
    rfl

/-- The result of the recursor's type, closed over all of its locals: the motive's bound variable at
the indices' and the major's. -/
theorem SharedRecursorFrame.resultBody_eq
    (F : SharedRecursorFrame ΓR b m pre indices motiveDepth majorDepth motiveType majorType rP nIdx p)
    (n : Names) :
    bindLocals ((sharedLocals pre indices majorDepth majorType).map localDepth)
      (term (declarationNames n b.recFormals) id
        (.app (apps (.fvar motiveDepth motiveType) indices) (.fvar majorDepth majorType))) =
      sharedResultBody rP nIdx p := by
  let ns := declarationNames n b.recFormals
  let xs := sharedLocals pre indices majorDepth majorType
  let ks := xs.map localDepth
  have ord : OrderedBinders xs := F.locals_ordered
  have distinct := ord.increasing.imp (fun lt => Nat.ne_of_lt lt)
  have nx : xs.length = rP + nIdx + 1 := F.locals_length
  have boundAt (i : Nat) (x : Expr) (h : xs[i]? = some x) :
      bindLocals ks (term ns id x) = .bvar (xs.length-1-i) := by
    have depth : ks[i]? = some (localDepth x) := by simp [ks,List.getElem?_map,h]
    have pr := bindAt distinct depth (term ns id (localDomain x))
    have sh := ord.locals x (List.mem_iff_getElem?.mpr ⟨i,h⟩)
    conv => lhs; rw [sh]
    simpa [ks,term] using pr
  have indexBind : (indices.map (fun x => bindLocals ks (term ns id x))) = ConLeche.structPsAt 1 nIdx := by
    apply List.ext_getElem
    · simp [ConLeche.structPsAt,F.indexLength]
    · intro k h _
      have inside : k < indices.length := by simpa using h
      simp only [List.getElem_map,ConLeche.structPsAt,List.getElem_range]
      have atI : xs[rP + k]? = some indices[k] := by
        change ((pre ++ indices) ++ [Expr.fvar majorDepth majorType])[rP+k]? = _
        rw [List.getElem?_append_left (by simp [F.preLength]; omega),List.getElem?_append_right (by rw [F.preLength]; omega),
          F.preLength,Nat.add_sub_cancel_left,List.getElem?_eq_getElem inside]
      rw [boundAt _ _ atI,nx]
      congr 1; omega
  have body : term ns id (.app (apps (.fvar motiveDepth motiveType) indices) (.fvar majorDepth majorType)) =
      .app ((term ns id (.fvar motiveDepth motiveType)).mkAppN (indices.map (term ns id)))
        (term ns id (.fvar majorDepth majorType)) := by
    simp only [term,apps,RecursorProof.translateApps]
  rw [body,bindApp,sharedBindSpine,List.map_map]
  rw [show (bindLocals ks ∘ term ns id) = (fun x => bindLocals ks (term ns id x)) from rfl, indexBind,
    boundAt _ _ F.locals_motive,boundAt _ _ F.locals_major,nx]
  unfold sharedResultBody
  congr 5 <;> omega

/-- **The stored recursor type, stripped of all its binders**: each domain is its local's
annotation, closed over the earlier locals, and the result is the motive in slot `p` applied to the
indices and the major. -/
theorem SharedRecursorFrame.typeStrip
    (F : SharedRecursorFrame ΓR b m pre indices motiveDepth majorDepth motiveType majorType rP nIdx p)
    (n : Names) :
    (m.recursor.translate n b.recFormals).type.stripPis (rP + nIdx + 1) =
      some (closeDoms (declarationNames n b.recFormals) (sharedLocals pre indices majorDepth majorType),
        sharedResultBody rP nIdx p) := by
  have cl := closePiEq (fun _ _ _ _ _ => id) F.shape.typeShape (declarationNames n b.recFormals) id
    Function.injective_id
  have strip := closePiAt_strip (declarationNames n b.recFormals) (sharedLocals pre indices majorDepth majorType)
    F.locals_ordered.locals
    (term (declarationNames n b.recFormals) id
      (.app (apps (.fvar motiveDepth motiveType) indices) (.fvar majorDepth majorType)))
  rw [F.locals_length,F.resultBody_eq n] at strip
  have e : (m.recursor.translate n b.recFormals).type =
      closePiAt (declarationNames n b.recFormals) id (pre ++ indices ++ [.fvar majorDepth majorType])
        (term (declarationNames n b.recFormals) id
          (.app (apps (.fvar motiveDepth motiveType) indices) (.fvar majorDepth majorType))) := cl
  rw [e]
  exact strip

private def sharedMotiveAt : ConLeche.Expr → Nat → ConLeche.Level → Prop
  | .forallE A _, 0, u => A.piResult = .sort u
  | .forallE _ B, k+1, u => sharedMotiveAt B k u
  | _, _, _ => False

private theorem sharedSortAbstract {A : ConLeche.Expr} {u : ConLeche.Level}
    (h : A.piResult = .sort u) (d k : Nat) : (A.abstract1 d k).piResult = .sort u := by
  induction A generalizing k <;> try contradiction
  case sort v => exact h
  case forallE a body ia ib => exact ib h (k+1)

private theorem sharedMotiveAtAbstract {T : ConLeche.Expr} {i : Nat} {u : ConLeche.Level}
    (h : sharedMotiveAt T i u) (d k : Nat) : sharedMotiveAt (T.abstract1 d k) i u := by
  induction i generalizing T k with
  | zero =>
    cases T <;> try contradiction
    exact sharedSortAbstract h d k
  | succ i ih =>
    cases T <;> try contradiction
    exact ih h (k+1)

private theorem sharedMotiveAtClose (ns : Names) {xs : List Expr}
    (vars : ∀ x ∈ xs, x = .fvar (localDepth x) (localDomain x))
    (endType : ConLeche.Expr) {k : Nat} {d : Nat} {A : Expr} {u : ConLeche.Level}
    (atMotive : xs[k]? = some (.fvar d A)) (domain : (term ns id A).piResult = .sort u) :
    sharedMotiveAt (closePiAt ns id xs endType) k u := by
  induction xs generalizing k with
  | nil => simp at atMotive
  | cons x xs ih =>
    have hx := vars x List.mem_cons_self
    cases x <;> cases hx
    case fvar.refl kx a =>
      cases k with
      | zero => cases atMotive; exact domain
      | succ k =>
        exact sharedMotiveAtAbstract (ih (fun z hz => vars z (List.mem_cons_of_mem _ hz)) atMotive) kx 0

private theorem sharedMotiveAtStrip {T r : ConLeche.Expr} {pre : List ConLeche.Expr} {u : ConLeche.Level}
    {rp np : Nat} (lt : np < rp) (h : sharedMotiveAt T np u) (peel : T.stripPis rp = some (pre,r)) :
    (pre.getD np default).piResult = .sort u := by
  induction rp generalizing T pre np with
  | zero => omega
  | succ rp ih =>
    cases T <;> try contradiction
    case forallE =>
      obtain ⟨⟨xs,_⟩,hp,eq⟩ := Option.map_eq_some_iff.mp peel
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      cases np with
      | zero => exact h
      | succ k => exact ih (np := k) (pre := xs) (by omega) h hp

private theorem sharedClosePiResult (ns : Names) {xs : List Expr} {A : Expr} {u : ConLeche.Level}
    (h : (term ns id A).piResult = .sort u) : (closePiAt ns id xs (term ns id A)).piResult = .sort u := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    change (closePiAt ns id (x :: xs) (term ns id A)).piResult = _
    cases x <;> try exact ih
    case fvar d B => exact sharedSortAbstract ih d 0

/-- **The recursor's frame exists** (`iotaFrame`): the rule prefix is the first `rP` closed domains,
the index and major domains the rest, and the body is the motive in slot `p` at the indices and the
major. -/
theorem SharedRecursorFrame.iotaFrame_eq
    (F : SharedRecursorFrame ΓR b m pre indices motiveDepth majorDepth motiveType majorType rP nIdx p)
    (n : Names) :
    ∃ u, ConLeche.iotaFrame (m.recursor.translate n b.recFormals) (rP + nIdx) rP =
      some ((closeDoms (declarationNames n b.recFormals) (sharedLocals pre indices majorDepth majorType)).take rP,
        (closeDoms (declarationNames n b.recFormals) (sharedLocals pre indices majorDepth majorType)).drop rP,
        sharedResultBody rP nIdx p,u) := by
  let ns := declarationNames n b.recFormals
  let w : ConLeche.Level := if b.large then .param (ns.levelParam 0) else .zero
  have strip := F.typeStrip n
  rw [show rP + nIdx + 1 = rP + (nIdx+1) by omega] at strip
  obtain ⟨r,h1,h2⟩ := stripPis_split _ strip
  have atSlot : sharedMotiveAt (m.recursor.translate n b.recFormals).type p w := by
    change sharedMotiveAt (term ns id m.recursor.type) _ _
    rw [closePiEq (fun _ _ _ _ _ => id) F.shape.typeShape ns id Function.injective_id]
    apply sharedMotiveAtClose ns F.locals_ordered.locals _ (d := motiveDepth) F.locals_motive
    rw [closePiEq (fun _ _ _ _ _ => id) F.shape.motiveShape ns id Function.injective_id]
    apply sharedClosePiResult
    cases flag : b.large <;> simp [term,level,w,flag,ConLeche.Expr.piResult]
  have slots := sharedMotiveAtStrip F.slot_lt atSlot h1
  have sz : (List.take rP (closeDoms (declarationNames n b.recFormals)
      (sharedLocals pre indices majorDepth majorType))).length = rP := by
    simp [closeDoms,F.locals_length]; omega
  have lt := F.slot_lt
  have hml : ConLeche.motiveLevel?
      (List.take rP (closeDoms (declarationNames n b.recFormals) (sharedLocals pre indices majorDepth majorType)))
      nIdx (sharedResultBody rP nIdx p) = some w := by
    unfold ConLeche.motiveLevel?
    rw [sharedResultBody_getAppFn]
    simp only [sz]
    have hc : nIdx+1 ≤ rP+nIdx-p ∧ rP+nIdx-p < nIdx+1+rP := by omega
    simp only [hc,and_self,↓reduceIte,show rP-1-(rP+nIdx-p-(nIdx+1)) = p by omega,slots]
  refine ⟨w,?_⟩
  simp only [ConLeche.iotaFrame,Nat.add_sub_cancel_left,h1,h2,hml,bind,Option.bind,pure]

private theorem sharedBindVars (ns : Names) (xs vs : List Expr) (ord : OrderedBinders xs) (start : Nat)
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

/-- **The major's closed domain, as the stripped type shows it**: the family's constant applied to
the parameter variables and the index variables. -/
theorem SharedRecursorFrame.majorDomain
    (F : SharedRecursorFrame ΓR b m pre indices motiveDepth majorDepth motiveType majorType rP nIdx p)
    (n : Names) :
    ∃ ds tail, (m.recursor.translate n b.recFormals).type.stripPis (rP + nIdx) = some
      (ds,.forallE (sharedMajorDom b m n rP nIdx) tail) := by
  let ns := declarationNames n b.recFormals
  let xs := pre ++ indices
  let tt := (term ns id (.app (apps (.fvar motiveDepth motiveType) indices) (.fvar majorDepth majorType))).abstract1 majorDepth 0
  have ord : OrderedBinders xs := F.locals_ordered.left
  have len : xs.length = rP + nIdx := by simp [xs,F.preLength,F.indexLength]
  have hP := F.preLength
  have hle := F.paramsLe
  have takeLen : (pre.take b.numParams).length = b.numParams := by
    simp [List.length_take]; omega
  have hCl : term ns id m.recursor.type = closePiAt ns id xs (.forallE (term ns id majorType) tt) := by
    have x := closePiEq (fun _ _ _ _ _ => id) F.shape.typeShape ns id Function.injective_id
    change term ns id m.recursor.type = closePiAt ns id (xs ++ [.fvar majorDepth majorType]) _ at x
    rwa [closePiAt,List.foldr_append] at x
  obtain ⟨ds,t,cut⟩ := closedMajor ns xs ord.locals (term ns id majorType) tt
  have head : term ns id majorType = ConLeche.Expr.mkAppN
      (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
        ((pre.take b.numParams ++ indices).map (term ns id)) := by
    rw [F.majorSpine]
    unfold apps
    rw [RecursorProof.translateApps]
    simp only [term,show (universes b.numUniverses b.large.toNat).map (level ns) = _ from selectedFormals b n]
    rfl
  have ps := sharedBindVars ns xs (pre.take b.numParams) ord 0 (fun j lt => by
    have jP : j < pre.length := by have := List.length_take_le b.numParams pre; omega
    change (pre ++ indices)[0+j]? = _
    rw [Nat.zero_add,List.getElem?_append_left jP,List.getElem?_eq_getElem jP]
    simp [List.getElem_take])
  have ind := sharedBindVars ns xs indices ord rP (fun j lt => by
    change (pre ++ indices)[rP+j]? = _
    rw [List.getElem?_append_right (by rw [F.preLength]; omega),F.preLength,Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem lt])
  have idxs : (indices.map (term ns id)).map (bindLocals (xs.map localDepth)) =
      ConLeche.structPsAt 0 nIdx := by
    rw [ind,F.indexLength,len,ConLeche.structPsAt]
    apply List.map_congr_left
    intro j hj
    have jlt := List.mem_range.mp hj
    congr 1; omega
  change ∃ ds tail, (term ns id m.recursor.type).stripPis _ = _
  rw [hCl,head]
  have final := cut
  rw [head,bindApps,List.map_append,List.map_append,ps,idxs,len,takeLen] at final
  refine ⟨ds,t,?_⟩
  simpa only [sharedMajorDom,List.map_append,Nat.zero_add] using final

/-- **The major's domain among the recursor's closed domains**, syntactically: the family's
constant at the parameter variables `rP + nIdx - 1 - j` and the index variables. -/
theorem SharedRecursorFrame.majorAt
    (F : SharedRecursorFrame ΓR b m pre indices motiveDepth majorDepth motiveType majorType rP nIdx p)
    (n : Names) :
    (closeDoms (declarationNames n b.recFormals) (sharedLocals pre indices majorDepth majorType))[rP + nIdx]? =
      some (sharedMajorDom b m n rP nIdx) := by
  obtain ⟨ds,tail,h⟩ := F.majorDomain n
  have step : (ConLeche.Expr.forallE (sharedMajorDom b m n rP nIdx) tail).stripPis 1 =
      some ([sharedMajorDom b m n rP nIdx],tail) := rfl
  have both := ConLeche.stripPis_append _ h step
  have full := F.typeStrip n
  rw [both] at full
  have eq := (Prod.mk.inj (Option.some.inj full)).1
  have len := ConLeche.Expr.stripPis_length _ h
  rw [← eq,List.getElem?_append_right (by omega),len]
  simp

end Frame

theorem IndexedFrame.resultBody_eq_shared (b : Block) (m : Member) :
    IndexedFrame.resultBody (b := b) m = sharedResultBody b.recPrefix m.numIndices b.numParams := rfl

theorem IndexedFrame.majorDom_eq_shared (b : Block) (m : Member) (n : Names) :
    IndexedFrame.majorDom b m n = sharedMajorDom b m n b.recPrefix m.numIndices := rfl

/-- **The indexed member's frame**: the motive is the prefix's slot `numParams`. -/
theorem IndexedFrame.sharedFrame {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m) (single : b.members = [m]) :
    SharedRecursorFrame (withTypes Γ b roles b.entries) b m o.prefixVars o.indices o.motiveDepth o.majorDepth
      o.motiveType o.majorType b.recPrefix m.numIndices b.numParams where
  shape := o.recursor
  preLength := o.prefixLength single
  indexLength := o.former.indexCount
  paramsLe := by
    have := o.prefixLength single
    simp [IndexedFrame.prefixVars,o.former.paramCount] at this
    omega
  motiveSlot := by rw [← o.former.paramCount]; simp [IndexedFrame.prefixVars,IndexedFrame.motive]
  majorSpine := by
    have : o.prefixVars.take b.numParams = o.params := by
      rw [← o.former.paramCount]; exact List.take_left' rfl
    rw [this]; rfl

/-- **The recursive member's frame**: the motive is the prefix's slot `numParams`. -/
theorem RecursiveFrame.sharedFrame {roles ann Γ b m} (o : RecursiveFrame roles ann Γ b m) (single : b.members = [m]) :
    SharedRecursorFrame (withTypes Γ b roles b.entries) b m o.prefixVars o.indices o.motiveDepth o.majorDepth
      o.motiveType o.majorType b.recPrefix m.numIndices b.numParams where
  shape := o.recursor
  preLength := o.prefixLength single
  indexLength := o.former.indexCount
  paramsLe := by
    have := o.prefixLength single
    simp [RecursiveFrame.prefixVars,o.former.paramCount] at this
    omega
  motiveSlot := by rw [← o.former.paramCount]; simp [RecursiveFrame.prefixVars,RecursiveFrame.motive]
  majorSpine := by
    have : o.prefixVars.take b.numParams = o.params := by
      rw [← o.former.paramCount]; exact List.take_left' rfl
    rw [this]; rfl

/-- **The frame of mutual member `i`**: the motive is the prefix's slot `numParams + i`, and the
prefix is the block's common one. -/
theorem MutualFamily.sharedFrame {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (i : Fin b.members.length) :
    SharedRecursorFrame (withTypes Γ b roles b.entries) b b.members[i] L.prefixVars
      (family.memberLayout i).indices (family.memberLayout i).motiveDepth (family.memberLayout i).majorDepth
      (family.memberLayout i).motiveType
      (apps (recursiveFamily b b.members[i]) (L.params ++ (family.memberLayout i).indices))
      b.recPrefix b.members[i].numIndices (b.numParams + i.val) where
  shape := (family.memberAt i).recursor
  preLength := family.prefixLength
  indexLength := (family.memberAt i).former.indexCount
  paramsLe := by simp [Block.recPrefix]; omega
  motiveSlot := by
    have motive := family.motiveAt i
    have np := family.paramsCount
    have lenpm : (L.params ++ L.motives).length = b.numParams + b.members.length := by
      simp [np,family.motivesCount]
    have lt := i.isLt
    rw [MutualLayout.prefixVars,List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),
      show b.numParams + i.val - L.params.length = i.val by omega]
    exact motive
  majorSpine := by
    have np := family.paramsCount
    have : L.prefixVars.take b.numParams = L.params := by
      rw [MutualLayout.prefixVars,← np,List.append_assoc]; exact List.take_left' rfl
    rw [this]; rfl

end VLean.Core.Families
