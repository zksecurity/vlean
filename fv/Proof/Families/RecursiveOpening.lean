import Spec.Rules.Families.Recursive
import Proof.Families.Constructor
import Proof.Families.UniformCrest

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

/-- Raw constructor information needed by the fixed-point model. The same
constructor is read before and after the canonical parameter opening. -/
structure RecursiveOpening (b : Block) (member : Member) (c : Constructor) (G : Context)
    (params : List Expr) (result : Level) (n : Names) where
  fields : List Expr
  fieldDomains : List Expr
  openedType : ConLeche.Expr
  openedFields : List ConLeche.Expr
  resultIndices : List ConLeche.Expr
  rawBinders : List ConLeche.Expr
  rawIndices : List ConLeche.Expr
  depths : Nat → Nat
  injective : Function.Injective depths
  fieldCount : fields.length = c.numFields
  indexCount : resultIndices.length = member.numIndices
  opens : ConLeche.instPisWith (ConLeche.nestPhs params.length)
    (c.toConstant.translate n (familyFormals b.numUniverses)).type = some openedType
  head : openedType.stripPis c.numFields = some (openedFields,
    ConLeche.Expr.mkAppN (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param))
      (ConLeche.nestPhs params.length ++ resultIndices))
  clearIndices : ∀ a ∈ resultIndices, a.nestOcc [n.constant member.former.index] 0 0 = false
  stored : (c.toConstant.translate n (familyFormals b.numUniverses)).type.stripPis (params.length + c.numFields) =
    some (rawBinders,ConLeche.Expr.mkAppN
      (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param))
      (ConLeche.structPsAt c.numFields params.length ++ rawIndices))
  storedIndexCount : rawIndices.length = member.numIndices
  frame : FieldOpeningAt (declarationNames n b.recFormals) depths params fields fieldDomains openedType
  fieldSorts : ∀ a ∈ fieldDomains, ∃ l, HasSort G a l ∧ (Zero result ∨ Leq l result)
  uniform : ∀ a ∈ fieldDomains, Uniform a [recursiveFamily b member] params (universes b.numUniverses b.large.toNat)
  walkedDomains : List Expr
  recursiveFields : List Expr
  resultExprs : List Expr
  separated : RecursiveSeparation fields walkedDomains recursiveFields resultExprs
  annotation : Nat → Option Nat
  shifted : Expr
  paramDomains : List Expr
  paramDomainCount : paramDomains.length = params.length
  shift : LInst c.type (universes b.numUniverses b.large.toNat) shifted
  rawTelescope : Opens annotation G true params.length shifted (params ++ fields)
    (paramDomains ++ fieldDomains) (apps (recursiveFamily b member) (params ++ resultExprs))
  minimumDepth : Nat
  parameterDepthBound : arrayFvb params ≤ minimumDepth
  walkedCertificate : ∃ motive recApp hyps calls bit,
    RecursiveFields annotation G b member params minimumDepth motive recApp fields fieldDomains hyps calls walkedDomains recursiveFields bit



theorem RecursiveFields.uniformDomains {ann Γ b m params depth motive recApp fields domains hyps calls walked recursiveFields bit}
    (fold : RecursiveFields ann Γ b m params depth motive recApp fields domains hyps calls walked recursiveFields bit) :
    ∀ a ∈ domains, Uniform a [recursiveFamily b m] params (universes b.numUniverses b.large.toNat) := by
  induction fold with
  | nil => simp
  | plain =>
    rename_i absent ih
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact ih _ h
    · obtain rfl := List.mem_singleton.mp h
      exact .uniform_plain _ _ _ _ absent
  | erased =>
    rename_i view absent ih
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact ih _ h
    · obtain rfl := List.mem_singleton.mp h
      exact view.uniform
  | recursive =>
    rename_i view target app hyp recur ih
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact ih _ h
    · obtain rfl := List.mem_singleton.mp h
      exact view.uniform

private theorem prefixFvb (params other : List Expr) : arrayFvb params ≤ arrayFvb (params ++ other) := by
  induction params with
  | nil => exact Nat.zero_le _
  | cons a params ih =>
    change max a.fvb (arrayFvb params) ≤ max a.fvb (arrayFvb (params ++ other))
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,Nat.le_trans ih (Nat.le_max_right _ _)⟩

/-- The recursor readout keeps the actual hypotheses, calls, minor and
rule equation from the same constructor certificate as its opening. -/
structure RecursiveConstructorReadout (ann : Nat → Option Nat) (ΓF ΓR : Context)
    (b : Block) (member : Member) (ctor : Constructor) (params prefixVars : List Expr)
    (motive minor : Expr) (blockLevel : Level) (recursive : Bool) (names : Names)
    extends RecursiveOpening b member ctor ΓF params blockLevel names where
  annotationAt : annotation = ann
  minimumExact : minimumDepth = max (arrayFvb fields) (arrayFvb prefixVars)
  order : LocalsAfter (params ++ fields) 0
  fieldOrder : LocalsAfter fields (arrayFvb prefixVars)
  hypotheses : List Expr
  calls : List Expr
  minorDepth : Nat
  minorType : Expr
  folded : RecursiveFields ann ΓF b member params minimumDepth motive
    (apps (.const member.recursor.index (universes (b.numUniverses+b.large.toNat) 0)) prefixVars)
    fields fieldDomains hypotheses calls walkedDomains recursiveFields recursive
  minorShape : RecursiveMinor fields prefixVars resultExprs hypotheses calls motive minor
    (apps (.const ctor.index (universes b.numUniverses b.large.toNat)) (params ++ fields))
    minorDepth minorType ctor.rhs
  equation : IndexedEquation ΓR (b.numUniverses+b.large.toNat) prefixVars fields resultExprs
    (.const member.recursor.index (universes (b.numUniverses+b.large.toNat) 0))
    (apps (.const ctor.index (universes b.numUniverses b.large.toNat)) (params ++ fields)) ctor.rhs

theorem RecursiveConstructor.openingReadout {b : Block} {m : Member} {c : Constructor} {ΓF ΓR : Context}
    {params other : List Expr} {motive minor : Expr} {result : Level} {erased recursive : Bool}
    {annotations : Nat → Option Nat}
    (h : RecursiveConstructor annotations ΓF ΓR b m c params (params ++ other) motive minor result erased recursive)
    (ordered : OrderedBinders (params ++ other)) (n : Names) (inj : Function.Injective n.constant)
    (closed : Closed b.numUniverses c.type) : Nonempty (RecursiveConstructorReadout annotations ΓF ΓR b m c params (params ++ other) motive minor result recursive n) := by
  let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
  let ns := declarationNames n b.recFormals
  let us := (familyFormals b.numUniverses).map ConLeche.Level.param
  obtain ⟨shifted,fs,pd,fd,ix,hyps,calls,walked,recurFields,minorDepth,minorType,sorts,op,⟨ls,fields,_⟩,fold,separation,minorShape,equation⟩ := h.shape
  obtain ⟨sub,opened,lp,lf,li,order,following,absent,clearIx⟩ := op
  have fv : T.hasFvar = false := by
    have noVar (e : Expr) (h : e.fvb = 0) : (term (declarationNames n (familyFormals b.numUniverses)) id e).hasFvar = false := by
      induction e <;> simp_all [Expr.fvb,term,ConLeche.Expr.hasFvar]
    exact noVar _ closed.1
  have bv : T.looseBVarsBounded 0 = true := by
    apply ConLeche.Expr.looseBVarsBounded_iff.mpr
    change (term _ _ _).bvarBound ≤ 0
    rw [boundedTerm,closed.2.1]
    exact Nat.le_refl _
  have noMembers (e : ConLeche.Expr) : e.nestOcc [] 0 0 = false := by
    induction e <;> simp_all [ConLeche.Expr.nestOcc]
  obtain ⟨B,raw,rawIndices,hp,hr,len,_,clearIndices,i,injI,frame⟩ := indexedOpeningWith ns params fs pd fd ix
    (orderedFields ordered following) lp.symm T fv (n.constant m.former.index) us [] [n.constant m.former.index] (by
      intro index _
      obtain ⟨op,dom⟩ := opened.constructorTelescope ns index
      have tr : term ns index shifted = T := translatedShift b n index sub
      rw [tr] at op dom
      rw [recursiveFamily,apps,RecursorProof.translateApps] at op
      simp only [term] at op
      change _ = some (ConLeche.Expr.mkAppN (.const _ ((universes _ _).map (level (declarationNames n b.recFormals)))) _) at op
      rw [selectedFormals] at op
      exact ⟨op,dom,fun a _ => noMembers _,fun a ha => occurrenceAtRoot ns inj index (clearIx a ha)⟩)
  rw [lf] at hr
  obtain ⟨bs,indices,stored,lenStored⟩ := storedIndexedSpine _ _ _ _ fv bv hp hr
  let parent : RecursiveOpening b m c ΓF params result n := by
    refine ⟨fs,fd,B,raw,rawIndices,bs,indices,i,injI,lf,len.trans li,hp,hr,clearIndices,stored,lenStored.trans (len.trans li),frame,?_,fold.uniformDomains,walked,recurFields,ix,separation,annotations,shifted,pd,lp,sub,opened,max (arrayFvb fs) (arrayFvb (params ++ other)),
      Nat.le_trans (prefixFvb params other) (Nat.le_max_right _ _),⟨_,_,hyps,calls,_,fold⟩⟩
    intro a ha
    obtain ⟨k,hk⟩ := List.getElem?_of_mem ha
    have lt : k < sorts.length := ls ▸ (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨sorts[k],fields k _ _ hk (List.getElem?_eq_getElem lt)⟩
  exact ⟨⟨parent,rfl,rfl,order,following,hyps,calls,minorDepth,minorType,fold,minorShape,equation⟩⟩

theorem RecursiveConstructor.opening {b : Block} {m : Member} {c : Constructor} {ΓF ΓR : Context}
    {params other : List Expr} {motive minor : Expr} {result : Level} {erased recursive : Bool}
    {annotations : Nat → Option Nat}
    (h : RecursiveConstructor annotations ΓF ΓR b m c params (params ++ other) motive minor result erased recursive)
    (ordered : OrderedBinders (params ++ other)) (n : Names) (inj : Function.Injective n.constant)
    (closed : Closed b.numUniverses c.type) : Nonempty (RecursiveOpening b m c ΓF params result n) := by
  obtain ⟨readout⟩ := h.openingReadout ordered n inj closed
  exact ⟨readout.toRecursiveOpening⟩

end VLean.Core.Families
