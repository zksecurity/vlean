import Spec.Rules.Families.Mutual
import Proof.Families.RecursiveOpening
import Proof.Families.MutualConstructorFields

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

/-- The translated names of every member former, in member order. -/
def blockFormerNames (b : Block) (n : Names) : List ConLeche.Name :=
  b.members.map fun m => n.constant m.former.index

theorem memberNames_blockHeads (b : Block) (n : Names) :
    memberNames n (blockHeads b) = blockFormerNames b n := by
  simp only [memberNames,blockHeads,blockFormerNames,List.filterMap_map]
  induction b.members with
  | nil => rfl
  | cons x xs ih => simp [recursiveFamily,ih]

/-- Raw information about a mutual constructor of member `i`, read from the
actual layout `cl` of its certificate. The stored type ends in the
constructor's own former; its result indices avoid every member former. -/
structure MutualOpening (b : Block) (L : MutualLayout) (i : Nat) (member : Member) (c : Constructor)
    (cl : MutualConstructorLayout) (G : Context) (n : Names) where
  memberAt : b.members[i]? = some member
  openedType : ConLeche.Expr
  openedFields : List ConLeche.Expr
  resultIndices : List ConLeche.Expr
  rawBinders : List ConLeche.Expr
  rawIndices : List ConLeche.Expr
  depths : Nat → Nat
  injective : Function.Injective depths
  fieldCount : cl.fields.length = c.numFields
  indexCount : resultIndices.length = member.numIndices
  opens : ConLeche.instPisWith (ConLeche.nestPhs L.params.length)
    (c.toConstant.translate n (familyFormals b.numUniverses)).type = some openedType
  head : openedType.stripPis c.numFields = some (openedFields,
    ConLeche.Expr.mkAppN (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param))
      (ConLeche.nestPhs L.params.length ++ resultIndices))
  clearIndices : ∀ a ∈ resultIndices, a.nestOcc (blockFormerNames b n) 0 0 = false
  stored : (c.toConstant.translate n (familyFormals b.numUniverses)).type.stripPis (L.params.length + c.numFields) =
    some (rawBinders,ConLeche.Expr.mkAppN
      (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param))
      (ConLeche.structPsAt c.numFields L.params.length ++ rawIndices))
  storedIndexCount : rawIndices.length = member.numIndices
  frame : FieldOpeningAt (declarationNames n b.recFormals) depths L.params cl.fields cl.domains openedType
  fieldSorts : ∀ a ∈ cl.domains, ∃ l, HasSort G a l ∧ (Zero L.blockLevel ∨ Leq l L.blockLevel)
  uniform : ∀ a ∈ cl.domains, Uniform a (blockHeads b) L.params (universes b.numUniverses b.large.toNat)
  separated : RecursiveSeparation cl.fields cl.walked cl.recursiveFields cl.resultIndices
  annotation : Nat → Option Nat
  paramDomainCount : cl.paramDomains.length = L.params.length
  shift : LInst c.type (universes b.numUniverses b.large.toNat) cl.shifted
  rawTelescope : Opens annotation G true L.params.length cl.shifted (L.params ++ cl.fields)
    (cl.paramDomains ++ cl.domains) (apps (recursiveFamily b member) (L.params ++ cl.resultIndices))
  folded : MutualFields annotation G b L.params L.prefixVars L.motives
    (max (arrayFvb cl.fields) (arrayFvb L.prefixVars))
    cl.fields cl.domains cl.hyps cl.calls cl.walked cl.recursiveFields cl.recursive

theorem MutualFieldsWith.uniformDomains {ann Γ b params prefixVars motives depth fields domains hyps calls walked recursiveFields bit}
    (fold : MutualFields ann Γ b params prefixVars motives depth fields domains hyps calls walked recursiveFields bit) :
    ∀ a ∈ domains, Uniform a (blockHeads b) params (universes b.numUniverses b.large.toNat) := by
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
    rename_i view _ _ _ _ _ _ ih
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact ih _ h
    · obtain rfl := List.mem_singleton.mp h
      exact view.uniform

theorem MutualLayout.prefixVars_eq (L : MutualLayout) :
    L.prefixVars = L.params ++ (L.motives ++ L.minors) := List.append_assoc ..

theorem MutualOpening.parameterDepthBound {b L i member c cl G n} (_ : MutualOpening b L i member c cl G n) :
    arrayFvb L.params ≤ max (arrayFvb cl.fields) (arrayFvb L.prefixVars) := by
  have pre (params other : List Expr) : arrayFvb params ≤ arrayFvb (params ++ other) := by
    induction params with
    | nil => exact Nat.zero_le _
    | cons a params ih =>
      change max a.fvb (arrayFvb params) ≤ max a.fvb (arrayFvb (params ++ other))
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,Nat.le_trans ih (Nat.le_max_right _ _)⟩
  rw [L.prefixVars_eq]
  exact Nat.le_trans (pre L.params (L.motives ++ L.minors)) (Nat.le_max_right _ _)

/-- The readout keeps the actual minor and rule equation of the same certificate. -/
structure MutualConstructorReadout (ann : Nat → Option Nat) (ΓF ΓR : Context)
    (b : Block) (L : MutualLayout) (i : Nat) (member : Member) (motive : Expr) (c : Constructor)
    (cl : MutualConstructorLayout) (n : Names)
    extends MutualOpening b L i member c cl ΓF n where
  annotationAt : annotation = ann
  order : LocalsAfter (L.params ++ cl.fields) 0
  fieldOrder : LocalsAfter cl.fields (arrayFvb L.prefixVars)
  minorShape : RecursiveMinor cl.fields L.prefixVars cl.resultIndices cl.hyps cl.calls motive cl.minor
    (apps (.const c.index (universes b.numUniverses b.large.toNat)) (L.params ++ cl.fields))
    cl.minorDepth cl.minorType c.rhs
  equation : IndexedEquation ΓR (b.numUniverses+b.large.toNat) L.prefixVars cl.fields cl.resultIndices
    (recursorHead b member) (apps (.const c.index (universes b.numUniverses b.large.toNat)) (L.params ++ cl.fields)) c.rhs

theorem MutualConstructor.openingReadout {ann : Nat → Option Nat} {ΓF ΓR : Context}
    {b : Block} {L : MutualLayout} {m : Member} {motive : Expr} {c : Constructor} {cl : MutualConstructorLayout}
    (h : MutualConstructor ann ΓF ΓR b L m motive c cl) (i : Nat) (memberAt : b.members[i]? = some m)
    (ordered : OrderedBinders L.prefixVars) (n : Names) (inj : Function.Injective n.constant)
    (closed : Closed b.numUniverses c.type) :
    Nonempty (MutualConstructorReadout ann ΓF ΓR b L i m motive c cl n) := by
  let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
  let ns := declarationNames n b.recFormals
  let us := (familyFormals b.numUniverses).map ConLeche.Level.param
  have op := h.opening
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
  have names : memberNames ns (blockHeads b) = blockFormerNames b n := memberNames_blockHeads b ns
  obtain ⟨B,raw,rawIndices,hp,hr,len,_,clearIndices,d,injD,frame⟩ := indexedOpeningWith ns L.params cl.fields
    cl.paramDomains cl.domains cl.resultIndices
    (orderedFields (other := L.motives ++ L.minors) (L.prefixVars_eq ▸ ordered)
      (L.prefixVars_eq ▸ op.fieldOrder)) op.paramCount.symm T fv
    (n.constant m.former.index) us [] (blockFormerNames b n) (by
      intro index _
      obtain ⟨tele,dom⟩ := op.telescope.constructorTelescope ns index
      have tr : term ns index cl.shifted = T := translatedShift b n index op.shift
      rw [tr] at tele dom
      rw [recursiveFamily,apps,RecursorProof.translateApps] at tele
      simp only [term] at tele
      change _ = some (ConLeche.Expr.mkAppN (.const _ ((universes _ _).map (level (declarationNames n b.recFormals)))) _) at tele
      rw [selectedFormals] at tele
      refine ⟨tele,dom,fun a _ => noMembers _,fun a ha => ?_⟩
      rw [← names]
      exact occurrenceAtRoot ns inj index (op.independentIndices a ha))
  rw [op.fieldCount] at hr
  obtain ⟨bs,indices,stored,lenStored⟩ := storedIndexedSpine _ _ _ _ fv bv hp hr
  let parent : MutualOpening b L i m c cl ΓF n := by
    refine ⟨memberAt,B,raw,rawIndices,bs,indices,d,injD,op.fieldCount,len.trans op.indexCount,hp,hr,clearIndices,
      stored,lenStored.trans (len.trans op.indexCount),frame,h.sorts.domainSorts,h.fold.uniformDomains,
      h.separation,ann,op.paramCount,op.shift,op.telescope,h.fold⟩
  exact ⟨⟨parent,rfl,op.order,op.fieldOrder,h.minor,h.equation⟩⟩

theorem MutualConstructor.mutualOpening {ann : Nat → Option Nat} {ΓF ΓR : Context}
    {b : Block} {L : MutualLayout} {m : Member} {motive : Expr} {c : Constructor} {cl : MutualConstructorLayout}
    (h : MutualConstructor ann ΓF ΓR b L m motive c cl) (i : Nat) (memberAt : b.members[i]? = some m)
    (ordered : OrderedBinders L.prefixVars) (n : Names) (inj : Function.Injective n.constant)
    (closed : Closed b.numUniverses c.type) : Nonempty (MutualOpening b L i m c cl ΓF n) := by
  obtain ⟨readout⟩ := h.openingReadout i memberAt ordered n inj closed
  exact ⟨readout.toMutualOpening⟩

end VLean.Core.Families
