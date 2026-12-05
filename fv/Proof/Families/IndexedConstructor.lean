import Spec.Rules.Families.Indexed
import Proof.Families.Constructor

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

/-- Raw constructor information needed by the fixed-point model. The same
constructor is read before and after the canonical parameter opening. -/
structure IndexedOpening (b : Block) (member : Member) (c : Constructor) (G : Context)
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
  clearFields : ∀ a ∈ openedFields, a.nestOcc [n.constant member.former.index] 0 0 = false
  clearIndices : ∀ a ∈ resultIndices, a.nestOcc [n.constant member.former.index] 0 0 = false
  stored : (c.toConstant.translate n (familyFormals b.numUniverses)).type.stripPis (params.length + c.numFields) =
    some (rawBinders,ConLeche.Expr.mkAppN
      (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param))
      (ConLeche.structPsAt c.numFields params.length ++ rawIndices))
  storedIndexCount : rawIndices.length = member.numIndices
  frame : FieldOpeningAt (declarationNames n b.recFormals) depths params fields fieldDomains openedType
  fieldSorts : ∀ a ∈ fieldDomains, ∃ l, HasSort G a l ∧ (Zero result ∨ Leq l result)

theorem IndexedConstructor.opening {b : Block} {m : Member} {c : Constructor} {ΓF ΓR : Context}
    {params other : List Expr} {motive minor : Expr} {result : Level} {erased : Bool}
    {annotations : Nat → Option Nat}
    (h : IndexedConstructor annotations ΓF ΓR b m c params (params ++ other) motive minor result erased)
    (ordered : OrderedBinders (params ++ other)) (n : Names) (inj : Function.Injective n.constant)
    (closed : Closed b.numUniverses c.type) : Nonempty (IndexedOpening b m c ΓF params result n) := by
  let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
  let ns := declarationNames n b.recFormals
  let us := (familyFormals b.numUniverses).map ConLeche.Level.param
  obtain ⟨shifted,fs,pd,fd,ix,_,_,sorts,⟨sub,opened,lp,lf,li,following,absent,clearIx⟩,⟨ls,fields,_⟩,_⟩ := h.shape
  have fv : T.hasFvar = false := by
    have noVar (e : Expr) (h : e.fvb = 0) : (term (declarationNames n (familyFormals b.numUniverses)) id e).hasFvar = false := by
      induction e <;> simp_all [Expr.fvb,term,ConLeche.Expr.hasFvar]
    exact noVar _ closed.1
  have bv : T.looseBVarsBounded 0 = true := by
    apply ConLeche.Expr.looseBVarsBounded_iff.mpr
    change (term _ _ _).bvarBound ≤ 0
    rw [boundedTerm,closed.2.1]
    exact Nat.le_refl _
  obtain ⟨B,raw,rawIndices,hp,hr,len,clear,clearIndices,i,injI,frame⟩ := indexedOpening ns params fs pd fd ix
    (orderedFields ordered following) lp.symm T fv (n.constant m.former.index) us [n.constant m.former.index] (by
      intro index _
      obtain ⟨op,dom⟩ := opened.constructorTelescope ns index
      have tr : term ns index shifted = T := translatedShift b n index sub
      rw [tr] at op dom
      rw [apps,RecursorProof.translateApps] at op
      simp only [term] at op
      change _ = some (ConLeche.Expr.mkAppN (.const _ ((universes _ _).map (level (declarationNames n b.recFormals)))) _) at op
      rw [selectedFormals] at op
      refine ⟨op,dom,?_,?_⟩
      · intro a ha
        exact occurrenceAtRoot ns inj index (absent a (List.mem_append_right _ ha))
      · intro a ha
        exact occurrenceAtRoot ns inj index (clearIx a ha))
  rw [lf] at hr
  obtain ⟨bs,indices,stored,lenStored⟩ := storedIndexedSpine _ _ _ _ fv bv hp hr
  refine ⟨⟨fs,fd,B,raw,rawIndices,bs,indices,i,injI,lf,len.trans li,hp,hr,clear,
    clearIndices,stored,lenStored.trans (len.trans li),frame,?_⟩⟩
  intro a ha
  obtain ⟨k,hk⟩ := List.getElem?_of_mem ha
  have lt : k < sorts.length := ls ▸ (List.getElem?_eq_some_iff.mp hk).1
  exact ⟨sorts[k],fields k _ _ hk (List.getElem?_eq_getElem lt)⟩

end VLean.Core.Families
