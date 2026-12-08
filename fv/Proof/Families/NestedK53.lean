import Proof.Families.NestedClassAgreement
import ConLeche.Verify.Inductives.GenK53Rename
import ConLeche.Verify.Inductives.GenRecRun

set_option autoImplicit false
namespace VLean.Families.NestedClassAgreement
open ConLeche

/-- K.53′ at one recursive field, over the entries selected for this class.
No agreement is requested of a row outside `rows`, even if it has the same
source constructor. The positive key check is at the callee's class. -/
def NodeAgreement (env : Env) (p : BlockShape) (formers : List Expr)
    (target : TargetMajor) (tele fvs : List Expr) (datum : Expr) (index : Nat)
    (rows : List NestCtorNf) : Prop :=
  ∀ row ∈ rows, ∃ field tele' leaf ind us' us,
    ((targetPiDomsWith fvs row.ty).getD [])[index]? = some field ∧
    field.stripPis tele.length = some (tele',leaf) ∧
    leaf.getAppFn = .const ind us' ∧ datum.getAppFn = .const ind us ∧
    shapeOf target.nPc tele' ind leaf = shapeOf target.nPc tele ind datum ∧
    (Expr.mkAppN (.const ind us') (leaf.getAppArgs.take target.nPc)).nestOcc p.memberNames 0 0 = true ∧
    targetClassMatch (m := CheckM) (pureOps .verified) env p formers
      target.pfvs target.lvls target.ds us' (leaf.getAppArgs.take target.nPc) = .ok true

theorem NodeAgreement.check {env p formers target tele fvs datum index rows}
    (h : NodeAgreement env p formers target tele fvs datum index rows) (ctor : Name) :
    classNodesAgree (m := CheckM) (pureOps .verified) env p formers
      target tele datum fvs index ctor rows = .ok () := by
  apply nodes_of_positive_fields
  intro row mem
  obtain ⟨field,_,_,_,_,_,atField,split,head,dh,shape,occ,key⟩ := h row mem
  exact ⟨field,atField,target_of_fieldShape split head dh shape occ key⟩

private theorem checkedFields {env p formers target tele fvs datum index ctor}
    {rows : List NestCtorNf}
    (h : classNodesAgree (m := CheckM) (pureOps .verified) env p formers
      target tele datum fvs index ctor rows = .ok ()) :
    ∀ row ∈ rows, ∃ f, ((targetPiDomsWith fvs row.ty).getD [])[index]? = some f ∧
      targetK53 (m := CheckM) (pureOps .verified) env p formers target tele datum f = .ok true := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    unfold classNodesAgree at h
    split at h
    · rename_i f atField
      obtain ⟨ok,hkey,hrest⟩ := exceptBind_ok h
      cases ok
      · simp [throw,throwThe,MonadExceptOf.throw,bind,Except.bind] at hrest
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨f,atField,hkey⟩
        · exact ih hrest w hw
    · simp [throw,throwThe,MonadExceptOf.throw] at h

theorem NodeAgreement.of_check {env p formers target tele fvs datum index ctor rows}
    (h : classNodesAgree (m := CheckM) (pureOps .verified) env p formers
      target tele datum fvs index ctor rows = .ok ()) :
    NodeAgreement env p formers target tele fvs datum index rows := by
  intro row mem
  obtain ⟨f,atField,hf⟩ := checkedFields h row mem
  obtain ⟨tele',leaf,ind,us',us,split,doms,head,dh,arity,indices,occ,key⟩ := targetK53_true hf
  exact ⟨f,tele',leaf,ind,us',us,atField,split,head,dh,
    by simp [shapeOf,arity,doms,indices],occ,key⟩

/-- Exact recursive-field obligations of a class constructor's datum. Its
field kinds have already been read from the minor. Ordinary fields have no
K.53′ comparison. A malformed recursive datum is not silently discarded. -/
def FieldAgreement (env : Env) (p : BlockShape) (formers : List Expr)
    (classes : List TargetMajor) (fvs : List Expr) (rows : List NestCtorNf) :
    Nat → List ClassField → Prop
  | _, [] => True
  | i, .ordinary :: rest => FieldAgreement env p formers classes fvs rows (i+1) rest
  | i, .recursive t arity :: rest =>
    (∃ tele datum, (fvs.getD i default).fvarTypeD.stripPis arity = some (tele,datum) ∧
      classLeafAt (classes.getD t default) datum = true ∧
      NodeAgreement env p formers (classes.getD t default) tele fvs datum i rows) ∧
    FieldAgreement env p formers classes fvs rows (i+1) rest

theorem fieldAgreement_iff_check {env p formers classes fvs rows} (ctor : Name)
    (i : Nat) (kinds : List ClassField) : FieldAgreement env p formers classes fvs rows i kinds ↔
    classFieldsAgree (m := CheckM) (pureOps .verified) env p formers classes fvs ctor rows i kinds = .ok () := by
  induction kinds generalizing i with
  | nil => simp [FieldAgreement,classFieldsAgree,pure,Except.pure]
  | cons k ks ih =>
    cases k with
    | ordinary => exact ih (i+1)
    | recursive t arity =>
      constructor
      · rintro ⟨⟨tele,datum,split,head,agreement⟩,rest⟩
        have checked := agreement.check ctor
        have tail := (ih (i+1)).mp rest
        simp only [classFieldsAgree,unwrapOr,split,head,checked,tail,bind,Except.bind,pure,Except.pure,ite_true]
      · intro h
        unfold classFieldsAgree at h
        obtain ⟨⟨tele,datum⟩,split,h⟩ := exceptBind_ok h
        simp only at h
        by_cases leaf : classLeafAt (classes.getD t default) datum = true
        · simp only [leaf,ite_true] at h
          obtain ⟨u,nodes,tail⟩ := exceptBind_ok h
          cases u
          exact ⟨⟨tele,datum,unwrapOr_ok split,leaf,NodeAgreement.of_check nodes⟩,(ih _).mpr tail⟩
        · simp only [leaf,Bool.false_eq_true,ite_false,throw,throwThe,MonadExceptOf.throw,bind,Except.bind] at h
          exact nomatch h

/-- The K.53′ hypothesis for the recursor stage. It concerns exactly the
table entries selected by `classesNfs`, the first such entry for each
constructor, and the kinds read from its minor. It supplies neither
success of those reads nor any other stage of public installation. -/
def ClassAgreement (fe : FEnv) (p : BlockShape) (rd : ClassRead)
    (seeds : List TargetMajor) (table : List NestCtorNf) : Prop :=
  let formers := p.formers.map (·.type)
  ∀ classes, classesNfs (m := CheckM) (pureOps .verified) fe.env p formers table seeds = .ok classes →
    ∀ (c : Nat) M ctor, classes[c]? = some M → ctor ∈ M.ctors →
      let rows := M.nfs.filter (·.ctor == ctor.1.name)
      ∀ datum s ihs fvs result kinds, rows.head? = some datum →
        classMinorSlot (m := CheckM) rd c ctor.1.name = .ok (s,ihs) →
        openPisAtFvars ctor.2 datum.ty (p.nP+p.k) = some (fvs,result) →
        classFieldsOf (m := CheckM) p ctor.1.name ihs 0 fvs = .ok kinds →
        FieldAgreement fe.env p formers classes fvs rows 0 kinds

/-- The selected constructors supply precisely the K.53′ comparisons. In
particular this does not use pin checks, type or rule generation, or a run of
the entire recursor stage. -/
theorem classAgreement_of_ctors {fe p table rd seeds selected ctors}
    (select : classesNfs (m := CheckM) (pureOps .verified) fe.env p
      (p.formers.map (·.type)) table seeds = .ok selected)
    (checked : classesCtors (m := CheckM) (pureOps .verified) fe.env p
      (p.formers.map (·.type)) rd selected 0 selected = .ok ctors) :
    ClassAgreement fe p rd seeds table := by
  intro classes selection c M ctor atClass mem rows₀ datum s ihs fvs result kinds first slot opened fields
  have eq := Except.ok.inj (selection.symm.trans select)
  subst classes
  obtain ⟨xs,_,stage⟩ := (classesCtors_run checked).2 c M atClass
  simp only [Nat.zero_add] at stage
  obtain ⟨j,hj⟩ := List.getElem?_of_mem mem
  obtain ⟨x,_,⟨read⟩⟩ := (classCtorsOf_run stage).2 j ctor hj
  have get : selected.getD c default = M := by simp [List.getD_eq_getElem?_getD,atClass]
  have rows := read.hE
  rw [get] at rows
  change (M.nfs.filter (·.ctor == ctor.1.name)).head? = some datum at first
  rw [← rows] at first
  have dat := Option.some.inj (first.symm.trans read.he0)
  subst datum
  have minor := Prod.mk.inj (Except.ok.inj (slot.symm.trans read.hslot))
  have hihs := minor.2
  subst ihs
  have fieldsEq := Prod.mk.inj (Option.some.inj (opened.symm.trans read.hopen))
  have hfvs := fieldsEq.1
  subst fvs
  have kindsEq := Except.ok.inj (fields.symm.trans read.hkinds)
  subst kinds
  change FieldAgreement fe.env p _ selected _ (M.nfs.filter (·.ctor == ctor.1.name)) 0 x.kinds
  rw [← rows]
  exact (fieldAgreement_iff_check ctor.1.name 0 x.kinds).mpr read.hna

/-- A successful recursor stage is a source of K.53′ evidence on a
concrete block. It is not a premise of the class agreement definition. -/
theorem classAgreement_of_recStage {fe p nested params table rd seeds block out}
    (h : genRecCheck (m := CheckM) (pureOps .verified) fe p nested params table rd seeds block = .ok out) :
    ClassAgreement fe p rd seeds table := by
  obtain ⟨run⟩ := genRecCheck_run h
  exact classAgreement_of_ctors run.hMs run.hctors

end VLean.Families.NestedClassAgreement
