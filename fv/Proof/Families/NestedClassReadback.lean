import Proof.Families.NestedK53

set_option autoImplicit false
namespace VLean.Families.NestedClassAgreement
open ConLeche

/-- The two telescopes and minor reading of one class constructor, before
the K.53′ comparison across its selected positivity-table rows. -/
structure CtorInputs (p : BlockShape) (rd : ClassRead)
    (c : Nat) (M : TargetMajor) (ctor : ConstantVal × Nat) where
  datum : NestCtorNf
  minor : Nat
  hypotheses : List (Nat × Nat)
  fields : List Expr
  result : Expr
  kinds : List ClassField
  declared : Expr
  first : (M.nfs.filter (·.ctor == ctor.1.name)).head? = some datum
  slot : classMinorSlot (m := CheckM) rd c ctor.1.name = .ok (minor,hypotheses)
  opens : openPisAtFvars ctor.2 datum.ty (p.nP+p.k) = some (fields,result)
  fieldKinds : classFieldsOf (m := CheckM) p ctor.1.name hypotheses 0 fields = .ok kinds
  specializes : instPisWith M.ds (targetCtorAt M ctor.1) = some declared

def CtorInputs.output {p rd c M ctor} (r : CtorInputs p rd c M ctor) : ClassCtor :=
  ⟨ctor.1,ctor.2,r.kinds,r.declared,r.datum.ty⟩

theorem CtorInputs.check {fe p table rd seeds selected c M ctor}
    (r : CtorInputs p rd c M ctor) (agrees : ClassAgreement fe p rd seeds table)
    (select : classesNfs (m := CheckM) (pureOps .verified) fe.env p
      (p.formers.map (·.type)) table seeds = .ok selected)
    (atClass : selected[c]? = some M) (member : ctor ∈ M.ctors) :
    classCtorOf (m := CheckM) (pureOps .verified) fe.env p (p.formers.map (·.type)) rd selected c ctor
      = .ok r.output := by
  have hM : selected.getD c default = M := by simp [List.getD_eq_getElem?_getD,atClass]
  have h := agrees selected select c M ctor atClass member r.datum r.minor r.hypotheses r.fields r.result
    r.kinds r.first r.slot r.opens r.fieldKinds
  have fieldsAgree := (fieldAgreement_iff_check ctor.1.name 0 r.kinds).mp h
  unfold classCtorOf
  simp only [hM, r.first, r.slot, r.opens, r.fieldKinds, fieldsAgree, r.specializes,
    unwrapOr,bind,Except.bind,pure,Except.pure,CtorInputs.output]

private theorem classCtorsOf_ok {fe : FEnv} {p : BlockShape} {rd : ClassRead} {selected : List TargetMajor}
    {c : Nat} {cs : List (ConstantVal × Nat)}
    (h : ∀ ctor ∈ cs, ∃ out, classCtorOf (m := CheckM) (pureOps .verified) fe.env p
      (p.formers.map (·.type)) rd selected c ctor = .ok out) :
    ∃ out, classCtorsOf (m := CheckM) (pureOps .verified) fe.env p
      (p.formers.map (·.type)) rd selected c cs = .ok out := by
  induction cs with
  | nil => exact ⟨[],rfl⟩
  | cons ctor cs ih =>
    obtain ⟨x,hx⟩ := h ctor (.head _)
    obtain ⟨xs,hxs⟩ := ih (fun ct hm => h ct (.tail _ hm))
    exact ⟨x::xs,by simp [classCtorsOf,hx,hxs,bind,Except.bind,pure,Except.pure]⟩

private theorem classesCtors_ok {fe : FEnv} {p : BlockShape} {rd : ClassRead} {selected ms : List TargetMajor}
    {c : Nat} (h : ∀ i M, ms[i]? = some M → ∃ out, classCtorsOf (m := CheckM) (pureOps .verified)
      fe.env p (p.formers.map (·.type)) rd selected (c+i) M.ctors = .ok out) :
    ∃ out, classesCtors (m := CheckM) (pureOps .verified) fe.env p
      (p.formers.map (·.type)) rd selected c ms = .ok out := by
  induction ms generalizing c with
  | nil => exact ⟨[],rfl⟩
  | cons M ms ih =>
    obtain ⟨xs,hx⟩ := h 0 M rfl
    obtain ⟨xss,hxs⟩ := ih (c := c+1) (fun i M' atM => by
      have eq : c + (i+1) = c+1+i := by omega
      rw [← eq]
      exact h (i+1) M' atM)
    refine ⟨xs::xss,?_⟩
    simp only [Nat.add_zero] at hx
    simp only [classesCtors,hx,hxs,bind,Except.bind]
    rfl

/-- After choosing rows, success of their structural readings and the exact
K.53′ hypothesis suffice for the constructor loop. This does not assume
success of the loop or of the recursor generation that follows it. -/
theorem classesCtors_of_readback {fe p table rd seeds selected}
    (agrees : ClassAgreement fe p rd seeds table)
    (select : classesNfs (m := CheckM) (pureOps .verified) fe.env p
      (p.formers.map (·.type)) table seeds = .ok selected)
    (read : ∀ c M ctor, selected[c]? = some M → ctor ∈ M.ctors → Nonempty (CtorInputs p rd c M ctor)) :
    ∃ out, classesCtors (m := CheckM) (pureOps .verified) fe.env p
      (p.formers.map (·.type)) rd selected 0 selected = .ok out := by
  apply classesCtors_ok
  intro c M atClass
  simp only [Nat.zero_add]
  apply classCtorsOf_ok
  intro ctor mem
  obtain ⟨r⟩ := read c M ctor atClass mem
  exact ⟨r.output,r.check agrees select atClass mem⟩

end VLean.Families.NestedClassAgreement
