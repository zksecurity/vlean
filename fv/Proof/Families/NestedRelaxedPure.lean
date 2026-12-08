import Spec.Rules.Families.NestedPublicRelaxedCertificate
import ConLeche.Kernel.Inductives.BlockRec

/-!
# The relaxed certificate's pure fields over a witness, decided

The fields of `RelaxedCertificate` that read no stage: the formers' sort, parameters and opening, the
class scopes and counts, the nested class, the large-elimination allowance, the generator's slot,
kind and count readings, the stream records' shapes, fire and rule binders. Boolean deciders with
soundness to each field's exact statement; no checker operation is evaluated.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRelaxedPure
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Families.Nested.PublicCheck

section Fields
variable (p : PublicBlock) (w : RelaxedWitness)

def formersSortB : Bool :=
  (shape p w.sort).members.all fun m =>
    match m.cvT.type.stripPis ((shape p w.sort).nP + m.nIdx) with
    | some (_, .sort s) => s == w.sort
    | _ => false

theorem formersSortB_sound (h : formersSortB p w = true) :
    ∀ m ∈ (shape p w.sort).members, ∃ ds,
      m.cvT.type.stripPis ((shape p w.sort).nP + m.nIdx) = some (ds, .sort w.sort) := by
  intro m hm
  have := List.all_eq_true.mp h m hm
  cases hs : m.cvT.type.stripPis ((shape p w.sort).nP + m.nIdx) with
  | none => simp [hs] at this
  | some q =>
    obtain ⟨ds, r⟩ := q
    cases r <;> simp only [hs] at this <;> try (simp at this; done)
    case sort s => exact ⟨ds, by simp only [beq_iff_eq] at this; rw [this]⟩

def parametersB : Bool := w.params.length == (shape p w.sort).nP

def openedB : Bool :=
  (shape p w.sort).members.all fun m =>
    match ConLeche.openPisAtFvars (shape p w.sort).nP m.cvT.type 0 with
    | some (ps, _) => ps == w.params
    | none => false

theorem openedB_sound (h : openedB p w = true) :
    ∀ m ∈ (shape p w.sort).members, ∃ body,
      ConLeche.openPisAtFvars (shape p w.sort).nP m.cvT.type 0 = some (w.params, body) := by
  intro m hm
  have := List.all_eq_true.mp h m hm
  cases ho : ConLeche.openPisAtFvars (shape p w.sort).nP m.cvT.type 0 with
  | none => simp [ho] at this
  | some q =>
    obtain ⟨ps, body⟩ := q
    simp only [ho, beq_iff_eq] at this
    exact ⟨body, by rw [this]⟩

def classScopesB : Bool :=
  w.read.classes.all fun key => (ConLeche.classKeyCanon w.params key).ds.all
    (fun x => x.bvarB == 0 && x.fvarB ≤ (shape p w.sort).nP)

def classCountB : Bool := w.read.classes.length == w.classes.length

def memberClassesB : Bool :=
  (List.range (shape p w.sort).k).all (fun t => (w.classes.filter (·.member == some t)).length == 1)

def nestedClassB : Bool := (shape p w.sort).recs.any (fun rc => !(rc.tgt < (shape p w.sort).k))

def largeAllowedB : Bool :=
  (shape p w.sort).large == false || ConLeche.blockLargeElimAllowed (shape p w.sort) true

theorem largeAllowedB_sound (h : largeAllowedB p w = true) :
    (shape p w.sort).large = false ∨ ConLeche.blockLargeElimAllowed (shape p w.sort) true = true := by
  simpa [largeAllowedB] using h

def slotsB : Bool :=
  (List.range w.gen.ctors.length).all fun c => (w.gen.ctors.getD c []).all fun x =>
    match ConLeche.classMinorSlot (m := ConLeche.CheckM) w.read c x.cv.name with
    | .ok _ => true
    | .error _ => false

theorem slotsB_sound (h : slotsB w = true) :
    ∀ (c : Nat) (x : ConLeche.ClassCtor), x ∈ w.gen.ctors.getD c [] →
      ∃ s ihs, ConLeche.classMinorSlot (m := ConLeche.CheckM) w.read c x.cv.name = .ok (s, ihs) := by
  intro c x hx
  have hc : c < w.gen.ctors.length := by
    refine Nat.lt_of_not_le fun hge => ?_
    have : w.gen.ctors.getD c [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
    rw [this] at hx; exact absurd hx (by simp)
  have := List.all_eq_true.mp (List.all_eq_true.mp h c (List.mem_range.mpr hc)) x hx
  cases hq : ConLeche.classMinorSlot (m := ConLeche.CheckM) w.read c x.cv.name with
  | error e => simp [hq] at this
  | ok q => exact ⟨q.1, q.2, rfl⟩

def kindsB : Bool :=
  (List.range w.gen.ctors.length).all fun c => (w.gen.ctors.getD c []).all fun x => x.kinds.length == x.nF

theorem kindsB_sound (h : kindsB w = true) :
    ∀ (c : Nat) (x : ConLeche.ClassCtor), x ∈ w.gen.ctors.getD c [] → x.kinds.length = x.nF := by
  intro c x hx
  have hc : c < w.gen.ctors.length := by
    refine Nat.lt_of_not_le fun hge => ?_
    have : w.gen.ctors.getD c [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
    rw [this] at hx; exact absurd hx (by simp)
  simpa using List.all_eq_true.mp (List.all_eq_true.mp h c (List.mem_range.mpr hc)) x hx

def minorsB : Bool :=
  (w.read.slots.filter ConLeche.ClassSlot.isMinor).length == (w.gen.ctors.map List.length).sum

def recordsB : Bool := (shape p w.sort).recs.length == w.read.recCls.length

def generatedLengthsB : Bool :=
  w.gtys.length == (shape p w.sort).recs.length && w.gens.length == (shape p w.sort).recs.length

def recursorKB : Bool :=
  (shape p w.sort).recs.zipIdx.all fun (rc, r) =>
    match w.read.recCls[r]? with
    | some c => rc.isK == ConLeche.recKExpected (shape p w.sort) (w.classes.getD c default)
    | none => false

theorem recursorKB_sound (h : recursorKB p w = true) :
    ∀ (r : Nat) rc c, (shape p w.sort).recs[r]? = some rc → w.read.recCls[r]? = some c →
      rc.isK = ConLeche.recKExpected (shape p w.sort) (w.classes.getD c default) := by
  intro r rc c hr hc
  have mem : (rc, r) ∈ (shape p w.sort).recs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hr
  have := List.all_eq_true.mp h (rc, r) mem
  simpa [hc] using this

def ruleShapesB : Bool :=
  (shape p w.sort).recs.zipIdx.all fun (rc, r) =>
    match w.read.recCls[r]? with
    | some c => rc.rules.map (fun r => (r.ctor, r.nfields)) ==
        (w.classes.getD c default).ctors.map (fun x => (x.1.name, x.2))
    | none => false

theorem ruleShapesB_sound (h : ruleShapesB p w = true) :
    ∀ (r : Nat) rc c, (shape p w.sort).recs[r]? = some rc → w.read.recCls[r]? = some c →
      rc.rules.map (fun r => (r.ctor, r.nfields)) =
        (w.classes.getD c default).ctors.map (fun x => (x.1.name, x.2)) := by
  intro r rc c hr hc
  have mem : (rc, r) ∈ (shape p w.sort).recs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hr
  have := List.all_eq_true.mp h (rc, r) mem
  simpa [hc] using this

def majorsFireB : Bool :=
  (shape p w.sort).recs.zipIdx.all fun (rc, r) =>
    match w.read.recCls[r]? with
    | some c => ConLeche.streamNestedOk rc.cvR.type rc.mI rc.rP
        (ConLeche.generatedFire (w.classes.getD c default) rc.rP)
    | none => false

theorem majorsFireB_sound (h : majorsFireB p w = true) :
    ∀ (r : Nat) rc c, (shape p w.sort).recs[r]? = some rc → w.read.recCls[r]? = some c →
      ConLeche.streamNestedOk rc.cvR.type rc.mI rc.rP
        (ConLeche.generatedFire (w.classes.getD c default) rc.rP) = true := by
  intro r rc c hr hc
  have mem : (rc, r) ∈ (shape p w.sort).recs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hr
  have := List.all_eq_true.mp h (rc, r) mem
  simpa [hc] using this

def ruleBindersB : Bool :=
  (shape p w.sort).recs.all fun rc => rc.rules.all fun r => (r.rhs.stripLams (rc.rP + r.nfields)).isSome

theorem ruleBindersB_sound (h : ruleBindersB p w = true) :
    ∀ rc ∈ (shape p w.sort).recs, ∀ r ∈ rc.rules, (r.rhs.stripLams (rc.rP + r.nfields)).isSome = true :=
  fun rc hrc r hr => List.all_eq_true.mp (List.all_eq_true.mp h rc hrc) r hr

end Fields

end VLean.FamilySoundness.NestedRelaxedPure
