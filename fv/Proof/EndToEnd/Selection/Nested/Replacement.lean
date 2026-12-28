import Proof.EndToEnd.Selection.Nested.Classes
import Proof.EndToEnd.Selection.Nested.Generated
import Proof.EndToEnd.Selection.Nested.Generated.Bounds
import Proof.Families.NestedDatumIndependence

/-! The generated recursor types and rules of a selected nested block. The
walked datum of a constructor can mention a name that is not selected, so the
generator's own input need not fit. Each datum is replaced by one that fits
and has the same recursive occurrences up to annotations of free variables.
The generated terms are closed, so the replaced generator returns them too. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Families.Nested.PublicCheck
open Core.Families.Nested (SourceGroup PublicBlock)
open Core.Admission
open FamilySoundness.NestedDatumIndependence

namespace Replacement

variable {Q : ConLeche.Name → Prop} {g : ConLeche.ClassGen} {x : ConLeche.ClassCtor}

/-- A selected datum that agrees with the walked one. -/
def Good (Q : ConLeche.Name → Prop) (g : ConLeche.ClassGen) (x : ConLeche.ClassCtor) : Prop :=
  ∃ N, Fits Q N ∧ DatumAgree g x { x with tyN := N }

open Classical in
/-- The replacement depends only on the constructor. -/
noncomputable def ctor (Q : ConLeche.Name → Prop) (g : ConLeche.ClassGen)
    (x : ConLeche.ClassCtor) : ConLeche.ClassCtor :=
  if h : Good Q g x then { x with tyN := h.choose } else x

theorem ctor_spec (h : Good Q g x) :
    DatumAgree g x (ctor Q g x) ∧ (ctor Q g x).cv = x.cv ∧ (ctor Q g x).tyD = x.tyD ∧
      Fits Q (ctor Q g x).tyN := by
  rw [ctor, dite_eq_left h]
  exact ⟨h.choose_spec.2, rfl, rfl, h.choose_spec.1⟩

/-- The generator over the replaced data, before its prefix is computed. -/
noncomputable def input (Q : ConLeche.Name → Prop) (g : ConLeche.ClassGen) : ConLeche.ClassGen :=
  { g with ctors := g.ctors.map (List.map (ctor Q g)), pre := [] }

theorem input_ctors (c : Nat) :
    (input Q g).ctors.getD c [] = (g.ctors.getD c []).map (ctor Q g) := by
  simp only [input, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases g.ctors[c]? <;> rfl

private theorem agree_map : ∀ {xs : List ConLeche.ClassCtor}, (∀ x ∈ xs, Good Q g x) →
    Agree g xs (xs.map (ctor Q g))
  | [], _ => .nil
  | x :: _, h => .cons (ctor_spec (h x (List.mem_cons_self ..))).1
      (agree_map fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem input_agree (good : ∀ c, ∀ x ∈ g.ctors.getD c [], Good Q g x) :
    CtorsAgree { g with pre := [] } (input Q g) := by
  intro c
  rw [input_ctors]
  exact (agree_map (good c)).withPre []

/-- **The replaced generator has a prefix, equal to the old one up to
annotations.** -/
theorem input_prefix (good : ∀ c, ∀ x ∈ g.ctors.getD c [], Good Q g x)
    (run : ({ g with pre := [] } : ConLeche.ClassGen).prefixBinders = some g.pre) :
    ∃ pre, (input Q g).prefixBinders = some pre ∧
      SameGenUpTo g { input Q g with pre := pre } := by
  have same : SameGenUpTo { g with pre := [] } (input Q g) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have agree := input_agree good
  have erased := prefixBinders_er same agree
  rw [run] at erased
  obtain ⟨pre, computed, _⟩ := Option.map_eq_some_iff.mp erased.symm
  exact ⟨pre, computed, sameGen_withPre same agree run computed⟩

/-- The input of the replaced generator is selected. -/
theorem input_fits (params : ∀ x ∈ g.params, Fits Q x)
    (classes : ∀ M ∈ g.cls, Q M.ind ∧ ∀ x ∈ M.ds, Fits Q x)
    (formers : ∀ x ∈ g.formerTys, Fits Q x)
    (ctors : ∀ c, ∀ x ∈ g.ctors.getD c [], Q x.cv.name ∧ Fits Q x.tyD ∧ Good Q g x) :
    GenFits Q (input Q g) where
  params := params
  classes := classes
  formers := formers
  ctors c y hy := by
    rw [input_ctors] at hy
    obtain ⟨x, mem, rfl⟩ := List.mem_map.mp hy
    obtain ⟨name, declared, good⟩ := ctors c x mem
    obtain ⟨_, cv, tyD, walked⟩ := ctor_spec good
    exact ⟨cv ▸ name, tyD ▸ declared, walked⟩
  pre _ hx := nomatch hx

/-- The generator input has the canonical parameters. -/
theorem generator_params {fe : ConLeche.FEnv} {sh : ConLeche.BlockShape}
    {params : List ConLeche.Expr} {rd : ConLeche.ClassRead} {data : List (List ConLeche.Expr)}
    (run : pubGenWithData fe sh params rd data = some g) : g.params = params := by
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  rfl

/-- The recursor called at a class is one of the generated constants. -/
theorem recOf_mem {recCls : List Nat} {cvs : List ConLeche.ConstantVal} {t : Nat}
    {r : ConLeche.Name} (called : ConLeche.classRecOf recCls cvs t = some r) :
    ∃ cv ∈ cvs, cv.name = r := by
  obtain ⟨i, found, rfl⟩ := Option.map_eq_some_iff.mp called
  have bound := List.mem_range.mp (List.mem_of_find?_eq_some found)
  refine ⟨cvs[i], List.getElem_mem bound, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound]
  rfl

end Replacement

open Replacement

variable {Q : ConLeche.Name → Prop} {Γ Δ after : Context} {p : PublicBlock}
  {groups groups' : List SourceGroup} {h : Reserved.History} {ann : Nat → Option Nat}
  {src : Core.Families.Nested.PublicCheck.Sources Γ groups}
  {dst : Core.Families.Nested.PublicCheck.Sources Δ groups'} {w : RelaxedWitness}

section
variable (move : Moves Q src dst p)
  (cert : RelaxedCertificate (Reserved.roles h) ann groups Γ p src w after)
include move cert

theorem Moves.gen_params : ∀ x ∈ w.gen.params, Fits Q x :=
  generator_params cert.generated ▸ move.params cert

theorem Moves.gen_classes : ∀ M ∈ w.gen.cls, Q M.ind ∧ ∀ x ∈ M.ds, Fits Q x := by
  intro M mem
  have hit : stripM M ∈ w.classes.map stripM := cert.agree ▸ List.mem_map_of_mem mem
  obtain ⟨m, hm, eq⟩ := List.mem_map.mp hit
  obtain ⟨name, args, _⟩ := move.major_mem cert hm
  have a : Q (stripM m).ind := name
  have b : ∀ x ∈ (stripM m).ds, Fits Q x := args
  rw [eq] at a b
  exact ⟨a, b⟩

omit cert in
/-- The recursors called by the generated rules are those of the block. -/
theorem Moves.calls {t : Nat} {r : ConLeche.Name}
    (called : ConLeche.classRecOf w.read.recCls
      (generatedConsts (shape p w.sort).recs w.gtys) t = some r) : Q r := by
  obtain ⟨cv, mem, rfl⟩ := recOf_mem called
  obtain ⟨⟨rc, _⟩, pair, rfl⟩ := List.mem_map.mp mem
  exact (move.block.recs (List.of_mem_zip pair).1).1

/-- **The generated recursor types and rules are selected**, when every walked
datum has a selected one with the same recursive occurrences. -/
theorem Moves.generated_fits (formers : ∀ x ∈ w.gen.formerTys, Fits Q x)
    (ctors : ∀ c, ∀ x ∈ w.gen.ctors.getD c [], Q x.cv.name ∧ Fits Q x.tyD ∧
      ∃ N, Fits Q N ∧
        VLean.FamilySoundness.NestedDatumIndependence.DatumAgree w.gen x { x with tyN := N }) :
    (∀ t ∈ w.gtys, Fits Q t) ∧ (∀ gs ∈ w.gens, ∀ e ∈ gs, Fits Q e) := by
  obtain ⟨count, motives, run⟩ := Generated.generator_bounds cert.generated
  obtain ⟨pre, computed, same⟩ := input_prefix (fun c x hx => (ctors c x hx).2.2) run
  have fit : GenFits Q { input Q w.gen with pre := pre } :=
    (input_fits (move.gen_params cert) (move.gen_classes cert) formers ctors).withPrefix
      (Nat.le_of_eq motives) computed
  have record {r : Nat} (bound : r < (shape p w.sort).recs.length) :
      ∃ rc c, (shape p w.sort).recs[r]? = some rc ∧ w.read.recCls[r]? = some c ∧
        c < w.gen.cls.length := by
    have inside : r < w.read.recCls.length := cert.records ▸ bound
    exact ⟨_, _, List.getElem?_eq_getElem bound, List.getElem?_eq_getElem inside,
      count ▸ Generated.recCls_lt cert.classRead _ (List.getElem_mem inside)⟩
  constructor
  · intro t mem
    obtain ⟨r, get⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨rc, c, hrc, hc, inside⟩ :=
      record (cert.generatedLengths.1 ▸ (List.getElem?_eq_some_iff.mp get).1)
    obtain ⟨_, made, _, closed, _⟩ := cert.generatedTypes r rc c t hrc hc get
    exact generated_rec_fits fit inside (classGenRecTy_of_closed same made closed)
  · intro gs mem e he
    obtain ⟨r, get⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp he
    obtain ⟨rc, c, hrc, hc, _⟩ :=
      record (cert.generatedLengths.2 ▸ (List.getElem?_eq_some_iff.mp get).1)
    obtain ⟨len, rules⟩ := cert.generatedRules r rc c gs hrc hc get
    have bound : j < (w.gen.ctors.getD c []).length :=
      len ▸ (List.getElem?_eq_some_iff.mp at_).1
    have read := List.getElem?_eq_getElem bound
    have own := List.getElem_mem bound
    obtain ⟨made, _, closed, _⟩ := rules j _ e read at_
    refine generated_rule_fits (x := ctor Q w.gen (w.gen.ctors.getD c [])[j]) fit ?_
      (fun _ _ => move.calls)
      (classGenRule_of_closed same (ctor_spec (ctors c _ own).2.2).1 made closed)
    change _ ∈ (input Q w.gen).ctors.getD c []
    rw [input_ctors]
    exact List.mem_map_of_mem own

end
end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.Moves.gen_params
#print axioms VLean.EndToEnd.Selection.Nested.Moves.gen_classes
#print axioms VLean.EndToEnd.Selection.Nested.Moves.calls
#print axioms VLean.EndToEnd.Selection.Nested.Moves.generated_fits
