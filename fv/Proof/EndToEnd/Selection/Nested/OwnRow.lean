import Proof.EndToEnd.Selection.Nested.Declared
import Proof.EndToEnd.Selection.Nested.Typing
import Proof.EndToEnd.Selection.Nested.Root
import Proof.EndToEnd.Selection.Nested.OwnRow.Walk
import Proof.Families.NestedPublicRowRefBridge

/-! The walk supplies a selected replacement for every constructor datum.
Keep the original row predicate when projecting the walk and additionally
record that the telescope read at each row fits. The class's own key then
selects a row whose recursive fields agree with the generator datum. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Families.Nested.PublicCheck Core.Admission
open Core.Families.Nested (SourceGroup PublicBlock)
open FamilySoundness.NestedPublicRowRefBridge (rowRefAt_toRowRef)
open FamilySoundness.NestedWalkedGenerator (datumAgree_of_rowN)

variable {Q : ConLeche.Name → Prop} {Γ Δ after : Context} {p : PublicBlock}
  {groups groups' : List SourceGroup} {h : Reserved.History} {ann : Nat → Option Nat}
  {src : Core.Families.Nested.PublicCheck.Sources Γ groups}
  {dst : Core.Families.Nested.PublicCheck.Sources Δ groups'} {w : RelaxedWitness}
  (move : Moves Q src dst p)
  (cert : RelaxedCertificate (Reserved.roles h) ann groups Γ p src w after)

include move cert

theorem Moves.own_row {c : Nat} {x : ConLeche.ClassCtor} (hx : x ∈ w.gen.ctors.getD c []) :
    ∃ e : ConLeche.NestCtorNf, Fits Q e.ty ∧ RowRefAt (shape p w.sort) w.gen w.read c x x.tyN e := by
  let P := fun e => RelaxedRows (Reserved.roles h) src p w e ∧ Fits Q e.ty
  have rows : ∀ e : ConLeche.NestCtorNf, RelaxedRows (Reserved.roles h) src p w e →
      (∀ a ∈ e.ds, Fits Q a) → Fits Q e.ty → P e := fun _ row _ fits => ⟨row,fits⟩
  have stage := move.stage.formers (h := h) (h' := h) move.free
  have view := move.view.formers move.block
  have root := root_move move.lit stage view move.view move.group rows move.block.formers
    move.block.ctors (move.params cert) (move.holes cert) cert.root
  have seeds : ∀ seed ∈ ConLeche.classSeeds (relaxedCtx dst p w) w.holes w.classes,
      SeedCertAt Δ.1 (formerBundle (Reserved.roles h) dst p).stage
        (formerBundle (Reserved.roles h) dst p).formals
        (formerBundle (Reserved.roles h) dst p).view P (relaxedCtx dst p w) seed := by
    intro seed mem
    have old : seed ∈ ConLeche.classSeeds (relaxedCtx src p w) w.holes w.classes := mem
    obtain ⟨name,key⟩ := Walk.seed_fits (ctx := relaxedCtx src p w) (move.params cert)
      (move.holes cert) (fun _ hm => have m := move.major_mem cert hm; ⟨m.1,m.2.1⟩) seed old
    exact seed_move move.lit stage view move.view move.group rows move.block.formers
      (move.params cert) name key (cert.seeds _ old)
  obtain ⟨bound,ctor⟩ := Moves.ctor_mem cert hx
  have index : w.classes[c]? = some (w.classes.getD c default) := by
    simp [List.getD_eq_getElem?_getD,bound]
  have major := (move.classes cert (h' := h) c _ _
    (List.getElem?_eq_getElem (by rwa [cert.classCount])) index).1
  obtain ⟨e,⟨row,fits⟩,name,key⟩ := OwnRow.of_major
    (table := (ctorRowBundle (Reserved.roles h) src p).view)
    root seeds major (List.mem_of_getElem? index) ctor
  exact ⟨e, fits, (row.2 c x hx name key).1⟩

theorem Moves.outputs :
    (∀ t ∈ w.gtys, Fits Q t) ∧ (∀ gs ∈ w.gens, ∀ e ∈ gs, Fits Q e) := by
  refine move.generated_fits cert (move.gen_formers cert) ?_
  intro c x hx
  obtain ⟨name,declared⟩ := move.gen_ctors cert c x hx
  obtain ⟨e,fits,ref⟩ := move.own_row cert hx
  exact ⟨name,declared,e.ty,fits,datumAgree_of_rowN (rowRefAt_toRowRef ref)⟩

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.Moves.own_row
#print axioms VLean.EndToEnd.Selection.Nested.Moves.outputs
