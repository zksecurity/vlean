import Proof.EndToEnd.Selection.Nested.Extensions
import Proof.EndToEnd.Selection.Nested.Rows
import Proof.EndToEnd.Selection.Nested.Stream
import Proof.EndToEnd.Selection.Nested.Stages
import Proof.EndToEnd.Selection.Nested.Walk

/-! Class discovery depends on the recursor types. It selects the same
class keys on the restricted view. Consequently the parameters of the
class majors and the walked rows remain in scope. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Families.Nested.PublicCheck
open Core.Families.Nested (SourceGroup PublicBlock)
open Core.Admission

variable {Q : ConLeche.Name → Prop} {Γ Δ after : Context} {p : PublicBlock}
  {groups groups' : List SourceGroup} {h h' : Reserved.History} {ann : Nat → Option Nat}
  {src : Core.Families.Nested.PublicCheck.Sources Γ groups}
  {dst : Core.Families.Nested.PublicCheck.Sources Δ groups'} {w : RelaxedWitness}

structure Moves (Q : ConLeche.Name → Prop) {Γ Δ : Context} {groups groups' : List SourceGroup}
    (src : Core.Families.Nested.PublicCheck.Sources Γ groups)
    (dst : Core.Families.Nested.PublicCheck.Sources Δ groups') (p : PublicBlock) : Prop where
  free : ∀ c ∈ p.constants, c.name ∉ Core.Admission.Reserved.protectedNames
  lit : LiteralMoves Q Γ.1 Δ.1
  stage : StageMoves Q Γ Δ
  view : ViewMoves Q src.environment dst.environment
  group : ∀ i cv caps, Q i → src.environment.find? i = some (.indInfo cv caps) →
    ∀ c ∈ caps.all ++ caps.ctors, Q c
  block : BlockFits Q p

section
variable (move : Moves Q src dst p)
  (cert : RelaxedCertificate (Reserved.roles h) ann groups Γ p src w after)

theorem Moves.ctors (move : Moves Q src dst p) : CtorsKept Q src.environment :=
  fun i cv caps qi read c hc => move.group i cv caps qi read c (List.mem_append_right _ hc)

include move cert

theorem Moves.params : ∀ x ∈ w.params, Fits Q x := by
  obtain ⟨cv,b,first,run⟩ := cert.root.head
  exact ((move.block.formers cv (List.mem_of_mem_head? first)).1.openPis run).1

theorem Moves.keys : ∀ k ∈ w.read.classes, Q k.ind ∧ ∀ x ∈ k.ds, Fits Q x :=
  classRead_fits cert.classRead (fun _ mem => (move.block.recs mem).2.1)

theorem Moves.major {i : Nat} {k : ConLeche.ClassKey} {M : ConLeche.TargetMajor}
    (hk : w.read.classes[i]? = some k) (hm : w.classes[i]? = some M) :
    Q M.ind ∧ (∀ x ∈ M.ds, Fits Q x) ∧ M.pfvs = w.params ∧
      ∀ c ∈ M.ctors, Q c.1.name ∧ Fits Q c.1.type := by
  obtain ⟨ind,ds⟩ := move.keys cert _ (List.mem_of_getElem? hk)
  have read := (cert.classes i k M hk hm).1
  obtain ⟨name,args,outside⟩ := major_fits (k := ConLeche.classKeyCanon w.params k) move.view move.ctors ind
    (classKeyCanon_fits ds (move.params cert)) (move.params cert) read
  refine ⟨name,args,?_,?_⟩
  · cases read <;> rfl
  · cases read with
    | outside => exact outside rfl
    | member I us args t m _ get =>
      intro c hc
      exact ((move.block.members (List.mem_of_getElem? get)).2.2.2 c hc).symm

theorem Moves.major_mem {M : ConLeche.TargetMajor} (mem : M ∈ w.classes) :
    Q M.ind ∧ (∀ x ∈ M.ds, Fits Q x) ∧ M.pfvs = w.params ∧
      ∀ c ∈ M.ctors, Q c.1.name ∧ Fits Q c.1.type := by
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  have bound : i < w.read.classes.length := by
    rw [cert.classCount]
    exact (List.getElem?_eq_some_iff.mp get).1
  exact move.major cert (List.getElem?_eq_getElem bound) get

theorem Moves.class_data : ∀ M ∈ w.classes ++ w.gen.cls,
    (∀ x ∈ M.pfvs, Fits Q x) ∧ (∀ x ∈ M.ds, Fits Q x) := by
  intro M mem
  have hit : stripM M ∈ w.classes.map stripM := by
    rcases List.mem_append.mp mem with left | right
    · exact List.mem_map_of_mem left
    rw [cert.agree]
    exact List.mem_map_of_mem right
  obtain ⟨m,hm,eq⟩ := List.mem_map.mp hit
  obtain ⟨_,args,pfvs,_⟩ := move.major_mem cert hm
  have a : ∀ x ∈ (stripM m).pfvs, Fits Q x := pfvs.symm ▸ move.params cert
  have b : ∀ x ∈ (stripM m).ds, Fits Q x := args
  rw [eq] at a b
  exact ⟨a,b⟩

theorem Moves.rows :
    ∀ e : ConLeche.NestCtorNf, RelaxedRows (Reserved.roles h) src p w e →
      (∀ x ∈ e.ds, Fits Q x) → Fits Q e.ty → RelaxedRows (Reserved.roles h') dst p w e :=
  fun _ read => row_move move.lit (move.stage.ctors (h := h) (h' := h') move.free)
    (move.view.ctors move.block) read (fun _ hv => (move.block.formers _ hv).1)
    (move.class_data cert)

end
end VLean.EndToEnd.Selection.Nested
