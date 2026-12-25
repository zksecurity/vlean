import Proof.EndToEnd.Selection.Nested.Replacement
import Proof.Families.NestedPublicWalkedGeneratorBridge
import Proof.Families.NestedWalkedTypedBlock

/-! The declared input of the generator of a selected nested block only uses
retained names: its parameters, its classes with their former types, and its
constructors with their declared specializations. The walked constructor
types `tyN` come from the witness data and are not treated here. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Families.Nested.PublicCheck
open Core.Families.Nested (SourceGroup PublicBlock)
open Core.Admission
open FamilySoundness.NestedWalkedGenRec (pubGenWithData_spec pubCtorsWith_spec)

variable {Q : ConLeche.Name → Prop} {Γ Δ after : Context} {p : PublicBlock}
  {groups groups' : List SourceGroup} {h : Reserved.History} {ann : Nat → Option Nat}
  {src : Core.Families.Nested.PublicCheck.Sources Γ groups}
  {dst : Core.Families.Nested.PublicCheck.Sources Δ groups'} {w : RelaxedWitness}

private theorem getD_mem {α : Type} {xs : List α} {i : Nat} (d : α) (bound : i < xs.length) :
    xs.getD i d ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound]
  exact List.getElem_mem bound

private theorem mapM_source {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, run => by
    cases run
    simp
  | x :: xs, ys, run => by
    rw [List.mapM_cons] at run
    obtain ⟨z, hz, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨zs, hzs, run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, List.mem_cons_self .., hz⟩
    · obtain ⟨a, ha, eq⟩ := mapM_source hzs y hy
      exact ⟨a, List.mem_cons_of_mem _ ha, eq⟩

/-- The type of a member's former, or of a retained outside family. -/
private theorem formerTy_fits {v v' : ConLeche.Env} {u : ConLeche.Level} {M : ConLeche.TargetMajor}
    {t : ConLeche.Expr} (view : ViewMoves Q v v') (block : BlockFits Q p) (kept : Q M.ind)
    (run : pubFormerTy (ConLeche.mkFEnv v) (shape p u) M = some t) : Fits Q t := by
  unfold pubFormerTy at run
  split at run
  · next i _ =>
    cases run
    rw [List.getD_eq_getElem?_getD]
    cases eq : (shape p u).formers[i]? with
    | none => exact trivial
    | some cv => exact (block.formers cv (List.mem_of_getElem? eq)).1
  · obtain ⟨⟨cv, ty⟩, read, rfl⟩ := Option.map_eq_some_iff.mp run
    unfold pubOutsideFormer at read
    split at read
    · next cv' caps stored =>
      rw [ConLeche.mkFEnv_find?] at stored
      split at read <;> cases read
      exact (view.type _ _ kept stored).levels
    · cases read

private theorem targetCtorAt_fits {M : ConLeche.TargetMajor} {cv : ConLeche.ConstantVal}
    (fits : Fits Q cv.type) : Fits Q (ConLeche.targetCtorAt M cv) := by
  unfold ConLeche.targetCtorAt
  split
  · exact fits
  · exact fits.levels

section
variable (move : Moves Q src dst p)
  (cert : RelaxedCertificate (Reserved.roles h) ann groups Γ p src w after)

include cert in
/-- A generator constructor belongs to the class at its own index. -/
theorem Moves.ctor_mem {c : Nat} {x : ConLeche.ClassCtor} (hx : x ∈ w.gen.ctors.getD c []) :
    c < w.classes.length ∧ (x.cv, x.nF) ∈ (w.classes.getD c default).ctors :=
  FamilySoundness.NestedWalkedTypedBlock.class_ctor_mem_walked cert.generated cert.agree hx

include move cert

theorem Moves.gen_formers : ∀ x ∈ w.gen.formerTys, Fits Q x := by
  obtain ⟨-, -, -, -, -, -, formers, -⟩ := pubGenWithData_spec cert.generated
  intro x hx
  obtain ⟨M, mem, run⟩ := mapM_source formers x hx
  exact formerTy_fits move.view move.block (move.gen_classes cert M mem).1 run

theorem Moves.gen_ctors : ∀ c, ∀ x ∈ w.gen.ctors.getD c [], Q x.cv.name ∧ Fits Q x.tyD := by
  intro c x hx
  obtain ⟨bound, mem⟩ := Moves.ctor_mem cert hx
  have major : w.classes.getD c default ∈ w.classes := getD_mem _ bound
  obtain ⟨name, type⟩ := (move.major_mem cert major).2.2.2 _ mem
  have inside : c < w.gen.cls.length := by
    have same : w.classes.length = w.gen.cls.length := by
      simpa using congrArg List.length cert.agree
    omega
  have own : w.gen.cls.getD c default ∈ w.gen.cls := getD_mem _ inside
  obtain ⟨-, -, -, -, -, ctors, -⟩ := pubGenWithData_spec cert.generated
  have run := (((pubCtorsWith_spec ctors).2 c inside).2 x hx).2
  exact ⟨name, Walk.pis_fit (move.gen_classes cert _ own).2 (targetCtorAt_fits type) run⟩

end
end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.Moves.ctor_mem
#print axioms VLean.EndToEnd.Selection.Nested.Moves.gen_formers
#print axioms VLean.EndToEnd.Selection.Nested.Moves.gen_ctors
