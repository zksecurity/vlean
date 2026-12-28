import Proof.EndToEnd.Selection.Nested.Classes

/-! The typing fields of the certificate at the selected history: the formers,
their indices, the constructors, the classes with their pins, the generator
input and the stream's recursor types. Every typed term is a stored type of
the block, a binder opened from one, or a parameter of a class. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Families.Nested.PublicCheck
open Core.Families.Nested (SourceGroup PublicBlock)
open Core.Admission

variable {Q : ConLeche.Name → Prop} {Γ Δ after : Context} {p : PublicBlock}
  {groups groups' : List SourceGroup} {h h' : Reserved.History} {ann : Nat → Option Nat}
  {src : Core.Families.Nested.PublicCheck.Sources Γ groups}
  {dst : Core.Families.Nested.PublicCheck.Sources Δ groups'} {w : RelaxedWitness}

/-- The pins of an outside class, at the selected stage and view. The stored
family is read in the source view, where its type is a retained expression. -/
theorem pins_move {s s' : Environment} {b b' : StageBundle} {v v' : ConLeche.Env} {d : Nat}
    {M : ConLeche.TargetMajor} (lit : LiteralMoves Q s s') (stage : StageMoves Q b.stage b'.stage)
    (formals : b'.formals = b.formals) (view : ViewMoves Q b.view b'.view)
    (source : ViewMoves Q v v') (name : Q M.ind) (args : ∀ x ∈ M.ds, Fits Q x)
    (read : PinsAt s b (ConLeche.mkFEnv v) d M) : PinsAt s' b' (ConLeche.mkFEnv v') d M := by
  intro outside
  obtain ⟨typed, cv, caps, stored, levels, headed, spine⟩ := read outside
  have found : v.find? M.ind = some (.indInfo cv caps) := by
    rwa [ConLeche.mkFEnv_find?] at stored
  unfold StageBundle.infer
  rw [formals]
  refine ⟨fun a ha => ?_, cv, caps, (fenv_find source name).trans stored, levels, headed,
    spine_move lit stage view spine (source.type _ _ name found).levels args⟩
  obtain ⟨ty, read⟩ := typed a ha
  exact ⟨ty, (infer_move lit stage view read (args a ha)).1⟩

section
variable (move : Moves Q src dst p)
  (cert : RelaxedCertificate (Reserved.roles h) ann groups Γ p src w after)
include move cert

/-- **The formers are typed at the selected history.** -/
theorem Moves.formersTyped :
    ∀ m ∈ (shape p w.sort).members, ∃ u,
      (beforeBundle dst p).infer Δ.1 0 m.cvT.type (.sort u) := by
  intro m hm
  obtain ⟨u, typed⟩ := cert.formersTyped m hm
  exact ⟨u, (infer_move move.lit move.stage move.view typed (move.block.members hm).2.2.1).1⟩

/-- **The index binders are typed at the selected history.** -/
theorem Moves.indices :
    ∀ m ∈ (shape p w.sort).members, ∃ tfvs trest,
      ConLeche.openPisAtFvars ((shape p w.sort).nP + m.nIdx) m.cvT.type 0 = some (tfvs, trest) ∧
      ∀ (k : Nat) fv, (tfvs.drop (shape p w.sort).nP)[k]? = some fv →
        ∃ u, (formerBundle (Reserved.roles h') dst p).infer Δ.1 ((shape p w.sort).nP + k)
          fv.fvarTypeD (.sort u) := by
  intro m hm
  obtain ⟨tfvs, trest, opened, typed⟩ := cert.indices m hm
  refine ⟨tfvs, trest, opened, fun k fv at_ => ?_⟩
  obtain ⟨u, read⟩ := typed k fv at_
  have fits := ((move.block.members hm).2.2.1.openPis opened).1 fv
    (List.mem_of_mem_drop (List.mem_of_getElem? at_))
  exact ⟨u, (infer_move move.lit (move.stage.formers (h := h) (h' := h') move.free)
    (move.view.formers move.block) read fits.fvarType).1⟩

/-- **The constructors are checked at the selected history** (the field
`ctors` of the certificate). -/
theorem Moves.ctorsTyped :
    ∀ m ∈ (shape p w.sort).members, ∀ c ∈ m.ctors,
      CtorCertAt Δ.1 (formerBundle (Reserved.roles h') dst p) (shape p w.sort) m c.1 c.2 := by
  intro m hm c hc
  have stage := move.stage.formers (h := h) (h' := h') move.free
  have view := move.view.formers move.block
  have type := ((move.block.members hm).2.2.2 c hc).1
  obtain ⟨⟨u, typed⟩, strip, ps, rest, tbody, xs, resid, first, second, third, head, params, arity,
    fields⟩ := cert.ctors m hm c hc
  have fits := ((type.openPis first).2.openPis third).1
  exact ⟨⟨u, (infer_move move.lit stage view typed type).1⟩, strip, ps, rest, tbody, xs, resid,
    first, second, third, head, params, arity, Walk.fields_move move.lit stage view fits fields⟩

/-- **The classes are read in the selected source view.** -/
theorem Moves.classRead :
    ConLeche.classRead (shape p w.sort).nP
      (ConLeche.classNPcOf (shape p w.sort) (ConLeche.mkFEnv dst.environment))
      (shape p w.sort).recs = some w.read :=
  classRead_move move.view cert.classRead fun _ mem => (move.block.recs mem).2.1

/-- **The classes are resolved and pinned at the selected history.** -/
theorem Moves.classes :
    ∀ (i : Nat) key M, w.read.classes[i]? = some key → w.classes[i]? = some M →
      MajorLiteral (ConLeche.mkFEnv dst.environment) (shape p w.sort) w.params
        (ConLeche.classKeyCanon w.params key) M ∧
      PinsAt Δ.1 (formerBundle (Reserved.roles h') dst p) (ConLeche.mkFEnv dst.environment)
        (shape p w.sort).nP M := by
  intro i key M hk hm
  obtain ⟨literal, pins⟩ := cert.classes i key M hk hm
  obtain ⟨name, args, -⟩ := move.major cert hk hm
  exact ⟨major_move move.view move.ctors (move.keys cert key (List.mem_of_getElem? hk)).1 literal,
    pins_move (b := formerBundle (Reserved.roles h) src p) move.lit
      (move.stage.formers (h := h) (h' := h') move.free) rfl (move.view.formers move.block)
      move.view name args pins⟩

/-- **The generator input is computed in the selected source view.** -/
theorem Moves.generated :
    pubGenWithData (ConLeche.mkFEnv dst.environment) (shape p w.sort) w.params w.read w.data =
      some w.gen :=
  generator_move move.view move.ctors (fun key mem => (move.keys cert key mem).1) cert.generated

/-- **The stream's recursor types are typed at the selected history.** -/
theorem Moves.streamTyped :
    ∀ rc ∈ (shape p w.sort).recs, ∃ u,
      (ctorRecBundle (Reserved.roles h') dst p).infer Δ.1 0 rc.cvR.type (.sort u) := by
  intro rc mem
  obtain ⟨u, typed⟩ := cert.streamTyped rc mem
  exact ⟨u, (infer_move move.lit (move.stage.ctors (h := h) (h' := h') move.free)
    (move.view.ctors move.block) typed (move.block.recs mem).2.1).1⟩

end
end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.pins_move
#print axioms VLean.EndToEnd.Selection.Nested.Moves.formersTyped
#print axioms VLean.EndToEnd.Selection.Nested.Moves.indices
#print axioms VLean.EndToEnd.Selection.Nested.Moves.ctorsTyped
#print axioms VLean.EndToEnd.Selection.Nested.Moves.classRead
#print axioms VLean.EndToEnd.Selection.Nested.Moves.classes
#print axioms VLean.EndToEnd.Selection.Nested.Moves.generated
#print axioms VLean.EndToEnd.Selection.Nested.Moves.streamTyped
