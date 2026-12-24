import Proof.L.Batch

/-! The semantic part of the Link rule in DESIGN §7.3. -/

set_option autoImplicit false
namespace VLean.L
open J0

/-- An export tree and its accumulator image hash the same cores. -/
inductive ExportImage (log : Log) : Digest → Digest → Prop where
  | empty {exports root : Digest} :
      Hash log 86 [] exports → Empty log root → ExportImage log exports root
  | leaf {address info axiomSet core root : Digest} :
      Hash log 81 [address, info, axiomSet] core → Leaf log core root → ExportImage log core root
  | node {left right x y exports root : Digest} :
      ExportImage log left x → ExportImage log right y →
      Hash log 85 [left, right] exports → Node log x y root → ExportImage log exports root

theorem ExportImage.opens {log : Log} {exports root core : Digest}
    (good : ¬ Bad log) (image : ExportImage log exports root) (opening : Under log core root) :
    ExportUnder log core exports := by
  induction image with
  | empty _ empty =>
    exact (good_empty (valid := fun _ => False) good empty _ opening).elim
  | leaf h leaf =>
    cases under_iff_within.mp opening with
    | leaf found => rw [Leaf.inj good found leaf]; exact .leaf h
    | left node _ | right node _ => exact (leaf.not_node good node).elim
  | node _ _ exported node ihLeft ihRight =>
    cases under_iff_within.mp opening with
    | leaf leaf => exact (leaf.not_node good node).elim
    | left other opening =>
      obtain ⟨rfl, rfl⟩ := Node.inj good node other
      exact .left exported (ihLeft opening.under)
    | right other opening =>
      obtain ⟨rfl, rfl⟩ := Node.inj good node other
      exact .right exported (ihRight opening.under)

theorem link_holds {log : Log} {valid : Digest → Prop} {out : Roots}
    {imports exports anchor image graft : Digest} {cores : List Digest} {path : Path}
    (good : ¬ Bad log) (kernel : KernelHolds log valid imports exports)
    (fold : Imports log cores imports) (opened : ∀ core ∈ cores, Under log core out.before)
    (tree : ExportImage log exports image)
    (kind : graft = image ∨ Node log anchor image graft)
    (oldFold : Fold log anchor path out.before) (newFold : Fold log graft path out.after) :
    Holds log valid out := by
  intro validBefore
  have validImage : Good log valid image :=
    fun core h => kernel cores fold (fun c hc => validBefore c (opened c hc)) core
      (tree.opens good h)
  apply good_replace good oldFold newFold _ validBefore
  intro validAnchor
  rcases kind with rfl | node
  · exact validImage
  · exact (good_node good node).mpr ⟨validAnchor, validImage⟩

#print axioms Imports.unique
#print axioms ExportImage.opens
#print axioms link_holds

end VLean.L
