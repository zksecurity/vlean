import Proof.EndToEnd.Selection.Nested.Shape

/-! Extending both views by the same typed entries. New declarations are
appended to the list, so an earlier lookup takes precedence in both views. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Families.Nested.PublicCheck
open Core.Families.Nested (SourceGroup PublicBlock)

variable {Q : ConLeche.Name → Prop} {v v' : ConLeche.Env} {p : PublicBlock}
  {Γ Δ : Context} {groups groups' : List SourceGroup}
  {src : Core.Families.Nested.PublicCheck.Sources Γ groups} {dst : Core.Families.Nested.PublicCheck.Sources Δ groups'} {w : RelaxedWitness}

theorem ViewMoves.push (h : ViewMoves Q v v') {cs : List ConLeche.ConstantVal}
    (types : ∀ c ∈ cs, Fits Q c.type) :
    ViewMoves Q (generatedView v cs) (generatedView v' cs) := by
  have lookup (b : ConLeche.Env) (c : ConLeche.Name) :
      (generatedView b cs).find? c = (b.find? c).or
        ((cs.map ConLeche.ConstantInfo.thmInfo).find? (·.name == c)) := by
    simp [generatedView, ConLeche.Env.find?, List.find?_append]
  constructor
  · intro c hc
    rw [lookup, lookup, h.find c hc]
  · intro c ci hc hit
    rw [lookup] at hit
    cases old : v.find? c with
    | some x =>
      have same : x = ci := Option.some.inj (by simpa [old] using hit)
      exact h.type c ci hc (same ▸ old)
    | none =>
      rw [old, Option.none_or] at hit
      obtain ⟨entry,mem,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
      exact types entry mem
  · intro c cv e hint hc hit
    rw [lookup] at hit
    cases old : v.find? c with
    | some x => exact h.value c cv e hint hc (by simpa [old] using hit)
    | none =>
      rw [old, Option.none_or] at hit
      obtain ⟨_,_,eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
      contradiction

theorem ViewMoves.extend (h : ViewMoves Q v v') {cs : List Constant} {ps : List ConLeche.Name}
    (types : ∀ c ∈ cs, Fits Q (encode ps c.type)) :
    ViewMoves Q (extendView v ps cs) (extendView v' ps cs) := by
  have move := h.push (cs := cs.map (encodeConstant ps))
    (by rintro _ hc; obtain ⟨c,mem,rfl⟩ := List.mem_map.mp hc; exact types c mem)
  simp only [generatedView, List.map_map] at move
  exact move

theorem ViewMoves.formers (h : ViewMoves Q src.environment dst.environment) (block : BlockFits Q p) :
    ViewMoves Q (formerView src p) (formerView dst p) := by
  apply h.extend
  intro c hc
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
  exact block.types _ (List.mem_append_left _ (List.mem_map_of_mem
    (List.mem_append_left _ (List.mem_append_left _ he)))) _

theorem ViewMoves.ctors (h : ViewMoves Q src.environment dst.environment) (block : BlockFits Q p) :
    ViewMoves Q (ctorView src p) (ctorView dst p) := by
  apply h.extend
  intro c hc
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
  exact block.types _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ he))) _

theorem ViewMoves.rules (h : ViewMoves Q (ctorView src p) (ctorView dst p))
    (types : ∀ t ∈ w.gtys, Fits Q t) :
    ViewMoves Q (generatedView (ctorView src p) (generatedConsts (shape p w.sort).recs w.gtys))
      (generatedView (ctorView dst p) (generatedConsts (shape p w.sort).recs w.gtys)) := by
  apply h.push
  intro c hc
  obtain ⟨⟨rc,t⟩,at_,rfl⟩ := List.mem_map.mp hc
  exact types t (List.of_mem_zip at_).2

end VLean.EndToEnd.Selection.Nested
