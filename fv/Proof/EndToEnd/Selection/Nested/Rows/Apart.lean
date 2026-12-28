import Proof.EndToEnd.Selection.Nested.Infer
import Spec.Rules.Families.NestedPublicApartness

/-! Replay positive apartness at a smaller view. Every atom compared is the
head or an argument of a spine that fits, so its typing derivations and its
lookups are among those that the moves preserve. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Families.Nested.PublicCheck

variable {Q : ConLeche.Name → Prop} {Γ Δ : Context} {v v' : ConLeche.Env}
  {ps : List ConLeche.Name} {d : Nat} {e t : ConLeche.Expr} {s s' : Environment}

/-- The head of a spine that fits. -/
theorem Fits.head (h : Fits Q e) : Fits Q e.getAppFn := by
  induction e with
  | app _ _ ih _ => exact ih h.1
  | _ => exact h

/-- The arguments of a spine that fits. -/
theorem Fits.args (h : Fits Q e) : ∀ x ∈ e.getAppArgs, Fits Q x := by
  induction e with
  | app _ _ ih _ =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih h.1 x hx
    · exact List.mem_singleton.mp hx ▸ h.2
  | _ => exact fun _ hx => nomatch hx

private theorem nonProof_same (view : ViewMoves Q v v') (fit : Fits Q e) :
    nonProofHead v' e = nonProofHead v e := by
  induction e <;> simp only [nonProofHead]
  case const => rw [view.find _ fit]
  case app ih _ => exact ih fit.1
  case lam ih => exact ih fit.2
  case letE ih => exact ih fit.2.2

private theorem apartInert_move (stage : StageMoves Q Γ Δ) (h : ApartInert Γ e)
    (fit : Fits Q e) : ApartInert Δ e := by
  induction h with
  | fvar i type => exact .fvar i type
  | family i arity provider template us typed ind =>
    exact .family i arity provider template us (stage.type _ _ _ _ fit typed)
      ((stage.columns _ _ _ _ fit typed).1.trans ind)
  | app a _ ih => exact .app a (ih fit.1)

private theorem pair_move (lit : LiteralMoves Q s s') (stage : StageMoves Q Γ Δ)
    (view : ViewMoves Q v v') (h : ApartPairAt s Γ ps v d e t)
    (left : Fits Q e) (right : Fits Q t) : ApartPairAt s' Δ ps v' d e t where
  left := apartInert_move stage h.left left
  right := apartInert_move stage h.right right
  different := h.different
  leftTyped := h.leftTyped.imp fun _ read => (infer_move lit stage view read left).1
  rightTyped := h.rightTyped.imp fun _ read => (infer_move lit stage view read right).1
  nonProof := by rw [nonProof_same view left, nonProof_same view right]; exact h.nonProof

private theorem headData_move (lit : LiteralMoves Q s s') (stage : StageMoves Q Γ Δ)
    (view : ViewMoves Q v v') (h : ApartHeadData s Γ ps v d e) (fit : Fits Q e) :
    ApartHeadData s' Δ ps v' d e := by
  obtain ⟨type, u, read, ends, sort, apart⟩ := h
  obtain ⟨read, kept⟩ := infer_move lit stage view read fit
  exact ⟨type, u, read, ends, (infer_move lit stage view sort kept).1, apart⟩

private theorem heads_move (lit : LiteralMoves Q s s') (stage : StageMoves Q Γ Δ)
    (view : ViewMoves Q v v') (h : ApartHeadsAt s Γ ps v d e t)
    (left : Fits Q e) (right : Fits Q t) : ApartHeadsAt s' Δ ps v' d e t where
  left := apartInert_move stage h.left left
  right := apartInert_move stage h.right right
  different := h.different
  direct := h.direct
  nonProof := by rw [nonProof_same view left, nonProof_same view right]; exact h.nonProof
  leftData := headData_move lit stage view h.leftData left
  rightData := headData_move lit stage view h.rightData right

/-- **Apartness of two terms that fit, at the selected stage and view.** -/
theorem apart_move (lit : LiteralMoves Q s s') (stage : StageMoves Q Γ Δ)
    (view : ViewMoves Q v v') (h : ApartAt s Γ ps v d e t)
    (left : Fits Q e) (right : Fits Q t) : ApartAt s' Δ ps v' d e t := by
  refine ApartAt.rec
    (motive_1 := fun e t _ => Fits Q e → Fits Q t → ApartAt s' Δ ps v' d e t)
    (motive_2 := fun as bs _ => (∀ x ∈ as, Fits Q x) → (∀ x ∈ bs, Fits Q x) →
      ApartArgsAt s' Δ ps v' d as bs)
    ?_ ?_ ?_ ?_ ?_ h left right
  · exact fun pair shape left right => .direct (pair_move lit stage view pair left right) shape
  · exact fun pair heads lengths _ args left right =>
      .spine (pair_move lit stage view pair left right) heads lengths (args left.args right.args)
  · exact fun pair lengths atoms left right =>
      .heads (pair_move lit stage view pair left right) lengths
        (heads_move lit stage view atoms left.head right.head)
  · exact fun _ apart left right =>
      .here (apart (left _ (List.mem_cons_self ..)) (right _ (List.mem_cons_self ..)))
  · exact fun same _ rest left right =>
      .skip same (rest (List.forall_mem_cons.mp left).2 (List.forall_mem_cons.mp right).2)

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.apart_move
