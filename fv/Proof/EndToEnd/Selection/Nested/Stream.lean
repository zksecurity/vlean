import Proof.EndToEnd.Selection.Nested.Infer
import Proof.EndToEnd.Selection.Nested.ClassRead

/-! A stream comparison opens the generated and stored telescopes at their
own variables. Each variable's annotation belongs to the same set of names
as the original telescope. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Families.Nested.PublicCheck

variable {Q : ConLeche.Name → Prop} {Γ Δ : Context} {v v' : ConLeche.Env}
  {ps : List ConLeche.Name} {d : Nat} {e t : ConLeche.Expr} {s s' : Environment}

theorem Fits.fvarType (f : Fits Q e) : Fits Q e.fvarTypeD := by
  cases e <;> exact f

theorem stream_move (lit : LiteralMoves Q s s') (stage : StageMoves Q Γ Δ)
    (view : ViewMoves Q v v') (read : StreamCompareAt s Γ ps v d e t)
    (left : Fits Q e) (right : Fits Q t) : StreamCompareAt s' Δ ps v' d e t := by
  rcases read with h | ⟨n,a,b,c,f,le,rfl,rfl,h⟩
  · exact .inl (compare_move stage view h left right)
  refine .inr ⟨n,a,b,c,f,le,rfl,rfl,?_⟩
  suffices move : ∀ {n d xs a b c f}, LambdaTeleAt s Γ ps v n d xs a b c f →
      (∀ x ∈ xs, Fits Q x) → Fits Q a → Fits Q b → Fits Q c → Fits Q f →
      LambdaTeleAt s' Δ ps v' n d xs a b c f from
    move h (by simp) left.1 left.2 right.1 right.2
  clear h left right
  intro n d xs a b c f row
  induction row with
  | peel domain _ ih =>
    intro xs a b c f
    exact .peel (compare_move stage view domain (a.bulk xs) (c.bulk xs))
      (ih (List.forall_mem_cons.mpr ⟨c.bulk xs,xs⟩) b.1 b.2 f.1 f.2)
  | stop domain terminal equal typed =>
    intro xs a b c f
    obtain ⟨ty,checked⟩ := typed
    refine .stop (compare_move stage view domain (a.bulk xs) (c.bulk xs)) terminal equal
      ⟨ty,(infer_move lit stage view checked ?_).1⟩
    exact b.bulk (List.forall_mem_cons.mpr ⟨c.bulk xs,xs⟩)

variable {ls : List ConLeche.Name} {n : Nat}

theorem recType_move (lit : LiteralMoves Q s s') (stage : StageMoves Q Γ Δ)
    (view : ViewMoves Q v v') (read : RecTypeAt s ⟨Γ,ps,v⟩ ls n e t)
    (left : Fits Q e) (right : Fits Q t) : RecTypeAt s' ⟨Δ,ps,v'⟩ ls n e t := by
  obtain ⟨closed,⟨u,typed⟩,xs,a,ys,b,first,second,domains,rest⟩ := read
  obtain ⟨fx,fa⟩ := left.openPis first
  obtain ⟨fy,fb⟩ := right.openPis second
  refine ⟨closed,⟨u,(infer_move lit stage view typed left).1⟩,xs,a,ys,b,first,second,?_,
    stream_move lit stage view rest fa fb⟩
  intro j hj
  obtain ⟨x,y,hx,hy,cmp⟩ := domains j hj
  exact ⟨x,y,hx,hy,stream_move lit stage view cmp (fx x (List.mem_of_getElem? hx)).fvarType
    (fy y (List.mem_of_getElem? hy)).fvarType⟩

theorem rule_move (lit : LiteralMoves Q s s') (stage : StageMoves Q Γ Δ)
    (view : ViewMoves Q v v') (read : RuleAgreeAt s ⟨Γ,ps,v⟩ ls e t)
    (left : Fits Q e) (right : Fits Q t) : RuleAgreeAt s' ⟨Δ,ps,v'⟩ ls e t := by
  obtain ⟨closed,a,b,check,gen,types,terms⟩ := read
  obtain ⟨ha,fa⟩ := infer_move lit stage view check left
  obtain ⟨hb,fb⟩ := infer_move lit stage view gen right
  exact ⟨closed,a,b,ha,hb,stream_move lit stage view types fa fb,
    stream_move lit stage view terms left right⟩

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.recType_move
#print axioms VLean.EndToEnd.Selection.Nested.rule_move
