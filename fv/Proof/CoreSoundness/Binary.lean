import Proof.CoreSoundness.PrimitiveValues
import ConLeche.Model.NatStep
set_option autoImplicit false
namespace VLean.CoreSoundness.Natural
open ConLeche ConLeche.Model ConLeche.Model.Rules ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

-- The circuit's two paths meet at a common reduct. Their arguments therefore
-- denote the literal values whenever the primitive application is observable.
theorem binarySound {V : Type _} [ConLeche.SetTheory V] {env : Env} (m : EnvModel V env)
    {φ : Name → Nat} {d x y : Nat} {a b out : ConLeche.Expr} {c : Name}
    (op : c ∈ ConLeche.Rules.natBinOpNames) (stored : (env.find? c).isSome = true)
    (left : DefEqSem m.M φ d a (.lit (.natVal x))) (right : DefEqSem m.M φ d b (.lit (.natVal y)))
    (result : natOpResult c x y = some out) :
    RedSem m.M φ d (.app (.app (.const c []) a) b) out := by
  intro frame
  have shape := natOpResult_shape result
  have closed : Frame d out ∧ ∀ e, LeavesSub out e := by
    rcases shape with ⟨k,rfl⟩ | ⟨bn,rfl⟩ <;>
      exact frame_atom (by simp [ConLeche.Expr.fvarLeaves]) (by simp [ConLeche.Expr.WScoped])
        (by simp [ConLeche.Expr.looseBVarsBounded])
  refine ⟨closed.1,closed.2 _,fun σ ok wd nonpoint => ?_⟩
  rw [WD_app,WD_app] at wd
  obtain ⟨⟨_,ha,ap₁⟩,hb,ap₂⟩ := wd
  simp only [eval_app,eval_const,List.map_nil] at ap₁ ap₂ nonpoint ⊢
  obtain ⟨sup,b₁,b₂,X,head⟩ := natOpHeadS_of m op stored
  have ne₁ : app (m.M c []) (eval m.M φ σ ρ₀ a) ≠ pt := fun h => nonpoint (by rw [h,app_pt])
  have ne₀ : m.M c [] ≠ pt := fun h => ne₁ (by rw [h,app_pt])
  have pos : b₁ ≠ 0 := fun h => ne₀ (eq_pt_of_mem_piR_zero (h ▸ head))
  have mem := arg_mem_of_head ap₁ ne₁ head
  have eq₁ := commonNat m sup left (Frame.app (Frame.app frame).1).2 σ
    (ok.of_subset (LeavesSub.trans LeavesSub.app_arg LeavesSub.app_fn)) ha mem
  have eq₂ := commonNat m sup right (Frame.app frame).2 σ (ok.of_subset LeavesSub.app_arg) hb
    (arg_mem_of_head ap₂ nonpoint (app_mem_piR_pos pos head mem))
  rw [eq₁] at ap₁
  rw [eq₁,eq₂] at ap₂ ⊢
  have heads := m.laws.nat_heads sup
  obtain ⟨hz,hs,hN⟩ := heads
  exact natOpRowS_of m φ (wa := .lit (.natVal x)) (wb := .lit (.natVal y)) op stored rfl rfl result
    ⟨⟨trivial,(natLit_facts hz hs hN x).1,ap₁⟩,(natLit_facts hz hs hN y).1,ap₂⟩

end VLean.CoreSoundness.Natural
