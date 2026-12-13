import Spec.Swirl.Expr

set_option autoImplicit false
namespace VLean.Swirl

def frameAt (rows : Trace) (pvs : Array F) (i : Nat) : Frame :=
  ⟨(rows[i]?).getD #[], (rows[(i + 1) % rows.size]?).getD #[], pvs,
    i == 0, i + 1 == rows.size⟩

/-- The ordered table calls performed by circuit evaluation. -/
def tableCall (c : Circuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (entry : Air × Option Trace) : Option (List Event) := do
  table entry.1 (← c.shapes[entry.1.id]?) params (← pvs[entry.1.id]?)
    (← heights[entry.1.id]?) entry.2

theorem evaluate_tables (c : Circuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (witness : List (Option Trace)) (es : List Event)
    (h : evaluate c params pvs heights witness = some es) :
    ∃ outputs, (c.airs.zip witness).mapM (tableCall c params pvs heights) = some outputs ∧
      outputs.flatten = es := by
  simp only [evaluate, Bool.and_eq_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, outputs, hm, he⟩ := h
  refine ⟨outputs, ?_, by simpa using he⟩
  change (c.airs.zip witness).mapM (fun x => tableCall c params pvs heights x) = some outputs
  simpa only [tableCall, Option.bind_eq_bind] using hm

theorem row_zero (a : Air) (params : Array F) (r : Frame) (es : List Event)
    (h : row a params r = some es) (e : Expr) (he : e ∈ a.zeros) :
    eval params r e = some 0 := by
  simp only [row, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, hg, _⟩ := h
  have hall : (a.zeros.all fun e => eval params r e == some 0) = true := by
    by_cases hn : (a.zeros.all fun e => eval params r e == some 0) = true
    · exact hn
    · simp [guard, hn] at hg
  exact beq_iff_eq.mp (List.all_eq_true.mp hall e he)

end VLean.Swirl
