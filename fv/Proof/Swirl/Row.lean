import Spec.Swirl.Expr

set_option autoImplicit false
namespace VLean.Swirl

def cell (a : Array F) (i : Nat) : F := (a[i]?).getD 0

def total (params : Array F) (r : Frame) : Expr → F
  | .lit x => x
  | .param i => cell params i
  | .cur i => cell r.cur i
  | .next i => cell r.next i
  | .pv i => cell r.pv i
  | .first => if r.first then 1 else 0
  | .last => if r.last then 1 else 0
  | .transition => if r.last then 0 else 1
  | .add a b => total params r a + total params r b
  | .sub a b => total params r a - total params r b
  | .mul a b => total params r a * total params r b
  | .neg a => -total params r a

def emit (params : Array F) (r : Frame) (i : Interaction) : Event :=
  ((i.bus, i.message.map (total params r)), total params r i.count)

theorem eval_total (params : Array F) (r : Frame) (e : Expr) (v : F)
    (h : eval params r e = some v) : total params r e = v := by
  induction e generalizing v with
  | lit x => simpa [eval, total] using h
  | param i => simp [eval] at h; simp [total, cell, h]
  | cur i => simp [eval] at h; simp [total, cell, h]
  | next i => simp [eval] at h; simp [total, cell, h]
  | pv i => simp [eval] at h; simp [total, cell, h]
  | first => simpa [eval, total] using h
  | last => simpa [eval, total] using h
  | transition => simpa [eval, total] using h
  | add a b ih₁ ih₂ =>
    simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, hv⟩ := h
    change some _ = some v at hv
    simpa [total, ih₁ x hx, ih₂ y hy] using Option.some.inj hv
  | sub a b ih₁ ih₂ =>
    simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, hv⟩ := h
    change some _ = some v at hv
    simpa [total, ih₁ x hx, ih₂ y hy] using Option.some.inj hv
  | mul a b ih₁ ih₂ =>
    simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, hv⟩ := h
    change some _ = some v at hv
    simpa [total, ih₁ x hx, ih₂ y hy] using Option.some.inj hv
  | neg a ih =>
    simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, hv⟩ := h
    change some _ = some v at hv
    simpa [total, ih x hx] using Option.some.inj hv

private theorem mapM_total {α β : Type} (f : α → Option β) (g : α → β)
    (hf : ∀ x y, f x = some y → g x = y) (xs : List α) (ys : List β)
    (h : xs.mapM f = some ys) : ys = xs.map g := by
  induction xs generalizing ys with
  | nil => simpa using h.symm
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, zs, hz, he⟩ := h
    change some (y :: zs) = some ys at he
    simpa [hf x y hy, ih zs hz] using (Option.some.inj he).symm

theorem row_total {a : Air} {params : Array F} {r : Frame} {es : List Event}
    (h : row a params r = some es) :
    (∀ e ∈ a.zeros, total params r e = 0) ∧
      es = a.interactions.map (emit params r) := by
  simp only [row, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, hg, hm⟩ := h
  have hall : (a.zeros.all fun e => eval params r e == some 0) = true := by
    by_cases hn : (a.zeros.all fun e => eval params r e == some 0) = true
    · exact hn
    · simp [guard, hn] at hg
  constructor
  · intro e he
    exact eval_total params r e 0 (beq_iff_eq.mp (List.all_eq_true.mp hall e he))
  · apply mapM_total _ (emit params r) _ a.interactions es hm
    intro i event hi
    simp only [Option.bind_eq_some_iff] at hi
    obtain ⟨message, hmessage, count, hcount, hevent⟩ := hi
    have hmap := mapM_total (eval params r) (total params r)
      (fun e v h => eval_total params r e v h) i.message message hmessage
    change some ((i.bus, message), count) = some event at hevent
    simpa [emit, ← hmap, eval_total params r i.count count hcount] using Option.some.inj hevent

end VLean.Swirl
