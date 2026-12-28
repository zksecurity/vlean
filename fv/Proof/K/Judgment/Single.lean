import Proof.K.Judgment.Reduction

/-! A singleton substitution opens each of the lambda and let bodies in
AIRs 141, 150, 163 and 164. The nil and snoc requests must refer to the
same array, and the argument must be the one selected by the rule. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Rule
open Swirl Core Core.Families Expressions JudgmentRouting
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

def single (args nil value : Nat) : List Requirement :=
  [.request 5 (List.range' nil 7) (c 0), .request 5 (List.range' args 7) (c 0),
    equalWhen 0 (nil+1) (k 0), equalWhen 0 (args+1) (k 1),
    equalWhen 0 (args+2) (c nil), equalWhen 0 (args+3) (c value)]

def openBody (body args result : Nat) : Interaction :=
  ⟨10, [c body, c args, k 0, c result], c 0, 1⟩

def letAt (i ty value body : Nat) : List Requirement :=
  [equalWhen 0 (i+1) (k 7), equalWhen 0 (i+2) (c ty),
    equalWhen 0 (i+3) (c value), equalWhen 0 (i+4) (c body)]

def beta : Layout where
  air := 163
  left := 35
  right := 44
  rank := 69
  reads := appAt 35 53 10 ++ single 19 62 10 ++
    [record 53, equalWhen 0 54 (k 5), equalWhen 0 55 (c 1), equalWhen 0 56 (c 26)]
  inst := [openBody 26 19 44]

def zeta : Layout where
  air := 164
  left := 26
  right := 35
  rank := 60
  reads := letAt 26 1 51 17 ++ single 10 44 51
  inst := [openBody 17 10 35]

def inferLet : Layout where
  air := 150
  left := 44
  right := 10
  rank := 69
  reads := letAt 44 1 60 26 ++ single 19 53 60 ++
    [.request 19 [35,10,74] (c 0), smaller 69 74]
  inst := [openBody 26 19 35]

def checkSingle (key : OracleCircuit) : Bool :=
  beta.matches key && zeta.matches key && inferLet.matches key

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {l : Layout} {r : Frame} {d : Decoders} {Γ : Context}
  {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
  {x y rank : F}

theorem Active.open_single (h : Active l params events r)
    (store : Application.Store key params pvs heights traces events d)
    (inst : Application.ReadsInst d traces events) {args nil value body result : Nat}
    (sites : ∀ req ∈ single args nil value, req ∈ l.reqs)
    (request : openBody body args result ∈ l.inst) :
    Inst (readExpr d traces (cell r.cur body)) [readExpr d traces (cell r.cur value)] 0
      (readExpr d traces (cell r.cur result)) := by
  have array (n : Nat) (req : Requirement.request 5 (List.range' n 7) (c 0) ∈ l.reqs) :
      ((5, [cell r.cur n, cell r.cur (n+1), cell r.cur (n+2), cell r.cur (n+3),
        cell r.cur (n+4), cell r.cur (n+5), cell r.cur (n+6)]), (1 : F)) ∈ events :=
    h.checked.requestAt req h.checked.live
  have unique := store.singleton (array nil (sites _ (by simp [single])))
    (array args (sites _ (by simp [single])))
    (h.col (v := k 0) (sites _ (by simp [single])))
    (h.col (v := k 1) (sites _ (by simp [single])))
    (h.col (v := c nil) (sites _ (by simp [single])))
  have last : cell r.cur (args+3) = cell r.cur value :=
    h.col (v := c value) (sites _ (by simp [single]))
  rw [last] at unique
  have sent : ((10, [cell r.cur body, cell r.cur args, 0, cell r.cur result]), (1 : F)) ∈ events := by
    simpa only [emit, openBody, List.map_cons, List.map_nil, total, h.checked.live] using h.extra _ request
  have derivation := inst sent
  rw [unique] at derivation
  exact derivation

theorem Active.letExpr (h : Active l params events r)
    (store : Application.Store key params pvs heights traces events d)
    {ty value body : Nat} (sites : ∀ req ∈ letAt l.left ty value body, req ∈ l.reqs) :
    readExpr d traces (cell r.cur l.left) = .letE (readExpr d traces (cell r.cur ty))
      (readExpr d traces (cell r.cur value)) (readExpr d traces (cell r.cur body)) := by
  have sent := (h.expr (i := l.left) (by simp [Layout.reqs])).fields
  obtain ⟨row, eq, ht, hx, hy, hz⟩ := store.batch.unit_constructor store.expressions store.agrees sent
  have tag : cell r.cur (l.left+1) = 7 := h.col (v := k 7) (sites _ (by simp [letAt]))
  have a : cell r.cur (l.left+2) = cell r.cur ty := h.col (v := c ty) (sites _ (by simp [letAt]))
  have v : cell r.cur (l.left+3) = cell r.cur value := h.col (v := c value) (sites _ (by simp [letAt]))
  have b : cell r.cur (l.left+4) = cell r.cur body := h.col (v := c body) (sites _ (by simp [letAt]))
  simpa [construct, ht, hx, hy, hz, tag, a, v, b] using eq

theorem red_beta (inventory : checkSingle key = true)
    (routing : Routing key params pvs traces events)
    (store : Application.Store key params pvs heights traces events d)
    (inst : Application.ReadsInst d traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x,y,rank])
    (selected : route.air = 163) :
    Red Γ.1 Γ.2 (readExpr d traces x) (readExpr d traces y) := by
  simp only [checkSingle, Bool.and_eq_true] at inventory
  obtain ⟨h, rfl, rfl, _⟩ := of_provider (l := beta) inventory.1.1 routing provider selected
    (by decide) (by
      intro t listed air
      have m : t ∈ routes.filter (fun u => u.air == 163) :=
        List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr air⟩
      change t ∈ [_] at m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨rfl, rfl⟩)
  let r := frameAt trace pv j
  have app := h.app store (i := beta.left) (fn := 53) (arg := 10) (by decide)
    (by intro req mem; simp only [beta] at mem; simp [Layout.reqs, beta, mem])
  have lambda : readExpr d traces (cell r.cur 53) =
      .lam (readExpr d traces (cell r.cur 1)) (readExpr d traces (cell r.cur 26)) := by
    obtain ⟨row, eq, ht, hx, hy⟩ := store.read_ctor (h.expr (i := 53) (by decide)).fields
    have tag : cell r.cur 54 = 5 := h.col (v := k 5) (by decide)
    have dom : cell r.cur 55 = cell r.cur 1 := h.col (v := c 1) (by decide)
    have body : cell r.cur 56 = cell r.cur 26 := h.col (v := c 26) (by decide)
    change cell row 9 = cell r.cur 54 at ht
    change cell row 10 = cell r.cur 55 at hx
    change cell row 11 = cell r.cur 56 at hy
    simpa [construct, ht, hx, hy, tag, dom, body] using eq
  have opened := h.open_single store inst (args := 19) (nil := 62) (value := 10)
    (body := 26) (result := 44) (by intro req mem; simp [Layout.reqs, beta, mem]) (by decide)
  have closed := h.closed store
  rw [app, lambda] at closed ⊢
  exact Recursive.baseFull (.red_beta _ _ _ _ opened closed)

theorem red_zeta (inventory : checkSingle key = true)
    (routing : Routing key params pvs traces events)
    (store : Application.Store key params pvs heights traces events d)
    (inst : Application.ReadsInst d traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x,y,rank])
    (selected : route.air = 164) :
    Red Γ.1 Γ.2 (readExpr d traces x) (readExpr d traces y) := by
  simp only [checkSingle, Bool.and_eq_true] at inventory
  obtain ⟨h, rfl, rfl, _⟩ := of_provider (l := zeta) inventory.1.2 routing provider selected
    (by decide) (by
      intro t listed air
      have m : t ∈ routes.filter (fun u => u.air == 164) :=
        List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr air⟩
      change t ∈ [_] at m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨rfl, rfl⟩)
  have term := h.letExpr store (ty := 1) (value := 51) (body := 17)
    (by intro req mem; simp only [zeta] at mem; simp [Layout.reqs, zeta, mem])
  have opened := h.open_single store inst (args := 10) (nil := 44) (value := 51)
    (body := 17) (result := 35) (by intro req mem; simp [Layout.reqs, zeta, mem]) (by decide)
  have closed := h.closed store
  rw [term] at closed ⊢
  exact Recursive.baseFull (.red_zeta _ _ _ _ opened closed)

theorem infer_let (inventory : checkSingle key = true)
    (routing : Routing key params pvs traces events)
    (store : Application.Store key params pvs heights traces events d)
    (inst : Application.ReadsInst d traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 19 [x,y,rank])
    (selected : route.air = 150)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Infer Γ.1 Γ.2 (readExpr d traces x) (readExpr d traces y) := by
  obtain ⟨h, rfl, rfl, rfl⟩ := of_provider (l := inferLet)
    (Bool.and_eq_true_iff.mp inventory).2 routing provider selected (by decide) (by
      intro t listed air
      have m : t ∈ routes.filter (fun u => u.air == 150) :=
        List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr air⟩
      change t ∈ [_] at m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨rfl, rfl⟩)
  have term := h.letExpr store (ty := 1) (value := 60) (body := 26)
    (by intro req mem; simp only [inferLet] at mem; simp [Layout.reqs, inferLet, mem])
  have opened := h.open_single store inst (args := 19) (nil := 53) (value := 60)
    (body := 26) (result := 35) (by intro req mem; simp [Layout.reqs, inferLet, mem]) (by decide)
  have sent := h.checked.requestAt (gate := c 0) (bus := 19) (cols := [35,10,74])
    (by decide) h.checked.live
  let r := frameAt trace pv j
  obtain ⟨lt, p⟩ := h.descent routing (bus := 19) (child := 74)
    (pre := [cell r.cur 35, cell r.cur 10]) (by decide) sent (by decide)
  have closed := h.closed store
  rw [term] at closed ⊢
  exact Recursive.baseFull (.infer_let _ _ _ _ _ opened (ih.infer lt p) closed)

end VLean.K.Judgment.Rule
