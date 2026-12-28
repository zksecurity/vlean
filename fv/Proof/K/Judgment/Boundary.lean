import Proof.K.Judgment.Setup
import Proof.K.ExportCore

/-! Binding of expression judgments across K batches. An import and an
export use different local indices and ranks. The fact kind and ordered
operand digests must agree when their addresses agree in a good log. -/

set_option autoImplicit false
namespace VLean.K.Judgment
open Swirl J0 ExportCore

def Opens (log : Log) (kind : Nat) (left right address : Digest) : Prop :=
  kind ∈ [1, 2, 3, 4] ∧ ∃ fact,
    Absorb log zero [factHeader kind, left, right] fact ∧ Hash log 57 [fact] address

theorem Opens.unique {log : Log} {i j : Nat} {l r l' r' addr : Digest}
    (good : ¬Bad log) (a : Opens log i l r addr) (b : Opens log j l' r' addr) :
    i = j ∧ l = l' ∧ r = r' := by
  obtain ⟨ki, f, fa, ha⟩ := a
  obtain ⟨kj, g, fb, hb⟩ := b
  have eq := (List.cons.inj (Hash.unique good ha hb).2).1
  subst g
  have fields := congrArg List.reverse (Chain.unique good (fa.chain .start) (fb.chain .start))
  simp only [List.append_nil, List.reverse_reverse, List.cons.injEq, and_true] at fields
  have tag : ofNat i = ofNat j := (List.cons.inj (List.cons.inj fields.1).2).1
  have val := congrArg Fin.val tag
  change i % 2013265921 = j % 2013265921 at val
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ki kj
  rw [Nat.mod_eq_of_lt (by omega : i < 2013265921), Nat.mod_eq_of_lt (by omega : j < 2013265921)] at val
  exact ⟨val, fields.2⟩

/-- The state offsets differ by one on the DefEq import, which also
publishes the strict judgment in non-strict mode. -/
structure Layout where
  air : Nat
  kind : Nat
  left : Nat
  state : Nat
  deriving DecidableEq

def layouts : List Layout :=
  [⟨36,1,2,42⟩, ⟨37,1,7,47⟩, ⟨38,2,2,42⟩, ⟨39,2,7,47⟩,
   ⟨40,3,2,42⟩, ⟨41,3,7,47⟩, ⟨42,4,2,43⟩, ⟨43,4,7,47⟩]

def Layout.route (b : Layout) : Route :=
  ⟨b.air, 0, 0, 1, 0, 0, .chain 0 (.row (b.state + 16)) (.params 304) (.params 352) (b.state + 24)⟩

def Layout.operand (id start : Nat) : Interaction :=
  ⟨118, .cur id :: .cur start :: (Limbs.row (start + 1)).exprs, .cur 0, 1⟩

/-- Exports ask for the local judgment at its rank. DefEq requires eager mode. -/
def Layout.request (b : Layout) : Interaction :=
  ⟨17 + b.kind, [.cur 7, .cur 8] ++ (if b.kind = 4 then [.lit 1] else []) ++ [.cur 2],
    .cur 0, 1⟩

def Layout.interactions (b : Layout) : List Interaction :=
  [operand b.left (b.left + 18), operand (b.left + 1) (b.left + 29),
   b.route.seedStep (factSeed b.kind) (.row (b.left + 19)) b.state,
   b.route.rowStep b.state (.row (b.left + 30)),
   b.route.seedStep 256 (.row (b.state + 8)) (b.state + 16),
   b.route.headerStep (.row (b.state + 16)) (b.state + 24),
   b.route.rowStep (b.state + 24) (.params 304), b.route.rowStep (b.state + 32) (.params 352)] ++
  (if b.left = 2 then [⟨119, .cur 1 :: (Limbs.row (b.state + 40)).exprs, .neg (.cur 0), 1⟩] else [b.request])

def checkBoundary (key : OracleCircuit) : Bool :=
  layouts.all fun b =>
    match key.circuit.airs[b.air]? with
    | none => false
    | some a => a.id == b.air && b.interactions.all fun i => decide (i ∈ a.interactions)

def Layout.entry (b : Layout) (params : Array F) (r : Frame) : Entry :=
  ⟨rowDigest r (b.state + 16), paramDigest params 304, paramDigest params 352⟩

def Layout.Operands (b : Layout) (r : Frame) (events : List Event) : Prop :=
  ((118, cell r.cur b.left :: cell r.cur (b.left + 18) :: rowDigest r (b.left + 19)), (1 : F)) ∈ events ∧
  ((118, cell r.cur (b.left + 1) :: cell r.cur (b.left + 29) :: rowDigest r (b.left + 30)), (1 : F)) ∈ events

theorem Layout.opening {b : Layout} {key : OracleCircuit} {a : Air} {params : Array F}
    {r : Frame} {out events : List Event} {log : Log}
    (listed : b ∈ layouts) (checked : checkBoundary key = true)
    (air : key.circuit.airs[b.air]? = some a)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur 0 = 1) (setup : Setup params log) (compress : UnitCompressLogged log events) :
    b.Operands r events ∧
    Opens log b.kind (rowDigest r (b.left + 19)) (rowDigest r (b.left + 30)) (b.entry params r).address ∧
    Entry.Opens log (rowDigest r (b.state + 40)) (b.entry params r) ∧
    (b.left = 2 → ((119, cell r.cur 1 :: rowDigest r (b.state + 40)), (-1 : F)) ∈ events) := by
  have read_eq (x : Limbs) : x.read params r = x.exprs.map (total params r) := rfl
  have valid := List.all_eq_true.mp checked b listed
  simp only [air, Bool.and_eq_true] at valid
  have send (i : Interaction) (hi : i ∈ b.interactions) : emit params r i ∈ events :=
    included _ (L.row_emit accepted (of_decide_eq_true (List.all_eq_true.mp valid.2 i hi)))
  have kind : b.kind ∈ [1, 2, 3, 4] := by
    have inventory : layouts.all (fun e => decide (e.kind ∈ [1, 2, 3, 4])) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp inventory b listed)
  have f := setup.fact b.kind kind
  have gate : cell r.cur b.route.gateCol = 1 := live
  have left := logged_seedStep (factSeed b.kind) (.row (b.left + 19)) b.state f.negative
    compress gate (send _ (by simp [interactions]))
  have right := logged_rowStep b.state (.row (b.left + 30)) compress gate (send _ (by simp [interactions]))
  have addr := logged_seedStep 256 (.row (b.state + 8)) (b.state + 16) setup.address.negative
    compress gate (send _ (by simp [interactions]))
  have c0 := logged_seedStep 384 (.row (b.state + 16)) (b.state + 24) setup.core.negative
    compress gate (send _ (by simp [interactions, Route.headerStep]))
  have c1 := logged_rowStep (b.state + 24) (.params 304) compress gate (send _ (by simp [interactions]))
  have c2 := logged_rowStep (b.state + 32) (.params 352) compress gate (send _ (by simp [interactions]))
  simp only [read_row, read_params] at left right addr c0 c1 c2
  refine ⟨⟨?_, ?_⟩, ⟨kind, _, .step f.start (.step left (.step right .done)),
    .step setup.address.start (.step addr .done)⟩,
    .step setup.core.header (.step c0 (.step c1 (.step c2 .done))), ?_⟩
  · have h := send (operand b.left (b.left + 18)) (by simp [interactions])
    simpa only [emit, operand, List.map_cons, total, live, ← read_eq, read_row] using h
  · have h := send (operand (b.left + 1) (b.left + 29)) (by simp [interactions])
    simpa only [emit, operand, List.map_cons, total, live, ← read_eq, read_row] using h
  · intro isImport
    have h := send ⟨119, .cur 1 :: (Limbs.row (b.state + 40)).exprs, .neg (.cur 0), 1⟩
      (by simp [interactions, isImport])
    simpa only [emit, List.map_cons, total, live, ← read_eq, read_row] using h

end VLean.K.Judgment
