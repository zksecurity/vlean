import Proof.K.Judgment.Boundary
import Proof.K.JudgmentRouting

/-! A rank-zero Check, Infer, Red or DefEq provider reads a specific earlier
entry. A DefEq import serves both modes from the same strict fact. -/

set_option autoImplicit false
namespace VLean.K.Judgment
open Swirl J0 JudgmentRouting

theorem Layout.imported {b : Layout} {key : OracleCircuit} {a : Air} {params : Array F}
    {r : Frame} {out events : List Event} {log : Log} {valid : Entry → Prop}
    (listed : b ∈ layouts) (isImport : b.left = 2) (checked : checkBoundary key = true)
    (air : key.circuit.airs[b.air]? = some a)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur 0 = 1) (setup : Setup params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (prior : ImportsBacked log valid events) :
    b.Operands r events ∧ valid (b.entry params r) ∧
    Opens log b.kind (ExportCore.rowDigest r (b.left + 19))
      (ExportCore.rowDigest r (b.left + 30)) (b.entry params r).address := by
  obtain ⟨operands, addr, core, occurrence⟩ :=
    b.opening listed checked air accepted included live setup compress
  have backed := prior.2 _ (occurrence isImport)
  exact ⟨operands, backed.read good core, addr⟩

/-- The left and right operand bounds come from bus 118. They are local
to the importing batch and are not part of the fact digest. -/
def Imported (log : Log) (valid : Entry → Prop) (events : List Event)
    (kind : Nat) (x y : F) : Prop :=
  ∃ (e : Entry) (left right : Digest) (lx ly : F),
    valid e ∧ Hash log 73 [] e.info ∧ Opens log kind left right e.address ∧
    ((118, x :: lx :: left), (1 : F)) ∈ events ∧
    ((118, y :: ly :: right), (1 : F)) ∈ events

private theorem from_layout {b : Layout} {key : OracleCircuit} {a : Air} {params : Array F}
    {r : Frame} {out events : List Event} {log : Log} {valid : Entry → Prop}
    (listed : b ∈ layouts) (isImport : b.left = 2) (checked : checkBoundary key = true)
    (air : key.circuit.airs[b.air]? = some a)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur 0 = 1) (setup : Setup params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (prior : ImportsBacked log valid events) :
    Imported log valid events b.kind (cell r.cur 2) (cell r.cur 3) := by
  obtain ⟨ops, backed, addr⟩ :=
    b.imported listed isImport checked air accepted included live setup compress good prior
  unfold Layout.Operands at ops
  rw [isImport] at ops addr
  exact ⟨_, _, _, _, _, backed, setup.info, addr, ops⟩

/-- The five zero-rank register layouts in the routed provider inventory. -/
def ImportMessage (log : Log) (valid : Entry → Prop) (events : List Event)
    (bus : Nat) (msg : List F) : Prop :=
  ∃ x y : F,
    (bus = 18 ∧ msg = [x,y,0] ∧ Imported log valid events 1 x y) ∨
    (bus = 19 ∧ msg = [x,y,0] ∧ Imported log valid events 2 x y) ∨
    (bus = 20 ∧ msg = [x,y,0] ∧ Imported log valid events 3 x y) ∨
    (bus = 21 ∧ (msg = [x,y,0,0] ∨ msg = [x,y,1,0]) ∧ Imported log valid events 4 x y)

theorem import_of_provider {key : OracleCircuit} {route : Route} {a : Air} {params : Array F}
    {pvs : List (Array F)} {traces : List (Option Trace)} {trace : Trace} {pv : Array F}
    {j : Nat} {out events : List Event} {bus : Nat} {msg : List F} {log : Log}
    {valid : Entry → Prop} (checked : checkBoundary key = true)
    (provider : ProviderRow key route a params pvs traces trace pv j out events bus msg)
    (imported : route.air ∈ [36,38,40,42]) (setup : Setup params log)
    (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (prior : ImportsBacked log valid events) :
    ImportMessage log valid events bus msg := by
  have selected : route ∈ routes.filter (fun t => decide (t.air ∈ [36,38,40,42])) :=
    List.mem_filter.mpr ⟨provider.listed, decide_eq_true imported⟩
  have casesRoute :
      route = ⟨36, 16, 18, [.cur 2, .cur 3, .lit 0], 90, .standalone 0⟩ ∨
      route = ⟨38, 16, 19, [.cur 2, .cur 3, .lit 0], 90, .standalone 0⟩ ∨
      route = ⟨40, 16, 20, [.cur 2, .cur 3, .lit 0], 90, .standalone 0⟩ ∨
      route = ⟨42, 8, 21, [.cur 2, .cur 3, .lit 0, .lit 0], 42, .standalone 0⟩ ∨
      route = ⟨42, 17, 21, [.cur 2, .cur 3, .lit 1, .lit 0], 91, .standalone 0⟩ := by
    change route ∈ [_, _, _, _, _] at selected
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using selected
  obtain ⟨m, _, _, received⟩ := provider.received
  have payload := congrArg Prod.fst received
  let r := frameAt trace pv j
  refine ⟨cell r.cur 2, cell r.cur 3, ?_⟩
  rcases casesRoute with rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨(congrArg Prod.fst payload).symm, (congrArg Prod.snd payload).symm,
      from_layout (b := ⟨36,1,2,42⟩) (by decide) rfl checked provider.airAt
        provider.accepted provider.included provider.live setup compress good prior⟩
  · exact .inr (.inl ⟨(congrArg Prod.fst payload).symm, (congrArg Prod.snd payload).symm,
      from_layout (b := ⟨38,2,2,42⟩) (by decide) rfl checked provider.airAt
        provider.accepted provider.included provider.live setup compress good prior⟩)
  · exact .inr (.inr (.inl ⟨(congrArg Prod.fst payload).symm, (congrArg Prod.snd payload).symm,
      from_layout (b := ⟨40,3,2,42⟩) (by decide) rfl checked provider.airAt
        provider.accepted provider.included provider.live setup compress good prior⟩))
  · exact .inr (.inr (.inr ⟨(congrArg Prod.fst payload).symm, .inl (congrArg Prod.snd payload).symm,
      from_layout (b := ⟨42,4,2,43⟩) (by decide) rfl checked provider.airAt
        provider.accepted provider.included provider.live setup compress good prior⟩))
  · exact .inr (.inr (.inr ⟨(congrArg Prod.fst payload).symm, .inr (congrArg Prod.snd payload).symm,
      from_layout (b := ⟨42,4,2,43⟩) (by decide) rfl checked provider.airAt
        provider.accepted provider.included provider.live setup compress good prior⟩))

end VLean.K.Judgment
