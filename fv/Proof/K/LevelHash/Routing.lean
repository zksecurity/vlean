import Proof.K.ClosedExpr

/-! Routing and column inventories for the LevelHash, LevelsHash and
LevelChain buses in the exported K circuit. -/

set_option autoImplicit false
namespace VLean.K.LevelHash
open Swirl J0 ExportCore
local notation "c" => Swirl.Expr.cur

inductive Kind where
  | zero | param | succ | max | imax
  deriving DecidableEq

def Kind.code : Kind → Nat
  | .zero => 0
  | .param => 1
  | .succ => 2
  | .max => 3
  | .imax => 4

def Kind.output : Kind → Limbs
  | .zero => .params 0
  | .param => .row 8
  | .succ => .row 16
  | .max | .imax => .row 32

def Kind.count : Kind → Nat
  | .zero => 8
  | .param => 16
  | .succ => 24
  | .max | .imax => 40

inductive Route where
  | level (k : Kind)
  | chain
  | terminal
  deriving DecidableEq

def routes : List Route :=
  [.level .zero, .level .param, .level .succ, .level .max, .level .imax, .chain, .terminal]

def Route.air : Route → Nat
  | .level k => 65 + k.code
  | .chain | .terminal => 21

def Route.bus : Route → Nat
  | .level _ => 30
  | .terminal => 31
  | .chain => 32

def Route.count : Route → Nat
  | .level k => k.count
  | .chain => 52
  | .terminal => 53

def Route.gate : Route → Nat
  | .terminal => 11
  | _ => 0

def Route.message : Route → List Swirl.Expr
  | .level k => c 1 :: k.output.exprs
  | .terminal => c 1 :: (Limbs.row 20).exprs
  | .chain => c 1 :: c 8 :: (Limbs.row 20).exprs

def Route.provider (route : Route) : Interaction :=
  ⟨route.bus, route.message, .neg (c route.count), 0⟩

def minus (left right : Swirl.Expr) : Swirl.Expr :=
  .add left (.mul right (.lit (-1)))

def Route.off (route : Route) : Swirl.Expr :=
  .mul (minus (.lit 1) (c route.gate)) (c route.count)

def request (bus : Nat) (message : List Swirl.Expr) (gate : Swirl.Expr) : Interaction :=
  ⟨bus, message, gate, 1⟩

def levelStore := request 4 ((List.range' 1 7).map c) (c 0)
def arrayStore := request 6 ((List.range' 1 6).map c) (c 0)
def levelChild (id digest : Nat) (gate : Nat) :=
  request 30 (c id :: (Limbs.row digest).exprs) (c gate)
def prefixRequest := request 32 (c 3 :: c 8 :: (Limbs.row 36).exprs) (c 7)

def scalarStep (tag : F) (col out : Nat) (gate : Swirl.Expr) : Interaction :=
  request 2 (List.replicate 8 (.lit 0) ++ [.lit tag, c col] ++ List.replicate 6 (.lit 0) ++
    (Limbs.row out).exprs) gate

def rowStep (left right out : Nat) (gate : Swirl.Expr) : Interaction :=
  request 2 ((Limbs.row left).exprs ++ (Limbs.row right).exprs ++
    (List.range 8).map (fun i => minus (c (out + i)) (c (left + i)))) gate

def hashRoute : ExportCore.Route := ⟨65, 0, 30, 1, 0, 0, .quotient 0⟩

def Kind.requests : Kind → List Interaction
  | .zero => [levelStore]
  | .param => [levelStore, scalarStep 5 3 8 (c 0)]
  | .succ => [levelStore, levelChild 3 8 0, hashRoute.seedStep 16 (.row 8) 16]
  | .max => binary 32
  | .imax => binary 48
where
  binary seed :=
    [levelStore, levelChild 3 8 0, levelChild 4 16 0,
      hashRoute.seedStep seed (.row 8) 24, rowStep 24 16 32 (c 0)]

def nilGate : Swirl.Expr := minus (c 0) (c 7)
def nonempty : Swirl.Expr := .sub (.mul (c 0) (c 2)) (c 7)
def terminalProduct : Swirl.Expr := .sub (.mul (c 0) (c 9)) (c 11)
def terminalLength : Swirl.Expr := .mul (c 0) (.mul (minus (c 8) (c 5)) (c 9))
def digestEq (gate : Swirl.Expr) (out : Nat) (i : Nat) : Swirl.Expr :=
  .mul gate (.sub (c (20 + i)) (c (out + i)))

def Kind.codeCheck (k : Kind) : Swirl.Expr :=
  .mul (c 0) (if k = .zero then c 2 else .sub (c 2) (.lit (Swirl.ofNat k.code)))

def Route.constraints (route : Route) : List Swirl.Expr :=
  route.off :: match route with
  | .level k => [k.codeCheck]
  | .terminal => [terminalProduct, terminalLength]
  | .chain =>
    nonempty :: (List.range 8).map (digestEq nilGate 12) ++ (List.range 8).map (digestEq (c 7) 44)

def Route.requests : Route → List Interaction
  | .level k => k.requests
  | .terminal => [arrayStore]
  | .chain => [arrayStore, scalarStep 6 8 12 nilGate, levelChild 4 28 7, prefixRequest,
      rowStep 36 28 44 (c 7)]

def Route.check (route : Route) (a : Air) : Bool :=
  a.interactions.contains route.provider && route.constraints.all a.zeros.contains &&
  route.requests.all a.interactions.contains &&
  Range.requestCountBit a.zeros (c 0)

def checkInventory (key : OracleCircuit) : Bool :=
  (key.circuit.airs.all fun a => a.interactions.all fun i =>
    !([30, 31, 32].contains i.bus) || (if i.weight == 1 then
      Range.requestCountBit a.zeros i.count else
      routes.any fun route => a.id == route.air && i == route.provider)) &&
  routes.all fun route => (key.circuit.airs[route.air]?).any route.check

private theorem Route.listed (route : Route) : route ∈ routes := by
  cases route with
  | level k => cases k <;> decide
  | chain | terminal => decide

private theorem classify {key : OracleCircuit} {a : Air} {i : Interaction}
    (checked : checkInventory key = true)
    (air : a ∈ key.circuit.airs) (reg : i ∈ a.interactions) (bus : [30, 31, 32].contains i.bus = true) :
    Range.requestCountBit a.zeros i.count = true ∨
      ∃ route : Route, a.id = route.air ∧ i = route.provider := by
  have inv := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 a air) i reg
  simp only [bus, Bool.not_true, Bool.false_or] at inv
  split at inv
  · exact .inl inv
  · obtain ⟨route, _, eq⟩ := List.any_eq_true.mp inv
    exact .inr ⟨route, by simpa only [Bool.and_eq_true, beq_iff_eq] using eq⟩

/-- An evaluated provider and the membership of its emitted events in the batch. -/
structure Provider (key : OracleCircuit) (params : Array F) (events : List Event)
    (route : Route) (a : Air) (r : Frame) (out : List Event) : Prop where
  airAt : key.circuit.airs[route.air]? = some a
  accepted : row a params r = some out
  included : ∀ e ∈ out, e ∈ events
  active : cell r.cur route.gate = 1

theorem Provider.shape {key : OracleCircuit} {params : Array F} {events : List Event}
    {route : Route} {a : Air} {r : Frame} {out : List Event}
    (p : Provider key params events route a r out) (checked : checkInventory key = true) :
    route.check a = true := by
  simpa only [p.airAt, Option.any_some] using
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 route route.listed

theorem Provider.polynomial {key : OracleCircuit} {params : Array F} {events : List Event}
    {route : Route} {a : Air} {r : Frame} {out : List Event} {e : Swirl.Expr}
    (p : Provider key params events route a r out) (checked : checkInventory key = true)
    (mem : e ∈ route.constraints) : total params r e = 0 := by
  have shape := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (p.shape checked)).1).1).2
  exact (row_total p.accepted).1 e (List.contains_iff_mem.mp (List.all_eq_true.mp shape e mem))

theorem Provider.send {key : OracleCircuit} {params : Array F} {events : List Event}
    {route : Route} {a : Air} {r : Frame} {out : List Event} {i : Interaction}
    (p : Provider key params events route a r out) (checked : checkInventory key = true)
    (mem : i ∈ route.requests) : emit params r i ∈ events := by
  have shape := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (p.shape checked)).1).2
  exact p.included _ (L.row_emit p.accepted
    (List.contains_iff_mem.mp (List.all_eq_true.mp shape i mem)))

theorem provider_of_request {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {bus : Nat} {message : List F}
    (batch : Expressions.Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (busKind : [30, 31, 32].contains bus = true) (sent : ((bus, message), (1 : F)) ∈ events) :
    ∃ route a r out, Provider key params events route a r out ∧
      route.bus = bus ∧ route.message.map (total params r) = message := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
  have internal : bus ≠ 2 := by rintro rfl; contradiction
  obtain ⟨m, hm, notZero, notOne⟩ :=
    Stores.match_local balanced (Generated.event_bound layout batch.evaluation) boundaryBus internal sent
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, registered, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  have busEq : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  rcases classify checked (List.mem_of_getElem? airAt) registered (busEq ▸ busKind) with
    bit | ⟨route, idAt, rfl⟩
  · have count := Range.requestCountBit_sound bit (row_total accepted).1
    rw [show total params (frameAt trace pv j) it.count = m from congrArg Prod.snd eq] at count
    exact (count.elim notZero notOne).elim
  · have indexEq := (HeightLimit.covers_at cover airAt).1.symm.trans idAt
    subst index
    obtain ⟨out', accepted', included⟩ :=
      Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
    have same := Option.some.inj (accepted'.symm.trans accepted)
    subst out'
    let r := frameAt trace pv j
    have shape := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 route route.listed
    simp only [airAt, Option.any_some, Route.check, Bool.and_eq_true] at shape
    have off := (row_total accepted).1 route.off (List.contains_iff_mem.mp
      (List.all_eq_true.mp shape.1.1.2 route.off (by simp [Route.constraints])))
    have nonzero : cell r.cur route.count ≠ 0 := by
      intro z
      apply notZero
      have count : -cell r.cur route.count = m := congrArg Prod.snd eq
      rw [z] at count
      exact count.symm
    have active : cell r.cur route.gate = 1 := by
      simp only [Route.off, minus, total] at off
      have h := ((babyBear_mul_eq_zero _ _).mp off).resolve_right nonzero
      grind
    exact ⟨route, a, r, out, ⟨airAt, accepted, included, active⟩, busEq,
      congrArg (fun e : Event => e.1.2) eq⟩

end VLean.K.LevelHash
