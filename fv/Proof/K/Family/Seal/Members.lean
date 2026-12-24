import Proof.K.Family.Seal.Rows
import Proof.K.Nested.Header.Chain

/-! The member rows of a sealed block.

The seal provides the state of its block at member 0, and each member row
turns the state at its index into the state at the next one. A rank has one
seal, so by induction on the index one row at most provides a state at a
given rank and index, and by the balance of the bus one row at most requests
it. The state that the seal requests is therefore reached from its own first
state by one member row for each index below the number of members. -/

set_option autoImplicit false
namespace VLean.K.Family.Seal
open Swirl Expressions
open LevelNorm (Member natural)
open Nested.Header (Site Emits provided_of_requested request_unique)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- The values of a row at the listed columns. -/
def valuesAt (r : Frame) (cols : List Nat) : List F := cols.map (cell r.cur)

/-- A state of the member chain: the block context, the index of the next
member, the number of constructors so far, their axiom set, whether a
recursive one occurred, whether all are erasable, and the running digest of
the member specifications. -/
structure State where
  context : List F
  index : F
  offset : F
  axioms_ : F
  recursive : F
  erasable : F
  spec : List F

def State.message (s : State) : List F :=
  s.context ++ [s.index, s.offset, s.axioms_, s.recursive, s.erasable] ++ s.spec

/-- The admission rank is component 12 of the block context. -/
def State.rank (s : State) : Option F := s.context[12]?

def initial (r : Frame) : State :=
  ⟨valuesAt r sealContext, 0, 0, 0, 0, 1, valuesAt r (List.range' 109 8)⟩

def final (r : Frame) : State :=
  ⟨valuesAt r sealContext, cell r.cur 23, cell r.cur 43, cell r.cur 122, cell r.cur 120, cell r.cur 121,
    valuesAt r (List.range' 101 8)⟩

def before (r : Frame) : State :=
  ⟨valuesAt r memberContext, cell r.cur 89, cell r.cur 216, cell r.cur 446, cell r.cur 444, cell r.cur 445,
    valuesAt r (List.range' 436 8)⟩

def after (r : Frame) : State :=
  ⟨valuesAt r memberContext, 1 + cell r.cur 89, cell r.cur 66 + cell r.cur 216, cell r.cur 457,
    cell r.cur 406 + cell r.cur 444 + cell r.cur 455 * (-1), cell r.cur 456, valuesAt r (List.range' 447 8)⟩

private theorem message_inj {s t : State} (length : s.context.length = t.context.length)
    (h : s.message = t.message) : s = t := by
  have both := List.append_inj ((List.append_assoc _ _ _).symm.trans (h.trans (List.append_assoc _ _ _))) length
  have rest := both.2
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at rest
  obtain ⟨_, _, _, _, _, _, _⟩ := s
  obtain ⟨_, _, _, _, _, _, _⟩ := t
  simp only [State.mk.injEq]
  exact ⟨both.1, rest⟩

/-- The site provides this state. -/
def Provided (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (x : State) (s : Site) : Prop :=
  Emits key params pvs traces s ((73, x.message), -1)

/-- The site requests this state. -/
def Taken (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (x : State) (s : Site) : Prop :=
  Emits key params pvs traces s ((73, x.message), 1)

theorem seal_provides (checked : checkInventory key = true) {j : Nat} {r : Frame}
    (h : Row key params pvs traces events group j r) :
    Provided key params pvs traces (initial r) ⟨213, j, 304⟩ := by
  have give := Row.emits (x := startPort) h checked (by decide)
  have live : cell r.cur 4 = 1 := h.active.live
  simp only [emit, startPort, total, live] at give
  exact give

theorem seal_takes (checked : checkInventory key = true) {j : Nat} {r : Frame}
    (h : Row key params pvs traces events group j r) :
    Taken key params pvs traces (final r) ⟨213, j, 306⟩ := by
  have take := Row.emits (x := endPort) h checked (by decide)
  have live : cell r.cur 4 = 1 := h.active.live
  simp only [emit, endPort, total, live] at take
  exact take

theorem member_takes (checked : checkInventory key = true) {j : Nat} {r : Frame}
    (h : Row key params pvs traces events member j r) :
    Taken key params pvs traces (before r) ⟨212, j, 82⟩ := by
  have take := Row.emits (x := takePort) h checked (by decide)
  have live : cell r.cur 0 = 1 := h.active.live
  simp only [emit, takePort, total, live] at take
  exact take

theorem member_provides (checked : checkInventory key = true) {j : Nat} {r : Frame}
    (h : Row key params pvs traces events member j r) :
    Provided key params pvs traces (after r) ⟨212, j, 85⟩ := by
  have give := Row.emits (x := nextPort) h checked (by decide)
  have live : cell r.cur 0 = 1 := h.active.live
  simp only [emit, nextPort, total, live] at give
  exact give

/-- A provided state is the first state of a seal or the next state of a
member. -/
theorem Provided.origin {x : State} {s : Site} (h : Provided key params pvs traces x s)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (length : x.context.length = 22) :
    (∃ r, s = ⟨213, s.row, 304⟩ ∧ Row key params pvs traces events group s.row r ∧ x = initial r) ∨
      ∃ r, s = ⟨212, s.row, 85⟩ ∧ Row key params pvs traces events member s.row r ∧ x = after r := by
  obtain ⟨p, among, r, site, row, eq⟩ := port_of_event batch checked h (by decide)
  have msg : _ = x.message := congrArg (fun e : Event => e.1.2) eq
  have count := congrArg Prod.snd eq
  have live := row.active.live
  simp only [ports, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl
  · exact .inl ⟨r, site, row, (message_inj (t := initial r) length msg.symm)⟩
  · change cell r.cur 4 = 1 at live
    change cell r.cur 4 = -1 at count
    exact absurd (live.symm.trans count) (by decide)
  · change cell r.cur 0 = 1 at live
    change cell r.cur 0 = -1 at count
    exact absurd (live.symm.trans count) (by decide)
  · exact .inr ⟨r, site, row, (message_inj (t := after r) length msg.symm)⟩

theorem index_bound {j : Nat} {r : Frame} (h : Row key params pvs traces events member j r) :
    (cell r.cur 89).val < 2 ^ 28 :=
  h.active.natBound (by decide)

/-- One site at most provides a state at a rank and an index. -/
private def Once (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (q i : F) : Prop :=
  ∀ ⦃x x' : State⦄ ⦃s s' : Site⦄, x.context.length = 22 → x'.context.length = 22 →
    x.rank = some q → x'.rank = some q → x.index = i → x'.index = i →
    Provided key params pvs traces x s → Provided key params pvs traces x' s' → s = s'

private theorem Once.taken {q i : F} (once : Once key params pvs traces q i)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {x x' : State} {s s' : Site} (length : x.context.length = 22) (length' : x'.context.length = 22)
    (rank : x.rank = some q) (rank' : x'.rank = some q) (index : x.index = i) (index' : x'.index = i)
    (h : Taken key params pvs traces x s) (h' : Taken key params pvs traces x' s') : s = s' ∧ x = x' := by
  have single := chain_single batch checked
  obtain ⟨p, give⟩ := provided_of_requested batch single (by decide) h
  obtain ⟨p', give'⟩ := provided_of_requested batch single (by decide) h'
  cases once length length' rank rank' index index' give give'
  have same : x = x' := message_inj (length.trans length'.symm)
    (congrArg (fun e : Event => e.1.2) (Nested.Header.Emits.event_eq give give'))
  subst same
  exact ⟨request_unique batch single (by decide)
    (fun _ _ g g' => once length length' rank rank' index index' g g') h h', rfl⟩

private theorem once (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (q i : F) : Once key params pvs traces q i := by
  induction v : i.val generalizing i with
  | zero =>
    have start : ∀ {x : State} {s : Site}, x.context.length = 22 → x.index = i →
        Provided key params pvs traces x s → ∃ r, s = ⟨213, s.row, 304⟩ ∧
          Row key params pvs traces events group s.row r ∧ x = initial r := by
      intro x s length index h
      refine (h.origin batch checked length).resolve_right ?_
      rintro ⟨r, _, row, rfl⟩
      have := valAddOne (index_bound row)
      rw [show 1 + cell r.cur 89 = i from index, v] at this
      omega
    intro x x' s s' length length' rank rank' index index' h h'
    obtain ⟨r, site, row, rfl⟩ := start length index h
    obtain ⟨r', site', row', rfl⟩ := start length' index' h'
    have same : cell r.cur 90 = cell r'.cur 90 := Option.some.inj (rank.trans rank'.symm)
    rw [site, site', (seal_unique batch checked row row' same).1]
  | succ n ih =>
    have step : ∀ {x : State} {s : Site}, x.context.length = 22 → x.index = i →
        Provided key params pvs traces x s → ∃ r, s = ⟨212, s.row, 85⟩ ∧
          Row key params pvs traces events member s.row r ∧ x = after r ∧ (cell r.cur 89).val = n := by
      intro x s length index h
      rcases h.origin batch checked length with ⟨r, _, row, rfl⟩ | ⟨r, site, row, rfl⟩
      · have : i = 0 := index.symm
        rw [this] at v
        exact absurd v (by simp)
      · have := valAddOne (index_bound row)
        rw [show 1 + cell r.cur 89 = i from index] at this
        exact ⟨r, site, row, rfl, by omega⟩
    intro x x' s s' length length' rank rank' index index' h h'
    obtain ⟨r, site, row, rfl, at_⟩ := step length index h
    obtain ⟨r', site', row', rfl, at'⟩ := step length' index' h'
    have both := (ih _ at_).taken batch checked (x := before r) (x' := before r') length length' rank rank' rfl
      (Fin.ext (at'.trans at_.symm)) (member_takes checked row) (member_takes checked row')
    have same : s.row = s'.row := (congrArg Site.row both.1 :)
    rw [site, site', same]

/-- Two requests of a state at the same rank and index have the same site
and the same state. -/
theorem taken_once (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {x x' : State} {s s' : Site}
    (length : x.context.length = 22) (length' : x'.context.length = 22) (rank : x.rank = x'.rank)
    (index : x.index = x'.index) (h : Taken key params pvs traces x s)
    (h' : Taken key params pvs traces x' s') : s = s' ∧ x = x' := by
  obtain ⟨q, at_⟩ : ∃ q, x.rank = some q :=
    ⟨x.context[12]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  exact (once batch checked q x'.index).taken batch checked length length' at_ (rank ▸ at_) index rfl h h'

/-- One member row for each rank and index. -/
theorem member_unique (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j j' : Nat} {r r' : Frame}
    (h : Row key params pvs traces events member j r) (h' : Row key params pvs traces events member j' r')
    (rank : cell r.cur 372 = cell r'.cur 372) (index : cell r.cur 89 = cell r'.cur 89) :
    j = j' ∧ r = r' := by
  have same : j = j' := congrArg Site.row (taken_once batch checked (x := before r) (x' := before r') rfl rfl
    (congrArg some rank) index (member_takes checked h) (member_takes checked h')).1
  subst same
  exact ⟨rfl, h.frame_eq h' rfl⟩

/-! ## The chain of states -/

/-- Member rows that lead from the state `x` to the state `y`, in order. -/
inductive Path (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (x : State) : List (Nat × Frame) → State → Prop
  | nil : Path key params pvs traces events x [] x
  | snoc {ms : List (Nat × Frame)} {j : Nat} {r : Frame}
      (prior : Path key params pvs traces events x ms (before r))
      (row : Row key params pvs traces events member j r) :
      Path key params pvs traces events x (ms ++ [(j, r)]) (after r)

/-- Every requested state is reached from the first state of a seal. -/
theorem path_of_taken (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {x : State} {s : Site} (length : x.context.length = 22)
    (h : Taken key params pvs traces x s) :
    ∃ j r ms, Row key params pvs traces events group j r ∧
      Path key params pvs traces events (initial r) ms x := by
  induction v : x.index.val generalizing x s with
  | zero =>
    obtain ⟨p, give⟩ := provided_of_requested batch (chain_single batch checked) (by decide) h
    rcases Provided.origin give batch checked length with ⟨r, _, row, rfl⟩ | ⟨r, _, row, rfl⟩
    · exact ⟨_, r, [], row, .nil⟩
    · have := valAddOne (index_bound row)
      rw [show 1 + cell r.cur 89 = (after r).index from rfl, v] at this
      omega
  | succ n ih =>
    obtain ⟨p, give⟩ := provided_of_requested batch (chain_single batch checked) (by decide) h
    rcases Provided.origin give batch checked length with ⟨r, _, row, rfl⟩ | ⟨r, _, row, rfl⟩
    · exact absurd v (by simp [initial])
    · have := valAddOne (index_bound row)
      rw [show 1 + cell r.cur 89 = (after r).index from rfl] at this
      obtain ⟨j, r', ms, block, path⟩ := ih (x := before r) rfl (member_takes checked row)
        (show (cell r.cur 89).val = n by omega)
      exact ⟨j, r', _, block, path.snoc row⟩

theorem Path.context {x y : State} {ms : List (Nat × Frame)} (h : Path key params pvs traces events x ms y) :
    y.context = x.context := by
  induction h with
  | nil => rfl
  | snoc _ _ ih => exact ih

theorem Path.index {x y : State} {ms : List (Nat × Frame)} (h : Path key params pvs traces events x ms y)
    (zero : x.index = 0) : y.index.val = ms.length := by
  induction h with
  | nil => simp [zero]
  | snoc _ row ih =>
    rw [List.length_append]
    exact (valAddOne (index_bound row)).trans (congrArg (· + 1) ih)

/-- The rows of a path have the block's context and consecutive indices. -/
theorem Path.at {x y : State} {ms : List (Nat × Frame)} (h : Path key params pvs traces events x ms y)
    (zero : x.index = 0) {i j : Nat} {r : Frame} (at_ : ms[i]? = some (j, r)) :
    Row key params pvs traces events member j r ∧ (cell r.cur 89).val = i ∧
      valuesAt r memberContext = x.context := by
  induction h with
  | nil => simp at at_
  | @snoc ms j' r' prior row ih =>
    by_cases lt : i < ms.length
    · rw [List.getElem?_append_left lt] at at_
      exact ih at_
    · have eq : i = ms.length := by
        have := (List.getElem?_eq_some_iff.mp at_).1
        simp only [List.length_append, List.length_singleton] at this
        omega
      subst eq
      simp only [List.getElem?_concat_length, Option.some.injEq, Prod.mk.injEq] at at_
      obtain ⟨rfl, rfl⟩ := at_
      exact ⟨row, prior.index zero, prior.context⟩

/-- The member rows of a seal, one for each index below the length of the
block. A member row at the seal's rank is one of them. -/
structure Members (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (r : Frame) (ms : List (Nat × Frame)) : Prop where
  path : Path key params pvs traces events (initial r) ms (final r)
  length : ms.length = (cell r.cur 23).val
  complete : ∀ {j r'}, Row key params pvs traces events member j r' → cell r'.cur 372 = cell r.cur 90 →
    ms[(cell r'.cur 89).val]? = some (j, r')

theorem members_of_seal (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j : Nat} {r : Frame}
    (block : Row key params pvs traces events group j r) :
    ∃ ms, Members key params pvs traces events r ms := by
  obtain ⟨j', r', ms, block', path⟩ := path_of_taken batch checked rfl (seal_takes checked block)
  have same : cell r'.cur 90 = cell r.cur 90 :=
    (Option.some.inj (congrArg (fun x : List F => x[12]?) path.context)).symm
  obtain ⟨rfl, rfl⟩ := seal_unique batch checked block' block same
  refine ⟨ms, path, (path.index rfl).symm, ?_⟩
  intro i m row rank
  obtain ⟨j₂, r₂, front, block₂, reach⟩ := path_of_taken batch checked rfl (member_takes checked row)
  have at_ : cell m.cur 372 = cell r₂.cur 90 :=
    Option.some.inj (congrArg (fun x : List F => x[12]?) reach.context)
  obtain ⟨rfl, rfl⟩ := seal_unique batch checked block₂ block (at_.symm.trans rank)
  have len : (cell m.cur 89).val = front.length := reach.index rfl
  have total_ : (cell r₂.cur 23).val = ms.length := path.index rfl
  -- A member at or past the end would request the state that the seal requests.
  have lt : front.length < ms.length := by
    by_contra ge
    by_cases eq : (cell m.cur 89).val = (cell r₂.cur 23).val
    · have both := (taken_once batch checked (x := before m) (x' := final r₂) rfl rfl
        (congrArg some rank) (Fin.ext eq) (member_takes checked row) (seal_takes checked block)).1
      exact absurd (congrArg Site.air both) (by simp)
    · obtain ⟨⟨i', m'⟩, there⟩ : ∃ x, front[(cell r₂.cur 23).val]? = some x :=
        ⟨front[(cell r₂.cur 23).val]'(by omega), List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨row', index, context⟩ := reach.at rfl there
      have both := (taken_once batch checked (x := before m') (x' := final r₂) rfl rfl
        (congrArg (fun x : List F => x[12]?) context) (Fin.ext index)
        (member_takes checked row') (seal_takes checked block)).1
      exact absurd (congrArg Site.air both) (by simp)
  obtain ⟨⟨i', m'⟩, there⟩ : ∃ x, ms[front.length]? = some x :=
    ⟨ms[front.length], List.getElem?_eq_getElem lt⟩
  obtain ⟨row', index, context⟩ := path.at rfl there
  have rank' : cell m'.cur 372 = cell r₂.cur 90 :=
    Option.some.inj (congrArg (fun x : List F => x[12]?) context)
  obtain ⟨rfl, rfl⟩ := member_unique batch checked row row' (rank.trans rank'.symm)
    (Fin.ext (len.trans index.symm))
  rw [len, there]

/-- Every member row belongs to the block of a seal with the same context. -/
theorem seal_of_member (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j : Nat} {r : Frame}
    (row : Row key params pvs traces events member j r) :
    ∃ j' r', Row key params pvs traces events group j' r' ∧
      valuesAt r memberContext = valuesAt r' sealContext := by
  obtain ⟨j', r', _, block, path⟩ := path_of_taken batch checked rfl (member_takes checked row)
  exact ⟨j', r', block, path.context⟩

end VLean.K.Family.Seal
