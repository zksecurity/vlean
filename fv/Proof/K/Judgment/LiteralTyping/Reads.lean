import Proof.K.Judgment.LiteralTyping.Rows
import Proof.K.Judgment.Constants

/-! The unit bus facts read by a literal typing row, and what each pinned
declaration of such a row supplies. A member's ConstType fact comes from
`Constants.ReadsConstType` at the member's own rank. Its address observation
comes from the Address request for one signed setup digest. -/

set_option autoImplicit false
namespace VLean.K.Judgment.LiteralTyping
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The address determines the role of a slot once a declaration has
published its type. In particular a batch can omit unused pins. -/
def PublishedPin (params : Array F) (refs : References) (env : Environment)
    (start : Nat) (holds : Nat → Prop) : Prop :=
  ∀ {arity type rank}, env.constType (refs.slot (ExportCore.paramDigest params start))
    arity type rank → holds (refs.slot (ExportCore.paramDigest params start))

structure Pins (params : Array F) (refs : References) (env : Environment) : Prop where
  nat : PublishedPin params refs env 528 fun i => env.natAddress i = true
  zero : PublishedPin params refs env 560 fun i => env.natCtorAddress i = some false
  succ : PublishedPin params refs env 592 fun i => env.natCtorAddress i = some true
  string : PublishedPin params refs env 688 fun i => env.stringAddress i = some .stringType
  ofList : PublishedPin params refs env 720 fun i => env.stringAddress i = some .ofList
  char : PublishedPin params refs env 752 fun i => env.stringAddress i = some .charType
  charOfNat : PublishedPin params refs env 784 fun i => env.stringAddress i = some .charOfNat
  listNil : PublishedPin params refs env 816 fun i => env.stringAddress i = some .listNil
  listCons : PublishedPin params refs env 848 fun i => env.stringAddress i = some .listCons

structure ReadsPin (params : Array F) (d : Decoders) (events : List Event) (env : Environment)
    (start : Nat) (holds : Nat → Prop) : Prop where
  read : ∀ {id : F} {arity type rank},
    ((28, id :: ExportCore.paramDigest params start), (1 : F)) ∈ events →
    env.constType (d.slot id) arity type rank → holds (d.slot id)

theorem ReadsPin.of_reference {params : Array F} {d : Decoders} {events : List Event}
    {env : Environment} {refs : References} {start : Nat} {holds : Nat → Prop}
    (slot : ∀ {id : F} {address : J0.Digest}, ((28, id :: address), (1 : F)) ∈ events →
      refs.slot address = d.slot id)
    (pinned : PublishedPin params refs env start holds) :
    ReadsPin params d events env start holds := by
  constructor
  intro id arity type rank sent
  rw [← slot sent]
  exact pinned

/-- Parameter 528 starts the reserved address of `Nat`. -/
def ReadsNatPin (params : Array F) (d : Decoders) (env : Environment)
    (events : List Event) : Prop :=
  ReadsPin params d events env 528 fun slot => env.natAddress slot = true

/-- Parameters 560 and 592 start the reserved addresses of `Nat.zero` and
`Nat.succ`. Both literal rows read them. -/
structure ReadsNatCtorPins (params : Array F) (d : Decoders) (env : Environment)
    (events : List Event) : Prop where
  zero : ReadsPin params d events env 560 fun slot => env.natCtorAddress slot = some false
  succ : ReadsPin params d events env 592 fun slot => env.natCtorAddress slot = some true

/-- Parameters 688, 720, 784, 816 and 848 start the reserved addresses of
`String`, `String.ofList`, `Char.ofNat`, `List.nil` and `List.cons`. -/
structure ReadsStringPins (params : Array F) (d : Decoders) (env : Environment)
    (events : List Event) : Prop where
  string : ReadsPin params d events env 688 fun slot => env.stringAddress slot = some .stringType
  ofList : ReadsPin params d events env 720 fun slot => env.stringAddress slot = some .ofList
  charOfNat : ReadsPin params d events env 784 fun slot => env.stringAddress slot = some .charOfNat
  listNil : ReadsPin params d events env 816 fun slot => env.stringAddress slot = some .listNil
  listCons : ReadsPin params d events env 848 fun slot => env.stringAddress slot = some .listCons

/-- The type field of a unit slot record is the environment's type of that
slot, once the environment publishes that field as a type of the slot. A slot
which the context does not yet declare is unconstrained. -/
def ReadsSlotType (env : Environment) (d : Decoders) (traces : List (Option Trace))
    (events : List Event) : Prop :=
  ∀ {id kind u ty : F} {tail : List F} {arity rank : Nat},
    ((7, id :: kind :: u :: ty :: tail), (1 : F)) ∈ events →
    env.constType (d.slot id) arity (readExpr d traces ty) rank →
    env.slotType (d.slot id) = readExpr d traces ty

/-- An environment whose published types are its slot types satisfies the
slot type reads of every batch. -/
theorem ReadsSlotType.of_published {env : Environment} {d : Decoders}
    {traces : List (Option Trace)} {events : List Event}
    (published : ∀ slot arity type rank, env.constType slot arity type rank →
      env.slotType slot = type) : ReadsSlotType env d traces events :=
  fun _ declared => published _ _ _ _ declared

/-- A unit NatBounded request for an expression that the batch reads as a
natural literal. The literal's rounded word count is within the cap. -/
def ReadsNatBounded (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {e : F} {n : Nat}, ((102, [e]), (1 : F)) ∈ events →
    readExpr d traces e = .natLit n → natBounded n

/-- The unit reads of the four literal typing rows. -/
structure Reads (params : Array F) (d : Decoders) (env : Environment)
    (traces : List (Option Trace)) (events : List Event) : Prop where
  bounded : ReadsNatBounded d traces events
  nat : ReadsNatPin params d env events
  ctors : ReadsNatCtorPins params d env events
  strings : ReadsStringPins params d env events
  types : ReadsSlotType env d traces events

theorem Reads.of_pins {params : Array F} {d : Decoders} {events : List Event}
    {env : Environment} {refs : References} {traces : List (Option Trace)}
    (slot : ∀ {id : F} {address : J0.Digest}, ((28, id :: address), (1 : F)) ∈ events →
      refs.slot address = d.slot id)
    (pins : Pins params refs env) (types : ReadsSlotType env d traces events)
    (bounded : ReadsNatBounded d traces events) :
    Reads params d env traces events :=
  ⟨bounded, ReadsPin.of_reference slot pins.nat,
    ⟨.of_reference slot pins.zero, .of_reference slot pins.succ⟩,
    ⟨.of_reference slot pins.string, .of_reference slot pins.ofList,
     .of_reference slot pins.charOfNat, .of_reference slot pins.listNil,
     .of_reference slot pins.listCons⟩, types⟩

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {l : Rule.Layout} {m : Member}
  {s : Shape} {air : Nat}

theorem slotRow (batch : Batch key params pvs heights traces events) {id : F} {fields : List F}
    (sent : ((7, id :: fields), (1 : F)) ∈ events) :
    ∃ trace j, Stores.ReadAt traces .slot trace j id fields := by
  obtain ⟨_, balance, boundary⟩ := batch.balance
  obtain ⟨store, trace, j, bus, found⟩ :=
    Stores.lookup_of_evaluate batch.decoded batch.stores batch.evaluation balance boundary
      (by decide) sent
  have same : store = .slot := by cases store <;> simp [Stores.Store.bus] at bus ⊢
  subst store
  exact ⟨trace, j, found⟩

/-- An active row of a layout that registers this member. -/
structure Member.Active (m : Member) (l : Rule.Layout) (params : Array F)
    (events : List Event) (r : Frame) : Prop where
  row : Rule.Active l params events r
  reads : ∀ req ∈ m.reads l.rank, req ∈ l.reqs
  inst : ∀ it ∈ m.inst, it ∈ l.inst

theorem Member.Active.record (h : m.Active l params events r) :
    ((7, cell r.cur m.slot :: cell r.cur (m.slot + 1) :: cell r.cur (m.slot + 2) ::
      cell r.cur (m.slot + 3) :: L.cols r.cur (m.slot + 4) 20), (1 : F)) ∈ events :=
  h.row.checked.requestAt (bus := 7) (cols := List.range' m.slot 24) (gate := c 0)
    (h.reads _ (by simp [Member.reads])) h.row.checked.live

theorem Member.Active.address (h : m.Active l params events r) :
    ((28, cell r.cur m.slot :: ExportCore.paramDigest params m.pin), (1 : F)) ∈ events := by
  have sent := h.row.extra m.address (h.inst m.address (by simp [Member.inst]))
  simpa only [emit, Member.address, pinned, List.map_cons, List.map_map, Function.comp_def,
    total, h.row.checked.live, ExportCore.paramDigest] using sent

/-- The ConstType request, its strict descent below the conclusion and the
provider that matches it in the same balanced evaluation. -/
theorem Member.Active.premise (h : m.Active l params events r)
    (batch : Batch key params pvs heights traces events)
    (ranks : Constants.checkDeclarationRanks key = true) :
    ((24, [cell r.cur m.slot, m.arity, cell r.cur m.ty, cell r.cur m.rank]), (1 : F)) ∈ events ∧
    (cell r.cur m.rank).val < (cell r.cur l.rank).val ∧
    Ranks.MatchedProvider key params events 24
      [cell r.cur m.slot, m.arity, cell r.cur m.ty, cell r.cur m.rank] := by
  have sent : ((24, [cell r.cur m.slot, m.arity, cell r.cur m.ty, cell r.cur m.rank]),
      (1 : F)) ∈ events := by
    simpa only [emit, Member.premise, List.map_cons, List.map_nil, total,
      h.row.checked.live] using h.row.extra m.premise (h.inst m.premise (by simp [Member.inst]))
  obtain ⟨bound, provider⟩ := Constants.declaration_rank batch ranks sent
  have diff := h.row.checked.splitAt (gate := c 0) (value := Rule.gap l.rank m.rank)
    (lo := m.rank + 1) (hi := m.rank + 2)
    (h.reads _ (by simp [Member.reads, Rule.smaller])) h.row.checked.live
  exact ⟨sent, (Range.lt28 bound h.row.rank diff (by simp only [Rule.gap, total]; grind)).1,
    provider⟩

/-- The declaration fact at the member's own rank. The induction hypothesis
below the conclusion covers every rank below the member. -/
theorem Member.Active.constType (h : m.Active l params events r)
    (batch : Batch key params pvs heights traces events)
    (ranks : Constants.checkDeclarationRanks key = true)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur l.rank).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur l.rank).val) :
    Γ.1.constType (d.slot (cell r.cur m.slot)) m.arity.val
      (readExpr d traces (cell r.cur m.ty)) (cell r.cur m.rank).val := by
  obtain ⟨sent, lt, provider⟩ := h.premise batch ranks
  obtain ⟨_, _, found⟩ := slotRow batch h.record
  exact decl sent found provider lt ⟨fun lower => ih.check (lower.trans lt),
    fun lower => ih.infer (lower.trans lt), fun lower => ih.red (lower.trans lt),
    fun lower => ih.defeq (lower.trans lt)⟩

/-- `Rule::literal_member` for `Nat.zero` or `Nat.succ`. -/
theorem Member.Active.natCtorSlot (h : m.Active l params events r)
    (batch : Batch key params pvs heights traces events)
    (ranks : Constants.checkDeclarationRanks key = true)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur l.rank).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur l.rank).val)
    (arity : m.arity = 0) {succ : Bool}
    (pin : ReadsPin params d events Γ.1 m.pin fun slot => Γ.1.natCtorAddress slot = some succ) :
    NatCtorSlot Γ.1 succ := by
  have declared := h.constType batch ranks decl ih
  rw [arity] at declared
  exact ⟨_, _, _, pin.read h.address declared, declared⟩

/-- `Rule::literal_member` for a string constant. Its ConstType premise uses
the type field of the member's own slot record. -/
theorem Member.Active.stringSlot (h : m.Active l params events r)
    (batch : Batch key params pvs heights traces events)
    (ranks : Constants.checkDeclarationRanks key = true)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur l.rank).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur l.rank).val)
    (types : ReadsSlotType Γ.1 d traces events) (own : m.ty = m.slot + 3) {name : StringPin}
    (pin : ReadsPin params d events Γ.1 m.pin fun slot => Γ.1.stringAddress slot = some name) :
    StringSlot Γ.1 name m.arity.val := by
  have declared := h.constType batch ranks decl ih
  rw [own] at declared
  have stored := types h.record declared
  exact ⟨_, _, pin.read h.address declared, by rw [stored]; exact declared⟩

theorem Shape.member (h : Rule.Active (s.layout air) params events r) (listed : m ∈ s.members) :
    m.Active (s.layout air) params events r :=
  ⟨h, fun _ mem => List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨m, listed, mem⟩)),
    fun _ mem => List.mem_flatMap.mpr ⟨m, listed, mem⟩⟩

/-- The subject's store row carries the literal constructor of this shape. -/
theorem Shape.literal (h : Rule.Active (s.layout air) params events r)
    (store : Store key params pvs heights traces events d) :
    ∃ row : Array F, readExpr d traces (cell r.cur s.subject) =
      construct d (readExpr d traces) (cell r.cur s.subject) row ∧ cell row 9 = s.kind := by
  obtain ⟨row, eq, tag, _⟩ := store.read_ctor
    (h.expr (i := s.subject) (by simp [Shape.layout, Rule.Layout.reqs])).fields
  exact ⟨row, eq, tag.trans (h.col (v := k s.kind) (by simp [Shape.layout, Rule.Layout.reqs]))⟩

theorem Shape.natLiteral (h : Rule.Active (s.layout air) params events r)
    (store : Store key params pvs heights traces events d) (kind : s.kind = 9) :
    ∃ n, readExpr d traces (cell r.cur s.subject) = .natLit n := by
  obtain ⟨row, eq, tag⟩ := Shape.literal h store
  rw [kind] at tag
  exact ⟨_, by simpa [construct, tag, Primitive.Literal.expr] using eq⟩

theorem Shape.strLiteral (h : Rule.Active (s.layout air) params events r)
    (store : Store key params pvs heights traces events d) (kind : s.kind = 10) :
    ∃ str, readExpr d traces (cell r.cur s.subject) = .strLit str := by
  obtain ⟨row, eq, tag⟩ := Shape.literal h store
  rw [kind] at tag
  exact ⟨_, by simpa [construct, tag] using eq⟩

/-- The result is the pinned constant without universe arguments. -/
theorem Shape.result (h : Rule.Active (s.layout air) params events r)
    (store : Store key params pvs heights traces events d)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel) :
    readExpr d traces (cell r.cur 1) = .const (d.slot (cell r.cur s.constant.slot)) [] := by
  obtain ⟨row, eq, tag, slot, us⟩ := store.read_ctor
    (h.expr (i := 1) (by simp [Shape.layout, Rule.Layout.reqs])).fields
  have const : cell r.cur 2 = 3 := h.col (v := k 3) (by simp [Shape.layout, Rule.Layout.reqs])
  have head : cell r.cur 3 = cell r.cur s.constant.slot :=
    h.col (v := c s.constant.slot) (by simp [Shape.layout, Rule.Layout.reqs])
  have args : cell r.cur 4 = cell r.cur s.levels :=
    h.col (v := c s.levels) (by simp [Shape.layout, Rule.Layout.reqs])
  have nil : cell r.cur (s.levels + 1) = 0 :=
    h.col (v := k 0) (by simp [Shape.layout, Rule.Layout.reqs])
  have array : ((6, [cell r.cur s.levels, cell r.cur (s.levels + 1), cell r.cur (s.levels + 2),
      cell r.cur (s.levels + 3), cell r.cur (s.levels + 4), cell r.cur (s.levels + 5)]),
      (1 : F)) ∈ events :=
    h.checked.requestAt (bus := 6) (cols := List.range' s.levels 6) (gate := c 0)
      (by simp [Shape.layout, Rule.Layout.reqs]) h.checked.live
  have empty : d.readLevels (cell r.cur s.levels) = [] := by
    rcases (Arrays.view (b := .level) store.batch store.arrays array).cases with
      ⟨_, none⟩ | ⟨one, _⟩
    · rw [levels, none, List.map_nil]
    · rw [nil] at one
      exact absurd one (by decide)
  simpa [construct, tag, slot, us, const, head, args, empty] using eq

theorem of_provider {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {bus : Nat} {x y rank : F} {register lane multiplicity : Nat}
    (inventory : s.matches key air register lane multiplicity = true)
    (routing : Routing key params pvs traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events bus [x,y,rank])
    (selected : route.air = air) (onBus : IsJudgmentBus bus)
    (listed : ∀ t ∈ routes, t.air = air → t = s.route air register lane multiplicity) :
    let r := frameAt trace pv j
    Rule.Active (s.layout air) params events r ∧ cell r.cur s.subject = x ∧ cell r.cur 1 = y ∧
      cell r.cur s.rank = rank :=
  Rule.of_provider (l := s.layout air) (Bool.and_eq_true_iff.mp inventory).1 routing provider
    selected onBus fun t mem eq => by
      rw [listed t mem eq]
      exact ⟨rfl, rfl⟩

end VLean.K.Judgment.LiteralTyping
