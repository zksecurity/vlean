import Proof.K.Judgment.Projection.Rows
import Proof.K.Judgment.Constants
import Proof.K.Spine

/-! Interpretation of the helper requests of a projection typing row. The
declaration tables and the two projection helpers are isolated here as
statements about the unit requests that the row actually sends. Every
ranked statement receives the provider matched by the request and the
induction hypothesis below the requested rank. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Projection
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- Bus 86, `Rule::ctor_parent`: the constructor, its inductive and the
constructor's ordinal. The bus carries no rank. -/
def ReadsCtorOf (d : Decoders) (Γ : Context) (events : List Event) : Prop :=
  ∀ {ctor ind ordinal : F}, ((86, [ctor, ind, ordinal]), (1 : F)) ∈ events →
    Γ.2.ctorOf (d.slot ctor) (d.slot ind) ordinal.val

/-- Bus 60, `Rule::construction("concat", _)`: the third array is the first
followed by the second. The bus carries no rank. -/
def ReadsConcat (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {a b out : F}, ((60, [a, b, out]), (1 : F)) ∈ events →
    Arrays.readArray d traces out = Arrays.readArray d traces a ++ Arrays.readArray d traces b

/-- Bus 12, `Bus::LInst`: plain substitution of universe arguments into a
declaration type. The bus carries no rank. -/
def ReadsLInst (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {ty us result : F}, ((12, [ty, us, result]), (1 : F)) ∈ events →
    LInst (readExpr d traces ty) (d.readLevels us) (readExpr d traces result)

/-- Bus 84: the inductive, its parameter, index and constructor counts and
the raw recursion field, followed by the rank of the provider. -/
def ReadsIndData (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context) : Prop :=
  ∀ {ind np ni nc recursive rank : F},
    ((84, [ind, np, ni, nc, recursive, rank]), (1 : F)) ∈ events →
    Ranks.MatchedProvider key params events 84 [ind, np, ni, nc, recursive, rank] →
    Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
    Γ.2.indData (d.slot ind) np.val ni.val nc.val recursive.val

/-- Bus 85: the constructor with its parameter and field counts. The rank
of the provider is the fourth component of the declaration fact. -/
def ReadsCtorData (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context) : Prop :=
  ∀ {ctor np nf rank : F}, ((85, [ctor, np, nf, rank]), (1 : F)) ∈ events →
    Ranks.MatchedProvider key params events 85 [ctor, np, nf, rank] →
    Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
    Γ.2.ctorData (d.slot ctor) np.val nf.val rank.val

/-- The universe count of a declaration is the arity at which its type is
available. Only the types requested on bus 24 are concerned. -/
def ReadsUniverseCount (d : Decoders) (traces : List (Option Trace)) (events : List Event)
    (Γ : Context) : Prop :=
  ∀ {slot arity ty rank : F}, ((24, [slot, arity, ty, rank]), (1 : F)) ∈ events →
    Γ.1.constType (d.slot slot) arity.val (readExpr d traces ty) rank.val →
    Γ.2.universeCount (d.slot slot) = arity.val

/-- Bus 88, `Rule::projection_result`: the inductive, the projected term,
the family instance, the constructor type, the parameters followed by the
earlier fields, the parameter count and the selected field type. The
judgments inside the result are below the rank of the request. -/
def ReadsProjResult (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context) : Prop :=
  ∀ {ind x family t args np out rank : F},
    ((88, [ind, x, family, t, args, np, out, rank]), (1 : F)) ∈ events →
    Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
    ProjectionRows.Result (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (d.slot ind) (readExpr d traces x)
      (readExpr d traces family) (readExpr d traces t) (Arrays.readArray d traces args) np.val
      (readExpr d traces out)

/-- Bus 158, `Rule::projection_guard`: the inductive, the constructor, the
universe arguments, the parameter count and the field index. The former
row reads the type in the slot record of the inductive and the field row
reads the type in the slot record of the constructor. -/
def ReadsProjectionGuard (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context) : Prop :=
  ∀ {ind ctor us np i rank kindI uI tyI kindK uK tyK : F} {tailI tailK : List F},
    ((158, [ind, ctor, us, np, i, rank]), (1 : F)) ∈ events →
    ((7, ind :: kindI :: uI :: tyI :: tailI), (1 : F)) ∈ events →
    ((7, ctor :: kindK :: uK :: tyK :: tailK), (1 : F)) ∈ events →
    Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
    (∃ count u, PiTail (readExpr d traces tyI) count (.sort u) ∧ u.isZero = false) ∨
    ProjectionGuard (Infer Γ.1 Γ.2) (Red Γ.1 Γ.2) (readExpr d traces tyK) (d.readLevels us)
      np.val i.val

/-- The interpretations of other buses used by the two projection rows. -/
structure Reads (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context) : Prop where
  levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel
  linst : Constants.ReadsLInstS d traces events
  constType : Constants.ReadsConstType key params pvs traces events d Γ
  universes : ReadsUniverseCount d traces events Γ
  ctorOf : ReadsCtorOf d Γ events
  concat : ReadsConcat d traces events
  indData : ReadsIndData key params pvs traces events d Γ
  ctorData : ReadsCtorData key params pvs traces events d Γ
  result : ReadsProjResult key params pvs traces events d Γ
  guard : ReadsProjectionGuard key params pvs traces events d Γ

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {air bus : Nat}

/-- A unit slot read identifies a live row of the slot store. -/
theorem slotRow (batch : Batch key params pvs heights traces events) {id : F} {fields : List F}
    (sent : ((7, id :: fields), (1 : F)) ∈ events) :
    ∃ trace j, Stores.ReadAt traces .slot trace j id fields := by
  obtain ⟨_, balance, boundary⟩ := batch.balance
  obtain ⟨s, trace, j, bus, found⟩ :=
    Stores.lookup_of_evaluate batch.decoded batch.stores batch.evaluation balance boundary
      (by decide) sent
  have same : s = .slot := by cases s <;> simp [Stores.Store.bus] at bus ⊢
  subst s
  exact ⟨trace, j, found⟩

/-- Two unit reads of one slot carry the same record. -/
theorem slot_unique (batch : Batch key params pvs heights traces events) {id : F}
    {fields fields' : List F} (left : ((7, id :: fields), (1 : F)) ∈ events)
    (right : ((7, id :: fields'), (1 : F)) ∈ events) : fields = fields' := by
  obtain ⟨_, _, l⟩ := slotRow batch left
  obtain ⟨_, _, r⟩ := slotRow batch right
  exact (l.unique batch.stores batch.evaluation batch.bounds rfl r).2.2.2

section Row
variable (h : Rule.Active (layout air bus) params events r)
include h

theorem request {b : Nat} {cols : List Nat}
    (mem : Requirement.request b cols (c 0) ∈ (layout air bus).reqs) :
    ((b, cols.map (cell r.cur)), (1 : F)) ∈ events :=
  h.checked.requestAt mem h.checked.live

/-- The conclusion's subject is the projection of the term at column 165. -/
theorem subject (store : Store key params pvs heights traces events d) :
    readExpr d traces (cell r.cur 59) = .proj (d.slot (cell r.cur 26)) (cell r.cur 93).val
      (readExpr d traces (cell r.cur 165)) := by
  have sent := (h.expr (i := 59) (by simp [layout, Rule.Layout.reqs])).fields
  obtain ⟨row, eq, ht, hx, hy, hz⟩ :=
    store.batch.unit_constructor store.expressions store.agrees sent
  have tag : cell r.cur 60 = 8 := h.col (v := k 8) (by simp [layout, Rule.Layout.reqs])
  have slot : cell r.cur 61 = cell r.cur 26 :=
    h.col (v := c 26) (by simp [layout, Rule.Layout.reqs])
  have index : cell r.cur 62 = cell r.cur 93 :=
    h.col (v := c 93) (by simp [layout, Rule.Layout.reqs])
  have target : cell r.cur 63 = cell r.cur 165 :=
    h.col (v := c 165) (by simp [layout, Rule.Layout.reqs])
  simpa [construct, ht, hx, hy, hz, tag, slot, index, target] using eq

/-- The head of the family instance is the inductive at the row's levels. -/
theorem head (store : Store key params pvs heights traces events d) :
    readExpr d traces (cell r.cur 84) =
      .const (d.slot (cell r.cur 26)) (d.readLevels (cell r.cur 159)) := by
  have sent := (h.expr (i := 84) (by simp [layout, Rule.Layout.reqs, Rule.record])).fields
  obtain ⟨row, eq, ht, hx, hy⟩ := store.read_ctor sent
  have tag : cell r.cur 85 = 3 := h.col (v := k 3) (by simp [layout, Rule.Layout.reqs])
  have slot : cell r.cur 86 = cell r.cur 26 :=
    h.col (v := c 26) (by simp [layout, Rule.Layout.reqs])
  have us : cell r.cur 87 = cell r.cur 159 :=
    h.col (v := c 159) (by simp [layout, Rule.Layout.reqs])
  simpa [construct, ht, hx, hy, tag, slot, us] using eq

/-- The length of the expression array whose record starts at `start`. -/
theorem arrayLength (store : Store key params pvs heights traces events d) {start : Nat}
    (mem : Requirement.request 5 (List.range' start 7) (c 0) ∈ (layout air bus).reqs) :
    (Arrays.readArray d traces (cell r.cur start)).length = (cell r.cur (start+4)).val :=
  (Arrays.expression_array store.batch store.expressions store.arrays store.agrees
    (id := cell r.cur start) (snoc := cell r.cur (start+1)) (prior := cell r.cur (start+2))
    (entry := cell r.cur (start+3)) (len := cell r.cur (start+4)) (lbr := cell r.cur (start+5))
    (fvb := cell r.cur (start+6)) (request h mem)).1

/-- The level array has as many entries as the common universe count. -/
theorem levelCount (store : Store key params pvs heights traces events d)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel) :
    (d.readLevels (cell r.cur 159)).length = (cell r.cur 156).val := by
  have sent : ((6, [cell r.cur 159, cell r.cur 160, cell r.cur 161, cell r.cur 162,
      cell r.cur 163, cell r.cur 164]), (1 : F)) ∈ events :=
    request h (cols := List.range' 159 6) (by simp [layout, Rule.Layout.reqs])
  have array := Arrays.view (b := .level) store.batch store.arrays sent
  have count : cell r.cur 163 = cell r.cur 156 :=
    h.col (v := c 156) (by simp [layout, Rule.Layout.reqs])
  simpa [levels, count] using array.length

/-- The field index is below the constructor's field count. -/
theorem fieldBound : (cell r.cur 93).val < (cell r.cur 127).val := by
  have index := h.checked.splitAt (gate := c 0) (value := c 93) (lo := 94) (hi := 95)
    (by simp [layout, Rule.Layout.reqs]) h.checked.live
  have count := h.checked.splitAt (gate := c 0) (value := c 127) (lo := 128) (hi := 129)
    (by simp [layout, Rule.Layout.reqs]) h.checked.live
  have diff := h.checked.splitAt (gate := c 0) (value := Rule.gap 127 93) (lo := 179) (hi := 180)
    (by simp [layout, Rule.Layout.reqs]) h.checked.live
  exact (Range.lt28 index count diff (by simp only [Rule.gap, total]; grind)).1

/-- The induction hypothesis below a premise whose rank is bounded. -/
theorem below {child : Nat} (bound : (cell r.cur child).val < 2 ^ 28)
    (mem : Rule.smaller 174 child ∈ (layout air bus).reqs)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 174).val) :
    Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur child).val := by
  have diff := h.checked.splitAt (gate := c 0) (value := Rule.gap 174 child)
    (lo := child+1) (hi := child+2) mem h.checked.live
  have parent : (cell r.cur 174).val < 2 ^ 28 := h.rank
  have lt := (Range.lt28 bound parent diff (by simp only [Rule.gap, total]; grind)).1
  exact ⟨fun q => ih.check (q.trans lt), fun q => ih.infer (q.trans lt),
    fun q => ih.red (q.trans lt), fun q => ih.defeq (q.trans lt)⟩

end Row

end VLean.K.Judgment.Projection
