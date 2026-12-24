import Proof.K.Judgment.StringRules.Routing
import Proof.K.Judgment.LiteralTyping.Reads

/-! Interpretation of one `Rule::string_constant` block of an AIR 233
member: the record is the pinned constant at its fixed levels, and the
ConstType premise at a smaller rank publishes the slot at its own type. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StringRules
open Swirl Core Expressions JudgmentRouting
open Core.Families (Context)
open Application (Store)
open LevelNorm (Member Split on eq need natural)
open Normal (Active)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- Parameter 752 starts the reserved address of `Char`. It is the only pin
of the group that `LiteralTyping.ReadsStringPins` does not list. -/
def ReadsCharPin (params : Array F) (d : Decoders) (env : Environment)
    (events : List Event) : Prop :=
  LiteralTyping.ReadsPin params d events env 752 fun slot =>
    env.stringAddress slot = some .charType

/-- The unit declaration reads of the string constants of the group. -/
structure ReadsStrings (params : Array F) (d : Decoders) (env : Environment)
    (traces : List (Option Trace)) (events : List Event) : Prop where
  pins : LiteralTyping.ReadsStringPins params d env events
  char : ReadsCharPin params d env events
  types : LiteralTyping.ReadsSlotType env d traces events

theorem ReadsStrings.of_pins {params : Array F} {d : Decoders} {events : List Event}
    {env : Environment} {refs : References} {traces : List (Option Trace)}
    (slot : ∀ {id : F} {address : J0.Digest}, ((28, id :: address), (1 : F)) ∈ events →
      refs.slot address = d.slot id)
    (pins : LiteralTyping.Pins params refs env)
    (char : LiteralTyping.PublishedPin params refs env 752 fun i =>
      env.stringAddress i = some .charType)
    (types : LiteralTyping.ReadsSlotType env d traces events) :
    ReadsStrings params d env traces events :=
  ⟨⟨.of_reference slot pins.string, .of_reference slot pins.ofList,
     .of_reference slot pins.charOfNat, .of_reference slot pins.listNil,
     .of_reference slot pins.listCons⟩, .of_reference slot char, types⟩

/-- The member lists a constant block under the rank in column `parent`. -/
def Constant.within (q : Constant) (m : Member) (parent : Nat) : Bool :=
  (q.zeros m.selector).all m.zeros.contains && (q.reads m.selector).all m.reads.contains &&
  m.splits.contains (natural m.selector parent) && m.splits.contains (q.split m.selector parent)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {m : Member} {r : Frame} {q : Constant} {parent : Nat}

/-- The induction hypothesis at a smaller rank. -/
theorem below_mono {rd : Point.Reading} {large small : Nat}
    (ih : Point.Below key params pvs traces events rd Γ large) (le : small ≤ large) :
    Point.Below key params pvs traces events rd Γ small :=
  ⟨fun lt => ih.check (lt.trans_le le), fun lt => ih.infer (lt.trans_le le),
    fun lt => ih.red (lt.trans_le le), fun lt => ih.defeq (lt.trans_le le)⟩

namespace Constant

theorem zero_mem (listed : q.within m parent = true) {e : Swirl.Expr}
    (mem : e ∈ q.zeros m.selector) : e ∈ m.zeros := by
  simp only [within, Bool.and_eq_true] at listed
  exact List.contains_iff_mem.mp (List.all_eq_true.mp listed.1.1.1 e mem)

theorem read_mem (listed : q.within m parent = true) {it : Interaction}
    (mem : it ∈ q.reads m.selector) : it ∈ m.reads := by
  simp only [within, Bool.and_eq_true] at listed
  exact List.contains_iff_mem.mp (List.all_eq_true.mp listed.1.1.2 it mem)

theorem own (listed : q.within m parent = true) : natural m.selector parent ∈ m.splits := by
  simp only [within, Bool.and_eq_true] at listed
  exact List.contains_iff_mem.mp listed.1.2

theorem split_mem (listed : q.within m parent = true) : q.split m.selector parent ∈ m.splits := by
  simp only [within, Bool.and_eq_true] at listed
  exact List.contains_iff_mem.mp listed.2

/-- The levels of the constant: none, or the zero level alone. -/
theorem levels_eq (h : Active params events m r) (listed : q.within m parent = true)
    (store : Store key params pvs heights traces events d)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel) :
    d.readLevels (cell r.cur (q.start + 2)) = if q.unary then [.zero] else [] := by
  have array : ((6, [cell r.cur (q.start + 2), cell r.cur q.array, cell r.cur (q.array + 1),
      cell r.cur (q.array + 2), cell r.cur (q.array + 3), cell r.cur (q.array + 4)]),
      (1 : F)) ∈ events :=
    fields h (q.read_mem listed (it := q.levels m.selector) (by simp [reads]))
  have view := Arrays.view (b := .level) store.batch store.arrays array
  by_cases unary : q.unary = true
  · have one : cell r.cur (q.array + 3) = 1 :=
      h.column (rhs := k 1) (q.zero_mem listed (by simp [zeros, unary]))
    have zero : cell r.cur q.level = 0 :=
      h.poly (e := c q.level) (q.zero_mem listed (by simp [zeros, unary]))
    have length := view.length
    rw [one] at length
    have record : ((4, cell r.cur (q.array + 2) :: cell r.cur q.level ::
        L.cols r.cur (q.level + 1) 5), (1 : F)) ∈ events :=
      fields h (q.read_mem listed (it := q.levelRecord m.selector) (by simp [reads, unary]))
    rw [zero] at record
    have entry := Stuck.readLevelZero store levels reader record
    rcases view.cases with ⟨_, nil⟩ | ⟨_, _, step⟩
    · rw [nil] at length
      exact absurd length (by decide)
    · rw [step, List.length_append, List.length_singleton] at length
      have empty : Arrays.Kind.level.read traces (cell r.cur (q.array + 1)) = [] :=
        List.length_eq_zero_iff.mp (by
          change _ + 1 = 1 at length
          omega)
      rw [arrays, step, empty, ite_eq_left unary, List.nil_append, List.map_singleton, entry]
  · have off : cell r.cur q.array = 0 :=
      h.poly (e := c q.array) (q.zero_mem listed (by simp [zeros, unary]))
    rw [ite_eq_right unary, arrays]
    rcases view.cases with ⟨_, nil⟩ | ⟨on, _⟩
    · rw [nil, List.map_nil]
    · exact absurd (off.symm.trans on) (by decide)

/-- The record of the block is the pinned constant at its fixed levels. -/
theorem shape (h : Active params events m r) (listed : q.within m parent = true)
    (store : Store key params pvs heights traces events d)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel) :
    readExpr d traces (cell r.cur q.head) =
      .const (d.slot (cell r.cur q.slot)) (if q.unary then [.zero] else []) := by
  have record : ((3, [cell r.cur q.head, cell r.cur q.start, cell r.cur (q.start + 1),
      cell r.cur (q.start + 2), cell r.cur (q.start + 3), cell r.cur (q.start + 4),
      cell r.cur (q.start + 5), cell r.cur (q.start + 6), cell r.cur (q.start + 7)]),
      (1 : F)) ∈ events :=
    fields h (q.read_mem listed (it := q.headRecord m.selector) (by simp [reads]))
  obtain ⟨row, same, tag, slot, us⟩ := store.read_ctor record
  have const : cell r.cur q.start = 3 :=
    h.column (rhs := k 3) (q.zero_mem listed (by simp [zeros]))
  have args := levels_eq h listed store levels reader arrays
  rw [← args]
  simpa [construct, tag, slot, us, const, Constant.slot] using same

/-- The ConstType premise of the block lies strictly below the row's rank,
and the slot's own type is the type field of its record. -/
theorem declared (h : Active params events m r) (listed : q.within m parent = true)
    (store : Store key params pvs heights traces events d)
    (ranks : Constants.checkDeclarationRanks key = true)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur parent).val)
    (types : LiteralTyping.ReadsSlotType Γ.1 d traces events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur parent).val)
    {name : StringPin}
    (pin : LiteralTyping.ReadsPin params d events Γ.1 q.pin fun slot =>
      Γ.1.stringAddress slot = some name) :
    stringConstant Γ.1 (d.slot (cell r.cur q.slot)) name q.arity.val (cell r.cur q.rank).val := by
  have sent : ((24, [cell r.cur q.slot, q.arity, cell r.cur q.ty, cell r.cur q.rank]),
      (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      h.request (q.read_mem listed (it := q.premise m.selector) (by simp [reads]))
  have slot : ((7, cell r.cur q.slot :: cell r.cur q.stored :: cell r.cur (q.stored + 1) ::
      cell r.cur q.ty :: L.cols r.cur (q.stored + 3) 20), (1 : F)) ∈ events :=
    fields h (q.read_mem listed (it := q.slotRecord m.selector) (by simp [reads]))
  have address : ((28, cell r.cur q.slot :: ExportCore.paramDigest params q.pin),
      (1 : F)) ∈ events := by
    simpa only [List.map_cons, LiteralTyping.pinned, List.map_map, Function.comp_def, total,
      ExportCore.paramDigest] using
      h.request (q.read_mem listed (it := q.address m.selector) (by simp [reads]))
  obtain ⟨_, _, found⟩ := LiteralTyping.slotRow store.batch slot
  obtain ⟨bound, provider⟩ := Constants.declaration_rank store.batch ranks sent
  have lt : (cell r.cur q.rank).val < (cell r.cur parent).val :=
    Stuck.smaller h (q.own listed) (q.split_mem listed) h.live bound
  have available := decl sent found provider lt (below_mono ih lt.le)
  have stored := types slot available
  exact ⟨pin.read address available, by rw [stored]; exact available⟩

end Constant

end VLean.K.Judgment.StringRules
