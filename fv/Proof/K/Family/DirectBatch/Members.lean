import Proof.K.Family.DirectBatch.Step
import Proof.K.History.Members
import Proof.K.Slot.SourceRow

/-! The published types of a direct block and its exports. The two members of
AIR 213 export the former and the recursor. The three members of AIR 214
export one constructor each, from the row that adds it to the loop. A row of
either AIR names the header of its block, and each slot record at an exported
index carries the arity and the type of the decoded entry. -/

set_option autoImplicit false
namespace VLean.K.Family.DirectBatch
open Swirl Core Core.Families Core.Admission
open Constructors (Item slots SlotAt StepShape)
open ExportCore (Route ActiveRow ProviderRow)
open GroupedExport (Declared)
open Judgment.Normal (Active)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  {b : History.Batch key params log} {ids : History.Assignment} {K : Constructors.Key} {q first : F}
  {nameOf : List F → ConLeche.Name}

namespace DirectBlock
variable (x : DirectBlock b ids K q first)

/-- Every slot of the block has a record. It gives the arity and the type of
an entry at this slot. -/
theorem entry_of_slot {id kind arity ty : F} {rest : List F} (inside : id ∈ slots K x.items)
    (read : ((7, id :: kind :: arity :: ty :: rest), (1 : F)) ∈ b.events) :
    ∃ e ∈ (x.block nameOf).entries, e.constant.index = (b.localReader ids).slot id ∧
      e.universes = arity.val ∧ e.constant.type = Expressions.readExpr (b.localReader ids) b.w.traces ty := by
  have agree {kind' arity' ty' hasValue rank : F} {name : List F}
      (record : SlotAt b.events id kind' arity' ty' hasValue rank name) : arity = arity' ∧ ty = ty' := by
    obtain ⟨_, _, _, _, sent⟩ := record
    have same := Slot.PointNames.slot_agrees b.evaluated read sent
    simp only [List.cons.injEq] at same
    exact ⟨same.2.1, same.2.2.1⟩
  rw [block, Constructors.entries_eq]
  simp only [slots, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
    or_false] at inside
  rcases inside with rfl | ⟨y, mem, rfl⟩ | rfl
  · obtain ⟨rfl, rfl⟩ := agree x.decoded.header.former
    exact ⟨_, List.mem_cons_self .., rfl, rfl, rfl⟩
  · obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨rfl, rfl⟩ := agree (x.decoded.whole.good j y found).slot
    refine ⟨⟨Constructors.constant (b.localReader ids) b.w.traces nameOf y.slot y.ty y.name, .ctor 0 j,
      x.nu.val⟩, ?_, rfl, rfl, rfl⟩
    refine List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨(Constructors.constructor (b.localReader ids) b.w.traces nameOf y, j), ?_, rfl⟩))
    rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_map, found]
    rfl
  · obtain ⟨nuR, record, count⟩ := x.decoded.header.recursor
    obtain ⟨rfl, rfl⟩ := agree record
    exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), rfl, count.symm, rfl⟩

/-- **Publication.** After the step the former, every constructor and the
recursor have the types of their slot records, at every rank. -/
theorem published_type {id kind arity ty : F} {rest : List F} (inside : id ∈ slots K x.items)
    (read : ((7, id :: kind :: arity :: ty :: rest), (1 : F)) ∈ b.events) (roles : Roles) (Γ : Context)
    (rank : Nat) :
    (published roles Γ (x.block nameOf)).1.constType ((b.localReader ids).slot id) arity.val
      (Expressions.readExpr (b.localReader ids) b.w.traces ty) rank := by
  obtain ⟨e, mem, index, count, type⟩ := x.entry_of_slot (nameOf := nameOf) inside read
  exact .inr ⟨e, mem, index, count, type⟩

/-- A history that starts with the block declares each of its slots. -/
theorem declared {id kind arity ty : F} {rest : List F} (inside : id ∈ slots K x.items)
    (read : ((7, id :: kind :: arity :: ty :: rest), (1 : F)) ∈ b.events) (ds : List Declaration) :
    Declared (.family (x.block nameOf) :: ds) ((b.localReader ids).slot id) arity.val
      (Expressions.readExpr (b.localReader ids) b.w.traces ty) := by
  obtain ⟨e, mem, index, count, type⟩ := x.entry_of_slot (nameOf := nameOf) inside read
  exact .family _ e (List.mem_cons_self ..) mem index count type

end DirectBlock

/-! ### The export rows -/

/-- The five rows that export a member of a direct block. -/
inductive Rule | direct | prop | nullary | unary | field

namespace Rule

def member : Rule → LevelNorm.Member
  | direct => Constructors.admDirect
  | prop => Constructors.admProp
  | nullary => Constructors.nullary
  | unary => Constructors.unary
  | field => Constructors.field

/-- The key of the header that the row states or requests. -/
def blockKey (r : Frame) : Rule → Constructors.Key
  | direct => rowKey r 121 0
  | prop => rowKey r 123 1
  | _ => ⟨cell r.cur 4, cell r.cur 5, cell r.cur 6, cell r.cur 7, cell r.cur 8, cell r.cur 12, cell r.cur 11⟩

/-- The last rank of the block. -/
def lastRank (r : Frame) : Rule → F
  | direct | prop => cell r.cur 97
  | nullary | unary => cell r.cur 21
  | field => cell r.cur 22

/-- The first rank of the block's span. -/
def firstRank (r : Frame) : Rule → F
  | direct | prop => cell r.cur 39
  | _ => cell r.cur 20

end Rule

/-- The export routes whose gate is the selector of the row. -/
def IsRoute (t : Rule) (route : Route) : Prop :=
  route.air = t.member.air ∧ route.gateCol = t.member.selector

/-- Every export of AIR 214 and every export of AIR 213 outside the empty rule
belongs to one of the five rows. -/
theorem rule_of_route {route : Route} (listed : route ∈ ExportCore.routes)
    (package : route.air = 214 ∨ route.air = 213 ∧ route.gateCol ≠ 0) : ∃ t, IsRoute t route := by
  have cover : ∀ x ∈ ExportCore.routes, (x.air = 214 ∨ x.air = 213 ∧ x.gateCol ≠ 0) →
      (x.air = 213 ∧ x.gateCol = 1) ∨ (x.air = 213 ∧ x.gateCol = 2) ∨ (x.air = 214 ∧ x.gateCol = 0) ∨
        (x.air = 214 ∧ x.gateCol = 1) ∨ (x.air = 214 ∧ x.gateCol = 2) := by decide
  rcases cover route listed package with h | h | h | h | h
  · exact ⟨.direct, h⟩
  · exact ⟨.prop, h⟩
  · exact ⟨.nullary, h⟩
  · exact ⟨.unary, h⟩
  · exact ⟨.field, h⟩

/-- Rows of AIR 213 export the slots 8 and 48, rows of AIR 214 the slot 13. -/
theorem occurrence_of_route {t : Rule} {route : Route} (listed : route ∈ ExportCore.routes)
    (own : IsRoute t route) :
    (t.member.air = 213 ∧ (route.occurrence = 8 ∨ route.occurrence = 48)) ∨
      (t.member.air = 214 ∧ route.occurrence = 13) := by
  have cover : ∀ x ∈ ExportCore.routes,
      (x.air = 213 → x.gateCol ≠ 0 → x.occurrence = 8 ∨ x.occurrence = 48) ∧
        (x.air = 214 → x.occurrence = 13) := by decide
  obtain ⟨air, gate⟩ := own
  obtain ⟨header, loop⟩ := cover route listed
  cases t
  · exact .inl ⟨rfl, header air (by rw [gate]; decide)⟩
  · exact .inl ⟨rfl, header air (by rw [gate]; decide)⟩
  all_goals exact .inr ⟨rfl, loop air⟩

section Rows
variable {route : Route} {a : Air} {r : Frame} {out : List Event} {t : Rule}

/-- An active export row satisfies the constraints of its rule and has made
the requests of the rule. -/
theorem active_of_row (checks : Checks key) (b : History.Batch key params log)
    (member : a ∈ key.circuit.airs) (provider : ActiveRow route a params r out b.events)
    (own : IsRoute t route) : Active params b.events t.member r := by
  have layout : t.member.matches a = true := by
    have cover := (Generated.decodeCircuitChecked_iff.mp
      (Generated.decodeCheckedKernel_iff.mp b.evaluated.decoded).1).2
    obtain ⟨j, pos⟩ := List.getElem?_of_mem member
    have id := (HeightLimit.covers_at cover pos).1.symm.trans (provider.airId.trans own.1)
    rw [id] at pos
    have found (bus : Nat) (rules : List LevelNorm.Member) (listed : (bus, rules) ∈ Constructors.buses)
        (mem : t.member ∈ rules) : t.member.matches a = true := by
      have rows := (Bool.and_eq_true_iff.mp
        (Constructors.bus_of_inventory checks.constructors.rows listed)).2
      have one := List.all_eq_true.mp rows _ mem
      rw [pos] at one
      exact one
    cases t
    · exact found 52 Constructors.blockMembers (by simp [Constructors.buses]) (List.mem_cons_self ..)
    · exact found 52 Constructors.blockMembers (by simp [Constructors.buses]) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · exact found 51 Constructors.loopMembers (by simp [Constructors.buses]) (List.mem_cons_self ..)
    · exact found 51 Constructors.loopMembers (by simp [Constructors.buses]) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · exact found 51 Constructors.loopMembers (by simp [Constructors.buses])
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have live := provider.live
  rw [own.2] at live
  exact ⟨live, fun mem => (row_total provider.accepted).1 _ (t.member.zero_mem layout mem),
    fun mem => provider.included _ (L.row_emit provider.accepted (t.member.read_mem layout mem)),
    fun mem gate => (Range.split_of_row b.evaluated.bounds provider.accepted provider.included
      (t.member.split_mem layout mem) gate).2⟩

/-- Every export row of a direct block has a decoded block at its own key. -/
theorem block_of_active (layout : History.Layout key) (setup : History.Setup params log)
    (checks : Checks key) (ids : History.Assignment) (live : Active params b.events t.member r) :
    Nonempty (DirectBlock b ids (t.blockKey r) (t.lastRank r) (t.firstRank r)) := by
  cases t
  · exact block_of_direct layout setup checks ids live
  · exact block_of_prop layout setup checks ids live
  · exact block_of_request layout setup checks ids (live.request (bus := 52) (message := [c 4, c 5, c 6,
      c 7, c 8, c 12, c 11, c 21, c 20, c 267, c 268, c 269, c 270, c 271, c 272, c 273, c 274]) (by decide))
  · exact block_of_request layout setup checks ids (live.request (bus := 52) (message := [c 4, c 5, c 6,
      c 7, c 8, c 12, c 11, c 21, c 20, c 379, c 380, c 381, c 382, c 383, c 384, c 385, c 386]) (by decide))
  · exact block_of_request layout setup checks ids (live.request (bus := 52) (message := [c 4, c 5, c 6,
      c 7, c 8, c 12, c 11, c 22, c 20, c 353, c 354, c 355, c 356, c 357, c 358, c 359, c 360]) (by decide))

private theorem get_mem {xs : List VLean.Expr} {i : Nat} {e : VLean.Expr} (h : Core.Get xs i e) : e ∈ xs := by
  induction h with
  | get_last => simp
  | get_prev _ _ _ _ _ _ ih => exact List.mem_append_left _ ih

/-- The entry of a constructor row is in the constructor array of its header,
so the row's slot is a constructor of the decoded block. -/
theorem constructor_slot (layout : History.Layout key) (setup : History.Setup params log)
    (checks : Checks key) (families : b.FamilyIds) (x : DirectBlock b ids K q first)
    {m : LevelNorm.Member} {s l isK flag : Nat} {out count : Swirl.Expr}
    (shape : StepShape m s l isK flag out count) (live : Active params b.events m r)
    (ctors : K.ctors = cell r.cur 6) : ∃ y ∈ x.items, y.slot = cell r.cur 13 := by
  have set := checks.setting layout setup b ids
  have entry := Constructors.node_const set.store live (id := 14) (start := 151+s)
    (by cases shape <;> decide) (by cases shape <;> decide)
  rw [show cell r.cur (151 + s + 1) = cell r.cur 13 from
    live.column (rhs := c 13) (by cases shape <;> decide)] at entry
  have got := get_mem (Arrays.get set.store.batch set.store.arrays set.get
    (live.request (bus := 8) (message := [c 6, k (-1) +ₑ c (l+3), c 14]) (by cases shape <;> decide))
    (Expressions.readExpr (b.localReader ids) b.w.traces))
  change Expressions.readExpr (b.localReader ids) b.w.traces (cell r.cur 14) ∈
    Arrays.readArray (b.localReader ids) b.w.traces (cell r.cur 6) at got
  rw [← ctors, x.decoded.whole.entries] at got
  obtain ⟨y, mem, same⟩ := List.mem_map.mp got
  obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp mem
  rw [(x.decoded.whole.good j y found).entry, entry] at same
  exact ⟨y, mem, b.local_injective ids layout setup checks.identities families (VLean.Expr.const.inj same).1⟩

/-- **Every export row of the block names one of its slots.** -/
theorem exported_slot (layout : History.Layout key) (setup : History.Setup params log)
    (checks : Checks key) (families : b.FamilyIds) (listed : route ∈ ExportCore.routes)
    (own : IsRoute t route) (live : Active params b.events t.member r)
    (x : DirectBlock b ids K q first) (same : t.blockKey r = K) :
    cell r.cur route.occurrence ∈ slots K x.items := by
  subst same
  have ends : (t.blockKey r).former ∈ slots (t.blockKey r) x.items ∧
      (t.blockKey r).recursor ∈ slots (t.blockKey r) x.items := by simp [slots]
  have inner {y : Item} (mem : y ∈ x.items) : y.slot ∈ slots (t.blockKey r) x.items := by
    simp only [slots, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
    exact .inr (.inl ⟨y, mem, rfl⟩)
  rcases occurrence_of_route listed own with ⟨air, at_ | at_⟩ | ⟨air, at_⟩ <;> rw [at_]
  · cases t <;> first | exact ends.1 | exact absurd air (by decide)
  · cases t <;> first | exact ends.2 | exact absurd air (by decide)
  · cases t
    · exact absurd air (by decide)
    · exact absurd air (by decide)
    · obtain ⟨y, mem, eq⟩ := constructor_slot layout setup checks families x .nullary live rfl
      exact eq ▸ inner mem
    · obtain ⟨y, mem, eq⟩ := constructor_slot layout setup checks families x .unary live rfl
      exact eq ▸ inner mem
    · obtain ⟨y, mem, eq⟩ := constructor_slot layout setup checks families x .field live rfl
      exact eq ▸ inner mem

/-- The two uses of an export row in `Batch.Members`: a local source of an
earlier rank, or a provider of the interface at the final cut. -/
abbrev Used (b : History.Batch key params log) (route : Route) (a : Air) (r : Frame) (out : List Event) : Prop :=
  (∃ rest, Slot.SourceRow key params b.events 26 (cell r.cur route.occurrence) rest route a r out) ∨
    ∃ bus index core, ProviderRow route a params r out b.events bus index core

/-- The exported address is the one stored at the exported slot. -/
theorem exported_address (layout : History.Layout key) (setup : History.Setup params log)
    (member : a ∈ key.circuit.airs) (provider : ActiveRow route a params r out b.events)
    (own : IsRoute t route) (use : Used b route a r out) :
    Address.read b.w.traces (cell r.cur route.occurrence) = (route.entry params r).address := by
  obtain ⟨_, replay⟩ := setup.replay
  rcases use with ⟨_, source⟩ | ⟨_, _, _, row⟩
  · exact source.address b.evaluated replay
  · refine GroupedExport.address_of_grouped b.evaluated layout.groupedExports member row
      (GroupedExport.columns_of_grouped provider.listed ?_)
    rw [own.1]
    cases t <;> decide

/-- **The member conclusion.** Let `x` be a decoded block at the key of an
export row. The key can come from another row of the block, for example from
its header row when the export is of a constructor. A history that starts with
this block declares the exported address with the arity and the type of any
record at the exported slot. This is the conclusion of `Batch.Members` at the
former, the recursor and each constructor. -/
theorem member_declared (layout : History.Layout key) (setup : History.Setup params log)
    (checks : Checks key) (families : b.FamilyIds) (member : a ∈ key.circuit.airs)
    (provider : ActiveRow route a params r out b.events) (own : IsRoute t route)
    (x : DirectBlock b ids K q first) (same : t.blockKey r = K) (use : Used b route a r out)
    {kind arity ty : F} {rest : List F}
    (read : ((7, cell r.cur route.occurrence :: kind :: arity :: ty :: rest), (1 : F)) ∈ b.events)
    (ds : List Declaration) :
    Declared (.family (x.block nameOf) :: ds) (ids.slot (route.entry params r).address) arity.val
      (Expressions.readExpr (b.localReader ids) b.w.traces ty) := by
  have inside := exported_slot layout setup checks families provider.listed own
    (active_of_row checks b member provider own) x same
  rw [← exported_address layout setup member provider own use]
  exact x.declared inside read ds

end Rows
end VLean.K.Family.DirectBatch
