import Proof.K.History.Evidence.DirectFields.Loop
import Proof.K.Family.RuleFields.Local

/-! The rows of the constructor loop as givers of the recursor's rules.

A request of the loop at a prefix of the constructor array recovers one row of
AIR 214 for each position of the prefix. That row gives the rule of its
constructor once on bus 134, whatever the multiplicities of its other messages.
The position, the constructor, the field count and the right side are the ones
that the loop appends to its arrays. -/

set_option autoImplicit false
namespace VLean.K.History.Direct
open Swirl J0 Expressions
open Judgment.Normal (Active)
open Nested.Header (RowAt)
open Family.Constructors (Setting Header Item StepShape)
open Family.RuleFields (Giver givers)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

/-- A row gives the rule of this item once, at the position `j` of the recursor. -/
def Gives (events : List Event) (recursor : F) (j : Nat) (x : Item) : Prop :=
  ∃ q index count : F, ((134, [q, recursor, index, x.slot, count, x.rhs]), (-1 : F)) ∈ events ∧
    index.val = j ∧ count.val = x.fields

/-- The rules that the rows behind a request of the loop give for its prefix. -/
structure RuleRows (traces : List (Option Trace)) (events : List Event) (d : Decoders)
    (recursor recTy xs rules cursor : F) (items : List Item) : Prop where
  entries : Arrays.readArray d traces xs = items.map (readExpr d traces ·.entry)
  bodies : Arrays.readArray d traces rules = items.map (readExpr d traces ·.rhs)
  type : ∃ motive, readExpr d traces recTy =
    .pi motive ((items.map (readExpr d traces ·.minor)).foldr .pi (readExpr d traces cursor))
  mold : ∀ x ∈ items, Mold x.fields x.recursive (readExpr d traces x.minor)
  entry : ∀ x ∈ items, ∃ us, readExpr d traces x.entry = .const (d.slot x.slot) us
  gives : ∀ j x, items[j]? = some x → Gives events recursor j x

/-- **The rules of the loop.** Each position of the prefix has a row that gives
the rule of its constructor. -/
theorem rule_rows (set : Setting key params pvs heights traces events d)
    (rules_ : Family.RuleFields.checkInventory key = true) (sealed : Family.Seal.checkInventory key = true)
    (privacy : Privacy.checkInventory key = true) {K : Family.Constructors.Key}
    {q first nu ty recTy : F} {name recName : List F} {large : Bool} {u : Level}
    (H : Header traces events d K q first nu ty recTy name recName large u)
    {isK xs rules cursor flag : F} {chain : List F}
    (sent : ((51, K.fields ++ [isK, xs, rules, cursor, flag] ++ chain), (1 : F)) ∈ events) :
    ∃ items, RuleRows traces events d K.recursor recTy xs rules cursor items := by
  induction rank : xs.val using Nat.strong_induction_on generalizing isK xs rules cursor flag chain with
  | ind _ ih =>
    have routes := Family.Constructors.bus_of_inventory set.checked (bus := 51)
      (members := Family.Constructors.loopMembers) (by simp [Family.Constructors.buses])
    obtain ⟨m, among, i, a, r, place, on_, message⟩ := Family.Decoded.place_of_request set.store.batch
      routes (by decide) sent
    have live := active_of_place set.store.batch routes among place on_
    -- A step gives the rule after those of the shorter prefix.
    have step {m : LevelNorm.Member} {s l isK' flag' : Nat} {out count : Swirl.Expr}
        (shape : StepShape m s l isK' flag' out count) (own : Active params events m r)
        (place : RowAt key pvs traces m.air i a r) {fields : Nat} (recursive : Bool)
        (counts : (total params r count).val = fields)
        (flags : total params r out = if recursive then 1 else cell r.cur flag')
        (keys : K.fields = [cell r.cur 4, cell r.cur 5, cell r.cur 6, cell r.cur 7, cell r.cur 8,
          cell r.cur 12, cell r.cur 11])
        (array : cell r.cur 16 = xs) (bodies : cell r.cur 17 = rules) (cursors : cell r.cur (l+20) = cursor)
        (mold : Mold fields recursive (readExpr d traces (cell r.cur (l+19))))
        {g : Giver} (listed : g ∈ givers) (air : g.plan.air = m.air) (gate : g.plan.gate = m.selector)
        (text : g.message = [c g.rank, c 5, .add (k (-1)) (c (l+3)), c 13, count, c 15]) :
        ∃ items, RuleRows traces events d K.recursor recTy xs rules cursor items := by
      obtain ⟨grow, _, _, _, _, length, _⟩ :=
        Family.Constructors.step_common set shape own counts recursive flags keys H
      have entry := Family.Constructors.node_const set.store own (id := 14) (start := 151+s)
        (by cases shape <;> decide) (by cases shape <;> decide)
      rw [show cell r.cur (151 + s + 1) = cell r.cur 13 from
        own.column (rhs := c 13) (by cases shape <;> decide)] at entry
      obtain ⟨_, prior⟩ := grow.prior
      obtain ⟨items, before⟩ := ih _ (rank ▸ array ▸ grow.smaller) prior rfl
      obtain ⟨motive, type⟩ := before.type
      obtain ⟨out, accepted, included⟩ := place.checked set.store.batch.evaluation
      have cover := (Generated.decodeCircuitChecked_iff.mp
        (Generated.decodeCheckedKernel_iff.mp set.store.batch.decoded).1).2
      let x : Item := ⟨cell r.cur 13, cell r.cur (74+s), L.cols r.cur (79+s) 8, cell r.cur 14,
        cell r.cur 15, cell r.cur (l+19), fields, recursive⟩
      have given := Family.RuleFields.giver_gives listed set.store.batch rules_ sealed privacy
        (List.mem_of_getElem? place.1) (((HeightLimit.covers_at cover place.1).1).trans air.symm)
        accepted included (gate ▸ own.live)
      rw [text] at given
      have position : (-1 + cell r.cur (l+3)).val = items.length := by
        rw [Family.Constructors.pred_val (by omega), length, before.entries, List.length_map,
          Nat.add_sub_cancel]
      have recursor : K.recursor = cell r.cur 5 := (List.cons.inj (List.cons.inj keys).2).1
      have own : Gives events K.recursor items.length x :=
        ⟨_, _, _, by rw [recursor]; exact given, position, counts⟩
      refine ⟨items ++ [x], ?_, ?_, ⟨motive, ?_⟩, ?_, ?_, ?_⟩
      · rw [← array, grow.entries, before.entries, List.map_append, List.map_singleton]
      · rw [← bodies, grow.bodies, before.bodies, List.map_append, List.map_singleton]
      · rw [type, grow.binder, cursors, List.map_append, List.foldr_append]
        rfl
      · intro y mem
        rcases List.mem_append.mp mem with mem | mem
        · exact before.mold y mem
        · cases List.mem_singleton.mp mem; exact mold
      · intro y mem
        rcases List.mem_append.mp mem with mem | mem
        · exact before.entry y mem
        · cases List.mem_singleton.mp mem; exact ⟨_, entry⟩
      · intro j y at_
        rcases Nat.lt_trichotomy j items.length with lt | rfl | gt
        · exact before.gives j y (by rwa [List.getElem?_append_left lt] at at_)
        · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at at_
          obtain rfl : x = y := by simpa using at_
          exact own
        · rw [List.getElem?_eq_none (by simp; omega)] at at_
          cases at_
    obtain ⟨former, recursor, ctors, plain, head, major, prop⟩ := K
    have store := set.store
    simp only [Family.Constructors.loopMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl <;>
      simp only [Family.Constructors.nullary, Family.Constructors.unary, Family.Constructors.field,
        Family.Constructors.start, List.map_cons, total, Family.Constructors.Key.fields, List.cons_append,
        List.nil_append, List.cons.injEq] at message <;>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, array, bodies, cursors, _⟩ := message
    · refine step .nullary live place (fields := 0) false rfl rfl rfl array bodies cursors ?_
        (g := givers[1]) (List.getElem_mem _) rfl rfl rfl
      have minor := Family.Constructors.node_app store live (id := 186) (start := 193) (by decide) (by decide)
      exact minor ▸ .nullary ..
    · refine step .unary live place (fields := 1) true rfl rfl rfl array bodies cursors ?_
        (g := givers[2]) (List.getElem_mem _) rfl rfl rfl
      have outer := Family.Constructors.node_pi store live (id := 194) (start := 201) (by decide) (by decide)
      have inner := Family.Constructors.node_pi store live (id := 203) (start := 209) (by decide) (by decide)
      rw [show readExpr d traces (cell r.cur (201 + 2)) = _ from inner] at outer
      exact outer ▸ .recursive ..
    · refine step .field live place (fields := 1) false rfl rfl rfl array bodies cursors ?_
        (g := givers[3]) (List.getElem_mem _) rfl rfl rfl
      have outer := Family.Constructors.node_pi store live (id := 200) (start := 207) (by decide) (by decide)
      have inner := Family.Constructors.node_app store live (id := 209) (start := 215) (by decide) (by decide)
      rw [show readExpr d traces (cell r.cur (207 + 2)) = _ from inner] at outer
      exact outer ▸ .field ..
    · subst array bodies cursors
      refine ⟨[], ?_, ?_, ⟨readExpr d traces (cell r.cur 75), ?_⟩, by simp, by simp, by simp⟩
      · exact Family.Constructors.list_nil store live (id := 13) (start := 16) (by decide) (by decide)
      · exact Family.Constructors.list_nil store live (id := 14) (start := 22) (by decide) (by decide)
      · obtain ⟨_, slot, _⟩ := H.recursor
        have same := (Family.Constructors.slot_of_live live (id := 9) (start := 51) (by decide)).agree store slot
        rw [← same.2.2.1]
        exact Family.Constructors.node_pi store live (id := 53) (start := 74) (by decide) (by decide)

/-- **The rules of a decoded block.** The rows behind a request at the whole
arrays give the rule of each decoded constructor at its position: the same
constructor, field count and right side. -/
theorem gives_of_whole {K : Family.Constructors.Key} {q first nu recTy rules cursor : F}
    {name recName : List F} {large : Bool} {items rows : List Item}
    (whole : Family.Constructors.Whole traces events d K q first nu recTy rules name recName large items)
    (found : RuleRows traces events d K.recursor recTy K.ctors rules cursor rows) {j : Nat} {x : Item}
    (at_ : items[j]? = some x) :
    ∃ y, Gives events K.recursor j y ∧ d.slot y.slot = d.slot x.slot ∧ y.fields = x.fields ∧
      readExpr d traces y.rhs = readExpr d traces x.rhs := by
  have entries := found.entries.symm.trans whole.entries
  have bodies := found.bodies.symm.trans whole.bodies
  have length : rows.length = items.length := by simpa using congrArg List.length entries
  obtain ⟨_, type⟩ := found.type
  have minors := foldr_pi (by simpa using length) (VLean.Expr.pi.inj (type.symm.trans whole.type)).2
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp at_
  have row : rows[j]? = some (rows[j]'(length ▸ inside)) := List.getElem?_eq_getElem _
  have entry := congrArg (·[j]?) entries
  have body := congrArg (·[j]?) bodies
  have minor := congrArg (·[j]?) minors
  simp only [List.getElem?_map, row, at_, Option.map_some, Option.some.injEq] at entry body minor
  have good := whole.good j x at_
  have mold := found.mold _ (List.getElem_mem (length ▸ inside))
  rw [minor] at mold
  obtain ⟨_, const⟩ := found.entry _ (List.getElem_mem (length ▸ inside))
  rw [entry, good.entry] at const
  exact ⟨_, found.gives j _ row, (VLean.Expr.const.inj const).1.symm,
    (mold.unique (mold_of_form good.form)).1, body⟩

end VLean.K.History.Direct
