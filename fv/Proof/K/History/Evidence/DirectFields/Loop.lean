import Proof.K.Family.Constructors
import Proof.K.Family.DataFields
import Proof.K.Family.Decoded.Target

/-! The rows of the constructor loop as providers of constructor data.

A request of the loop at a prefix of the constructor array recovers one row of
AIR 214 for each position of the prefix. Such a row is a local source of a
constructor data message, whatever its multiplicity, and the number of fields in
its message is the one that the shape of its minor premise shows. The minor
premises are in the type of the recursor, so two decodings of one loop have the
same numbers of fields and the same recursive constructors. -/

set_option autoImplicit false
namespace VLean.K.History.Direct
open Swirl J0 Expressions
open Judgment.Normal (Active checkBus)
open Nested.Header (RowAt)
open Family.Constructors (Setting Header Item Form StepShape)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

/-- The selected row of a listed member satisfies the constraints of the member. -/
theorem active_of_place (batch : Expressions.Batch key params pvs heights traces events) {bus : Nat}
    {members : List LevelNorm.Member} (routes : checkBus key bus members = true) {m : LevelNorm.Member}
    (among : m ∈ members) {j : Nat} {a : Air} {r : Frame} (place : RowAt key pvs traces m.air j a r)
    (live : cell r.cur m.selector = 1) : Active params events m r := by
  have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp routes).2 m among
  have shape : m.matches a = true := by simpa only [place.1, Option.any_some] using check
  obtain ⟨out, accepted, included⟩ := place.checked batch.evaluation
  exact ⟨live, fun mem => (row_total accepted).1 _ (m.zero_mem shape mem),
    fun mem => included _ (L.row_emit accepted (m.read_mem shape mem)),
    fun mem gate => (Range.split_of_row batch.bounds accepted included (m.split_mem shape mem) gate).2⟩

/-! ### Minor premises -/

/-- The minor premise `e` belongs to a constructor with this number of fields,
which is recursive or not. -/
inductive Mold : Nat → Bool → VLean.Expr → Prop
  | nullary (f x : VLean.Expr) : Mold 0 false (.app f x)
  | recursive (a b e : VLean.Expr) : Mold 1 true (.pi a (.pi b e))
  | field (a f x : VLean.Expr) : Mold 1 false (.pi a (.app f x))

theorem Mold.unique {n n' : Nat} {b b' : Bool} {e : VLean.Expr} (h : Mold n b e) (h' : Mold n' b' e) :
    n = n' ∧ b = b' := by
  cases h <;> cases h' <;> exact ⟨rfl, rfl⟩

theorem mold_of_form {K : Family.Constructors.Key} {q first nu recTy : F} {large : Bool} {n j : Nat} {x : Item}
    (h : Form traces events d K q first nu recTy large n j x) :
    Mold x.fields x.recursive (readExpr d traces x.minor) := by
  cases h with
  | nullary count ordinary _ minor => rw [count, ordinary, minor]; exact .nullary ..
  | recursive count loop _ minor => rw [count, loop, minor]; exact .recursive ..
  | field _ _ count ordinary _ _ _ _ minor => rw [count, ordinary, minor]; exact .field ..

/-- The binders of a telescope of known length are determined. -/
theorem foldr_pi {xs ys : List VLean.Expr} {e e' : VLean.Expr} (len : xs.length = ys.length)
    (same : xs.foldr .pi e = ys.foldr .pi e') : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => cases len
    | cons y ys =>
      obtain ⟨rfl, rest⟩ := VLean.Expr.pi.inj same
      rw [ih (Nat.succ.inj len) rest]

/-! ### The rows -/

/-- A row of the batch declares the constructor of this item: it is a local
source of constructor data for the slot, with the number of fields. -/
def Supplied (key : OracleCircuit) (params : Array F) (events : List Event) (x : Item) : Prop :=
  ∃ s ∈ Family.DataFields.locals, s.bus = 85 ∧ ∃ (a : Air) (r : Frame) (out : List Event),
    a ∈ key.circuit.airs ∧ a.id = s.air ∧ row a params r = some out ∧ (∀ e ∈ out, e ∈ events) ∧
      cell r.cur s.gate = 1 ∧ cell r.cur s.slot = x.slot ∧
      ∃ nf : F, s.values.map (total params r) = [0, nf] ∧ nf.val = x.fields

/-- What the rows behind a request of the loop say about its prefix. -/
structure LoopRows (key : OracleCircuit) (params : Array F) (traces : List (Option Trace))
    (events : List Event) (d : Decoders) (recTy xs cursor flag : F) (items : List Item) : Prop where
  entries : Arrays.readArray d traces xs = items.map (readExpr d traces ·.entry)
  type : ∃ motive, readExpr d traces recTy =
    .pi motive ((items.map (readExpr d traces ·.minor)).foldr .pi (readExpr d traces cursor))
  flag : flag = if items.any (·.recursive) then 1 else 0
  mold : ∀ x ∈ items, Mold x.fields x.recursive (readExpr d traces x.minor)
  entry : ∀ x ∈ items, ∃ us, readExpr d traces x.entry = .const (d.slot x.slot) us
  supplied : ∀ x ∈ items, Supplied key params events x

/-- **The rows of the loop.** Each position of the prefix has a row that
declares its constructor. -/
theorem loop_rows (set : Setting key params pvs heights traces events d) {K : Family.Constructors.Key}
    {q first nu ty recTy : F} {name recName : List F} {large : Bool} {u : Level}
    (H : Header traces events d K q first nu ty recTy name recName large u)
    {isK xs rules cursor flag : F} {chain : List F}
    (sent : ((51, K.fields ++ [isK, xs, rules, cursor, flag] ++ chain), (1 : F)) ∈ events) :
    ∃ items, LoopRows key params traces events d recTy xs cursor flag items := by
  induction rank : xs.val using Nat.strong_induction_on generalizing isK xs rules cursor flag chain with
  | ind _ ih =>
    have routes := Family.Constructors.bus_of_inventory set.checked (bus := 51)
      (members := Family.Constructors.loopMembers) (by simp [Family.Constructors.buses])
    obtain ⟨m, among, i, a, r, place, on_, message⟩ := Family.Decoded.place_of_request set.store.batch
      routes (by decide) sent
    have live := active_of_place set.store.batch routes among place on_
    -- A step adds its constructor to the shorter prefix.
    have step {m : LevelNorm.Member} {s l isK' flag' : Nat} {out count : Swirl.Expr}
        (shape : StepShape m s l isK' flag' out count) (own : Active params events m r)
        (place : RowAt key pvs traces m.air i a r) {fields : Nat} (recursive : Bool)
        (counts : (total params r count).val = fields)
        (flags : total params r out = if recursive then 1 else cell r.cur flag')
        (keys : K.fields = [cell r.cur 4, cell r.cur 5, cell r.cur 6, cell r.cur 7, cell r.cur 8,
          cell r.cur 12, cell r.cur 11])
        (array : cell r.cur 16 = xs) (cursors : cell r.cur (l+20) = cursor)
        (result : total params r out = flag)
        (mold : Mold fields recursive (readExpr d traces (cell r.cur (l+19))))
        {source : Family.DataFields.Source} (listed : source ∈ Family.DataFields.locals)
        (bus : source.bus = 85) (air : source.air = m.air) (gate : source.gate = m.selector)
        (slot : source.slot = 13) (values : source.values = [k 0, count]) :
        ∃ items, LoopRows key params traces events d recTy xs cursor flag items := by
      obtain ⟨grow, _⟩ := Family.Constructors.step_common set shape own counts recursive flags keys H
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
      have own : Supplied key params events x :=
        ⟨source, listed, bus, a, r, out, List.mem_of_getElem? place.1,
          ((HeightLimit.covers_at cover place.1).1).trans air.symm, accepted, included,
          gate ▸ own.live, by rw [slot], total params r count, by rw [values]; rfl, counts⟩
      refine ⟨items ++ [x], ?_, ⟨motive, ?_⟩, ?_, ?_, ?_, ?_⟩
      · rw [← array, grow.entries, before.entries, List.map_append, List.map_singleton]
      · rw [type, grow.binder, cursors, List.map_append, List.foldr_append]
        rfl
      · rw [← result, grow.flag, before.flag]
        cases recursive <;> simp
      all_goals
        intro y mem
        rcases List.mem_append.mp mem with mem | mem
      · exact before.mold y mem
      · cases List.mem_singleton.mp mem; exact mold
      · exact before.entry y mem
      · cases List.mem_singleton.mp mem; exact ⟨_, entry⟩
      · exact before.supplied y mem
      · cases List.mem_singleton.mp mem; exact own
    obtain ⟨former, recursor, ctors, plain, head, major, prop⟩ := K
    have store := set.store
    simp only [Family.Constructors.loopMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl <;>
      simp only [Family.Constructors.nullary, Family.Constructors.unary, Family.Constructors.field,
        Family.Constructors.start, List.map_cons, total, Family.Constructors.Key.fields, List.cons_append,
        List.nil_append, List.cons.injEq] at message <;>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, array, _, cursors, result, _⟩ := message
    · refine step .nullary live place (fields := 0) false rfl rfl rfl array cursors result ?_
        (source := Family.DataFields.locals[5]) (List.getElem_mem _) rfl rfl rfl rfl rfl
      have minor := Family.Constructors.node_app store live (id := 186) (start := 193) (by decide) (by decide)
      exact minor ▸ .nullary ..
    · refine step .unary live place (fields := 1) true rfl rfl rfl array cursors result ?_
        (source := Family.DataFields.locals[6]) (List.getElem_mem _) rfl rfl rfl rfl rfl
      have outer := Family.Constructors.node_pi store live (id := 194) (start := 201) (by decide) (by decide)
      have inner := Family.Constructors.node_pi store live (id := 203) (start := 209) (by decide) (by decide)
      rw [show readExpr d traces (cell r.cur (201 + 2)) = _ from inner] at outer
      exact outer ▸ .recursive ..
    · refine step .field live place (fields := 1) false rfl rfl rfl array cursors result ?_
        (source := Family.DataFields.locals[7]) (List.getElem_mem _) rfl rfl rfl rfl rfl
      have outer := Family.Constructors.node_pi store live (id := 200) (start := 207) (by decide) (by decide)
      have inner := Family.Constructors.node_app store live (id := 209) (start := 215) (by decide) (by decide)
      rw [show readExpr d traces (cell r.cur (207 + 2)) = _ from inner] at outer
      exact outer ▸ .field ..
    · subst array cursors result
      refine ⟨[], ?_, ⟨readExpr d traces (cell r.cur 75), ?_⟩, rfl, by simp, by simp, by simp⟩
      · exact Family.Constructors.list_nil store live (id := 13) (start := 16) (by decide) (by decide)
      · obtain ⟨_, slot, _⟩ := H.recursor
        have same := (Family.Constructors.slot_of_live live (id := 9) (start := 51) (by decide)).agree store slot
        rw [← same.2.2.1]
        exact Family.Constructors.node_pi store live (id := 53) (start := 74) (by decide) (by decide)

/-- **Two decodings of one loop agree.** The items of a decoded block and the
rows behind a request at its whole array have the same numbers of fields, the
same recursive constructors and the same slots. -/
theorem items_agree {K : Family.Constructors.Key} {q first nu recTy rules xs cursor flag : F} {name recName : List F}
    {large : Bool} {items rows : List Item}
    (whole : Family.Constructors.Whole traces events d K q first nu recTy rules name recName large items)
    (array : xs = K.ctors) (found : LoopRows key params traces events d recTy xs cursor flag rows) :
    rows.map (fun x => (d.slot x.slot, x.fields, x.recursive)) =
      items.map (fun x => (d.slot x.slot, x.fields, x.recursive)) := by
  subst array
  have entries := found.entries.symm.trans whole.entries
  have length : rows.length = items.length := by simpa using congrArg List.length entries
  obtain ⟨_, type⟩ := found.type
  have minors := foldr_pi (by simpa using length) (VLean.Expr.pi.inj (type.symm.trans whole.type)).2
  refine List.ext_getElem (by simpa using length) fun i hi hj => ?_
  simp only [List.length_map] at hi hj
  have entry := congrArg (·[i]?) entries
  have minor := congrArg (·[i]?) minors
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.map_some,
    Option.some.injEq] at entry minor
  have good := whole.good i _ (List.getElem?_eq_getElem hj)
  have mold := found.mold _ (List.getElem_mem hi)
  rw [minor] at mold
  obtain ⟨fields, recursive⟩ := mold.unique (mold_of_form good.form)
  obtain ⟨_, const⟩ := found.entry _ (List.getElem_mem hi)
  rw [entry, good.entry] at const
  simp only [List.getElem_map, fields, recursive, (VLean.Expr.const.inj const).1]

end VLean.K.History.Direct
