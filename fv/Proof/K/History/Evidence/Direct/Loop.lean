import Proof.K.History.Evidence
import Proof.EndToEnd.Readback.Recursors.Direct

/-! The rows behind the constructor array of a direct block.

The inventory of the constructor loop (bus 51) and the inventory of the parent
search list different parts of the same three members of AIR 214. A provider of
the loop on a checked key satisfies both lists. Each position of a prefix of the
constructor array was added by one of these rows, at the key of the block, and
the ordinal in the address of this row is the position. -/

set_option autoImplicit false
namespace VLean.K.History.Direct
open Swirl J0 Expressions
open LevelNorm (Member need)
open Judgment.Normal (Active checkBus provider_of_request)
open Family.Constructors (Setting Header StepShape)
open Family.Parent (Block directChild directCtors plainCtor recursiveCtor laterCtor)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The parts of two members with the same provider. -/
def joint (m extra : Member) : Member :=
  { m with zeros := m.zeros ++ extra.zeros, reads := m.reads ++ extra.reads }

/-- An AIR that has the content of a second member has the joint member. -/
theorem checkBus_joint {key : OracleCircuit} {bus : Nat} {pairs : List (Member × Member)}
    (checked : checkBus key bus (pairs.map (·.1)) = true)
    (extra : ∀ p ∈ pairs, ∀ a, key.circuit.airs[p.1.air]? = some a →
      (∀ e ∈ p.2.zeros, e ∈ a.zeros) ∧ ∀ it ∈ p.2.reads, it ∈ a.interactions) :
    checkBus key bus (pairs.map fun p => joint p.1 p.2) = true := by
  simp only [checkBus, Bool.and_eq_true, List.any_map, List.all_map] at checked ⊢
  refine ⟨checked.1, List.all_eq_true.mpr fun p mem => ?_⟩
  have own := List.all_eq_true.mp checked.2 p mem
  simp only [Function.comp_apply] at own ⊢
  change (key.circuit.airs[p.1.air]?).any _ = true
  cases at_ : key.circuit.airs[p.1.air]? with
  | none => rw [at_] at own; cases own
  | some a =>
    rw [at_] at own
    obtain ⟨zeros, reads⟩ := extra p mem a at_
    simp only [Option.any_some, Member.matches, Bool.and_eq_true, List.all_eq_true,
      List.contains_iff_mem] at own ⊢
    obtain ⟨⟨⟨⟨provider, off⟩, zeros'⟩, reads'⟩, splits⟩ := own
    refine ⟨⟨⟨⟨provider, off⟩, fun e mem => ?_⟩, fun it mem => ?_⟩, splits⟩
    · exact (List.mem_append.mp mem).elim (zeros' e) (zeros e)
    · exact (List.mem_append.mp mem).elim (reads' it) (reads it)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {m extra : Member}

theorem active_left (h : Active params events (joint m extra) r) : Active params events m r :=
  ⟨h.live, fun mem => h.zero (List.mem_append_left _ mem), fun mem => h.send (List.mem_append_left _ mem),
    h.bound⟩

theorem active_right (h : Active params events (joint m extra) r) (gate : extra.selector = m.selector)
    (splits : extra.splits = []) : Active params events extra r :=
  ⟨by rw [gate]; exact h.live, fun mem => h.zero (List.mem_append_right _ mem),
    fun mem => h.send (List.mem_append_right _ mem), fun mem => by rw [splits] at mem; cases mem⟩

/-- The members of the loop beside the rows of the parent search. The first
row of the loop admits no constructor. -/
def loopPairs : List (Member × Member) :=
  [(Family.Constructors.nullary, directChild plainCtor),
    (Family.Constructors.unary, directChild recursiveCtor),
    (Family.Constructors.field, directChild laterCtor),
    (Family.Constructors.start, { Family.Constructors.start with zeros := [], reads := [] })]

/-- The joint inventory follows from the two inventories. -/
theorem loop_joint (loop : Family.Constructors.checkInventory key = true)
    (parents : Family.Parent.checkInventory key = true) :
    checkBus key 51 (loopPairs.map fun p => joint p.1 p.2) = true := by
  refine checkBus_joint (Family.Constructors.bus_of_inventory loop (bus := 51)
    (members := Family.Constructors.loopMembers) (by simp [Family.Constructors.buses])) ?_
  simp only [Family.Parent.checkInventory, Bool.and_eq_true] at parents
  have child {b : Block} (listed : b ∈ directCtors) {a : Air}
      (at_ : key.circuit.airs[b.air]? = some a) :
      (∀ e ∈ (directChild b).zeros, e ∈ a.zeros) ∧ ∀ it ∈ (directChild b).reads, it ∈ a.interactions := by
    have content := List.all_eq_true.mp parents.2 (directChild b)
      (List.mem_cons_of_mem _ (List.mem_map_of_mem listed))
    change (key.circuit.airs[b.air]?).any _ = true at content
    rw [at_] at content
    simp only [Option.any_some, Nested.Header.contains, Bool.and_eq_true, List.all_eq_true,
      List.contains_iff_mem] at content
    exact ⟨content.1.1.2, content.1.2⟩
  intro p mem a at_
  simp only [loopPairs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact child (b := plainCtor) (by simp [directCtors]) at_
  · exact child (b := recursiveCtor) (by simp [directCtors]) at_
  · exact child (b := laterCtor) (by simp [directCtors]) at_
  · exact ⟨fun _ mem => absurd mem List.not_mem_nil, fun _ mem => absurd mem List.not_mem_nil⟩

/-- Some row admits the constructor at position `j` of the block of `former`:
the slot in this row is the one that the entry `e` of the array names. -/
def RowAt (params : Array F) (events : List Event) (d : Decoders) (former : F)
    (j : Nat) (e : VLean.Expr) : Prop :=
  ∃ b ∈ directCtors, ∃ r, Active params events (directChild b) r ∧ cell r.cur 4 = former ∧
    (total params r b.ordinal).val = j ∧ ∃ us, e = .const (d.slot (cell r.cur 13)) us

/-- **The rows of the loop.** Every position of the prefix that a request of the
loop names has its row. -/
theorem rows_of_request (set : Setting key params pvs heights traces events d)
    (parents : Family.Parent.checkInventory key = true) {K : Family.Constructors.Key} {q first nu ty recTy : F}
    {name recName : List F} {large : Bool} {u : Level}
    (H : Header traces events d K q first nu ty recTy name recName large u) {isK xs : F} {rest : List F}
    (sent : ((51, K.fields ++ isK :: xs :: rest), (1 : F)) ∈ events) :
    ∀ j e, (Arrays.readArray d traces xs)[j]? = some e → RowAt params events d K.former j e := by
  induction rank : xs.val using Nat.strong_induction_on generalizing xs isK rest with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ := provider_of_request set.store.batch
      (loop_joint set.checked parents) (by decide) sent
    -- A step adds the last position, and the shorter prefix has the others.
    have step {m : Member} {s l isK' flag : Nat} {out count : Swirl.Expr} {b : Block}
        (shape : StepShape m s l isK' flag out count) (listed : b ∈ directCtors)
        (own : Active params events m r) (child : Active params events (directChild b) r)
        (keys : K.fields = [cell r.cur 4, cell r.cur 5, cell r.cur 6, cell r.cur 7, cell r.cur 8,
          cell r.cur 12, cell r.cur 11]) (array : cell r.cur 16 = xs)
        (flags : ∃ recursive : Bool, total params r out = if recursive then 1 else cell r.cur flag)
        (ordinal : b.ordinal = .add (k (-1)) (c (l+3))) :
        ∀ j e, (Arrays.readArray d traces xs)[j]? = some e →
          RowAt params events d K.former j e := by
      obtain ⟨recursive, flags⟩ := flags
      obtain ⟨grow, _, _, _, inside, length, _, small, _⟩ :=
        Family.Constructors.step_common set shape own rfl recursive flags keys H
      have entry := Family.Constructors.node_const set.store own (id := 14) (start := 151+s)
        (by cases shape <;> decide) (by cases shape <;> decide)
      rw [show cell r.cur (151 + s + 1) = cell r.cur 13 from
        own.column (rhs := c 13) (by cases shape <;> decide)] at entry
      obtain ⟨_, prior⟩ := grow.prior
      have before := ih _ (rank ▸ array ▸ grow.smaller) (by simpa using prior) rfl
      have entries := grow.entries
      rw [array] at entries
      intro j e at_
      rw [entries] at at_
      rcases Nat.lt_trichotomy j (Arrays.readArray d traces (cell r.cur 9)).length with lt | rfl | gt
      · exact before j e (by rwa [List.getElem?_append_left lt] at at_)
      · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at at_
        refine ⟨b, listed, r, child, ?_, ?_, _, (Option.some.inj at_).symm.trans entry⟩
        · exact (List.cons.inj keys).1.symm
        · rw [ordinal]
          change (-1 + cell r.cur (l+3)).val = _
          rw [Family.Constructors.pred_val (by omega), length, Nat.add_sub_cancel]
      · rw [List.getElem?_eq_none (by simp; omega)] at at_
        cases at_
    simp only [loopPairs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl
    · have own := active_left live
      have child := active_right live rfl rfl
      obtain ⟨former, recursor, ctors, plain, head, major, prop⟩ := K
      simp only [joint, Family.Constructors.nullary, List.map_cons, total, Family.Constructors.Key.fields, List.cons_append,
        List.nil_append, List.cons.injEq] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, array, _⟩ := message
      exact step .nullary (by simp [directCtors]) own child rfl array ⟨false, rfl⟩ rfl
    · have own := active_left live
      have child := active_right live rfl rfl
      obtain ⟨former, recursor, ctors, plain, head, major, prop⟩ := K
      simp only [joint, Family.Constructors.unary, List.map_cons, total, Family.Constructors.Key.fields, List.cons_append,
        List.nil_append, List.cons.injEq] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, array, _⟩ := message
      exact step .unary (by simp [directCtors]) own child rfl array ⟨true, rfl⟩ rfl
    · have own := active_left live
      have child := active_right live rfl rfl
      obtain ⟨former, recursor, ctors, plain, head, major, prop⟩ := K
      simp only [joint, Family.Constructors.field, List.map_cons, total, Family.Constructors.Key.fields, List.cons_append,
        List.nil_append, List.cons.injEq] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, array, _⟩ := message
      exact step .field (by simp [directCtors]) own child rfl array ⟨false, rfl⟩ rfl
    · have empty := Family.Constructors.list_nil set.store (active_left live) (id := 13) (start := 16)
        (by decide) (by decide)
      obtain ⟨former, recursor, ctors, plain, head, major, prop⟩ := K
      simp only [joint, Family.Constructors.start, List.map_cons, total, Family.Constructors.Key.fields, List.cons_append,
        List.nil_append, List.cons.injEq] at message
      obtain ⟨_, _, _, _, _, _, _, _, array, _⟩ := message
      intro j e at_
      rw [← array, empty] at at_
      cases at_

end VLean.K.History.Direct
