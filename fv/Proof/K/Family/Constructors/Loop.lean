import Proof.K.Family.Constructors.Forms
import Proof.K.Family.Constructors.Names

/-! The constructor loop, bus `DirectPrefix` (51). A request at a prefix of
the constructor array recovers its constructors in order, the rule bodies
beside them and the minor premises consumed from the recursor type. The
induction is on the identifier of the prefix, which decreases at each step. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructors
open Swirl Expressions Core Core.Families
open LevelNorm (on eq need natural)
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame}
  {K : Key} {q first nu ty recTy : F} {name recName : List F} {large : Bool} {u : Level}

/-- What a request of the loop says: the constructors of a prefix, the bodies
of their rules, the recursor type with their minor premises in front of the
cursor, and whether a constructor is recursive. -/
structure Loop (traces : List (Option Trace)) (events : List Event) (d : Decoders) (K : Key)
    (q first nu recTy : F) (name recName : List F) (large : Bool) (xs rules cursor flag : F)
    (items : List Item) : Prop where
  entries : Arrays.readArray d traces xs = items.map (readExpr d traces ·.entry)
  bodies : Arrays.readArray d traces rules = items.map (readExpr d traces ·.rhs)
  type : ∃ motive, readExpr d traces recTy =
    .pi motive ((items.map (readExpr d traces ·.minor)).foldr .pi (readExpr d traces cursor))
  flag : flag = if items.any (·.recursive) then 1 else 0
  good : ∀ j x, items[j]? = some x → Good traces events d K q first nu recTy name recName large
    (Arrays.readArray d traces K.ctors).length j x

/-- Every provider of the loop is a first row or a step. -/
theorem loop_cases (set : Setting key params pvs heights traces events d)
    (H : Header traces events d K q first nu ty recTy name recName large u)
    {isK xs rules cursor flag : F} {chain : List F}
    (sent : ((51, K.fields ++ [isK, xs, rules, cursor, flag] ++ chain), (1 : F)) ∈ events) :
    Step traces events d K q first nu recTy name recName large isK xs rules cursor flag ∨
      Loop traces events d K q first nu recTy name recName large xs rules cursor flag [] := by
  obtain ⟨m, among, r, live, message⟩ := provider_of_request set.store.batch
    (bus_of_inventory set.checked (bus := 51) (members := loopMembers) (by simp [buses])) (by decide) sent
  obtain ⟨former, recursor, ctors, plain, head, major, prop⟩ := K
  simp only [loopMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl <;>
    simp only [nullary, unary, field, start, List.map_cons, total, Key.fields, List.cons_append,
      List.nil_append, List.cons.injEq] at message <;>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := message
  · exact .inl (step_nullary set live rfl H)
  · exact .inl (step_unary set live rfl H)
  · exact .inl (step_field set live rfl H)
  · refine .inr ⟨?_, ?_, ⟨readExpr d traces (cell r.cur 75), ?_⟩, rfl, by simp⟩
    · exact list_nil set.store live (id := 13) (start := 16) (by decide) (by decide)
    · exact list_nil set.store live (id := 14) (start := 22) (by decide) (by decide)
    · obtain ⟨_, slot, _⟩ := H.recursor
      have same := (slot_of_live live (id := 9) (start := 51) (by decide)).agree set.store slot
      rw [← same.2.2.1]
      exact node_pi set.store live (id := 53) (start := 74) (by decide) (by decide)

/-- **The constructor loop.** Every request of the loop recovers the
constructors of its prefix. -/
theorem loop_of_request (set : Setting key params pvs heights traces events d)
    (H : Header traces events d K q first nu ty recTy name recName large u)
    {isK xs rules cursor flag : F} {chain : List F}
    (sent : ((51, K.fields ++ [isK, xs, rules, cursor, flag] ++ chain), (1 : F)) ∈ events) :
    ∃ items, Loop traces events d K q first nu recTy name recName large xs rules cursor flag items := by
  induction rank : xs.val using Nat.strong_induction_on generalizing xs rules cursor flag chain with
  | ind _ ih =>
    rcases loop_cases set H sent with ⟨x, xs', rules', cursor', flag', grow, good⟩ | empty
    · obtain ⟨_, prior⟩ := grow.prior
      obtain ⟨items, before⟩ := ih _ (rank ▸ grow.smaller) prior rfl
      obtain ⟨motive, type⟩ := before.type
      refine ⟨items ++ [x], ?_, ?_, ⟨motive, ?_⟩, ?_, ?_⟩
      · rw [grow.entries, before.entries, List.map_append, List.map_singleton]
      · rw [grow.bodies, before.bodies, List.map_append, List.map_singleton]
      · rw [type, grow.binder, List.map_append, List.foldr_append]
        rfl
      · rw [grow.flag, before.flag]
        cases loop : x.recursive <;> simp [loop]
      · intro j y at_
        have length : (Arrays.readArray d traces xs').length = items.length := by simp [before.entries]
        rcases Nat.lt_trichotomy j items.length with lt | rfl | gt
        · exact before.good j y (by rwa [List.getElem?_append_left lt] at at_)
        · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at at_
          obtain rfl : x = y := by simpa using at_
          rw [← length]
          exact good
        · rw [List.getElem?_eq_none (by simp; omega)] at at_
          cases at_
    · exact ⟨[], empty⟩

/-! ### The whole block -/

/-- The constructors of a direct block, recovered from its closing request. -/
structure Whole (traces : List (Option Trace)) (events : List Event) (d : Decoders) (K : Key)
    (q first nu recTy rules : F) (name recName : List F) (large : Bool) (items : List Item) : Prop where
  entries : Arrays.readArray d traces K.ctors = items.map (readExpr d traces ·.entry)
  bodies : Arrays.readArray d traces rules = items.map (readExpr d traces ·.rhs)
  type : readExpr d traces recTy =
    .pi (.pi (readExpr d traces K.major) (.sort (if large then .param 0 else .zero)))
      ((items.map (readExpr d traces ·.minor)).foldr .pi
        (.pi (readExpr d traces K.major) (.app (.bvar (items.length + 1)) (.bvar 0))))
  nonempty : 0 < items.length
  good : ∀ j x, items[j]? = some x →
    Good traces events d K q first nu recTy name recName large items.length j x

theorem whole_of_closing (set : Setting key params pvs heights traces events d)
    (H : Header traces events d K q first nu ty recTy name recName large u) {isK rules result flag : F}
    (close : Closing traces events d K isK rules result flag large) :
    ∃ items, Whole traces events d K q first nu recTy rules name recName large items ∧
      flag = if items.any (·.recursive) then 1 else 0 := by
  obtain ⟨_, sent⟩ := close.loop
  obtain ⟨items, loop⟩ := loop_of_request set H sent
  have length : (Arrays.readArray d traces K.ctors).length = items.length := by simp [loop.entries]
  obtain ⟨motive, type⟩ := loop.type
  obtain ⟨rest, shape⟩ := H.motive
  have motives := (VLean.Expr.pi.inj (type.symm.trans shape)).1
  refine ⟨items, ⟨loop.entries, loop.bodies, ?_, length ▸ H.nonempty, ?_⟩, loop.flag⟩
  · rw [type, motives, close.result, length]
  · rw [← length]
    exact loop.good

/-- The slots of the constructors are distinct. A repeated slot would give one
name to two ordinals. -/
theorem Whole.slots_nodup (set : Setting key params pvs heights traces events d)
    (names : Names.checkInventory key = true) {rules : F} {items : List Item}
    (whole : Whole traces events d K q first nu recTy rules name recName large items) :
    (items.map (·.name)).Nodup ∧ (items.map (·.slot)).Nodup := by
  have ordinal {i j : Nat} {x y : Item} (hx : items[i]? = some x) (hy : items[j]? = some y)
      (same : x.name = y.name) : i = j := by
    obtain ⟨a, rfl, left⟩ := (whole.good i x hx).listed
    obtain ⟨b, rfl, right⟩ := (whole.good j y hy).listed
    rw [same] at left
    exact congrArg Fin.val (Names.same_name set.store.batch names left right).1
  constructor <;> rw [List.nodup_iff_getElem?_ne_getElem?]
  all_goals
    intro i j lt inside same
    rw [List.length_map] at inside
    simp only [List.getElem?_map, List.getElem?_eq_getElem inside,
      List.getElem?_eq_getElem (Nat.lt_trans lt inside), Option.map_some, Option.some.injEq] at same
    have hx := List.getElem?_eq_getElem (Nat.lt_trans lt inside)
    have hy := List.getElem?_eq_getElem inside
  · exact absurd (ordinal hx hy same) (Nat.ne_of_lt lt)
  · have right := (whole.good _ _ hy).slot
    rw [← same] at right
    exact absurd (ordinal hx hy ((whole.good _ _ hx).slot.agree set.store right).2.2.2.2.2)
      (Nat.ne_of_lt lt)

end VLean.K.Family.Constructors
