import Proof.K.Judgment.StringRules.Inventory
import Proof.K.Judgment.Stuck.Premises

/-! The judgment providers of AIR 233. A provider row of the group on the
DefEq or Red bus is a selected row of `defeq-string`, `red-proj-string` or
`red-iota-string`, and the columns of its message are the operands and the
rank of the judgment. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StringRules
open Swirl Expressions JudgmentRouting
open LevelNorm (Member Split on eq need natural)
open Normal (Active)
local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {m : Member} {r : Frame}

/-- A selected row of an AIR that has what the member lists. -/
theorem active_of_row {a : Air} {out : List Event}
    (bounds : Range.LookupBounds events) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ events) (matched : m.matches a = true)
    (live : cell r.cur m.selector = 1) : Active params events m r :=
  ⟨live, fun mem => (row_total accepted).1 _ (m.zero_mem matched mem),
    fun mem => included _ (L.row_emit accepted (m.read_mem matched mem)),
    fun mem gate => (Range.split_of_row bounds accepted included (m.split_mem matched mem) gate).2⟩

/-- A record request whose identifier is stored apart from its fields. -/
theorem fields (h : Active params events m r) {bus id start width : Nat}
    (mem : need m.selector bus (c id :: (List.range' start width).map c) ∈ m.reads) :
    ((bus, cell r.cur id :: L.cols r.cur start width), (1 : F)) ∈ events := by
  simpa only [List.map_cons, L.cols, List.map_map, Function.comp_def, total] using h.request mem

/-- An application record whose identifier is stored apart from its fields. -/
theorem app_at {d : Decoders} (h : Active params events m r)
    (store : Application.Store key params pvs heights traces events d) {id start : Nat}
    (mem : need m.selector 3 (c id :: (List.range' start 8).map c) ∈ m.reads)
    (tag : eq m.selector start (.lit 4) ∈ m.zeros) :
    readExpr d traces (cell r.cur id) =
      .app (readExpr d traces (cell r.cur (start + 1))) (readExpr d traces (cell r.cur (start + 2))) :=
  store.app (z := cell r.cur (start + 3)) (l := cell r.cur (start + 4)) (f := cell r.cur (start + 5))
    (p := cell r.cur (start + 6)) (a := cell r.cur (start + 7)) (fields h mem)
    (h.column (rhs := .lit 4) tag)

/-- An application record stored with its identifier. -/
theorem app_record {d : Decoders} (h : Active params events m r)
    (store : Application.Store key params pvs heights traces events d) {start : Nat}
    (mem : Normal.record m.selector 3 start 9 ∈ m.reads)
    (tag : eq m.selector (start + 1) (.lit 4) ∈ m.zeros) :
    readExpr d traces (cell r.cur start) =
      .app (readExpr d traces (cell r.cur (start + 2))) (readExpr d traces (cell r.cur (start + 3))) :=
  store.app (h.expr mem).fields (h.column (rhs := .lit 4) tag)

/-- The successor of a bounded value does not wrap around. -/
theorem succ_val {x : F} (bound : x.val < 2 ^ 28) : (1 + x).val = x.val + 1 := by
  have one : (1 : F).val = 1 := rfl
  rw [Fin.val_add, one, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The four judgment registers of the group. -/
theorem route_cases {route : Route} (listed : route ∈ routes) (air : route.air = 233) :
    route = ⟨233, 121, 21, [.cur 6, .cur 15, .lit 0, .cur 45], 354, .grouped 3⟩ ∨
    route = ⟨233, 122, 21, [.cur 6, .cur 15, .lit 1, .cur 45], 355, .groupedStrict 3 50⟩ ∨
    route = ⟨233, 168, 20, [.cur 37, .cur 46, .cur 139], 356, .grouped 4⟩ ∨
    route = ⟨233, 251, 20, [.cur 46, .cur 55, .cur 273], 357, .grouped 5⟩ := by
  have mem : route ∈ routes.filter (fun u => u.air == 233) :=
    List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr air⟩
  change route ∈ [_, _, _, _] at mem
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using mem

/-- The AIR of a provider row of the group has what a judgment member lists. -/
theorem matched_of_provider {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {bus : Nat} {message : List F}
    (inventory : checkInventory key = true)
    (provider : ProviderRow key route a params pvs traces trace pv j out events bus message)
    (selected : route.air = 233) (listed : m ∈ judgments) (air : m.air = 233) :
    m.matches a = true := by
  have present := List.all_eq_true.mp (Bool.and_eq_true_iff.mp inventory).2 m listed
  have airAt := provider.airAt
  rw [selected, ← air] at airAt
  simpa only [airAt, Option.any_some] using present

/-- A DefEq provider row of the group is a selected `defeq-string` row. The
strict provider is live only on rows whose strict flag is set. -/
theorem defeq_of_provider {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F} {mode : Bool}
    (inventory : checkInventory key = true) (routing : Routing key params pvs traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, rank])
    (selected : route.air = 233) :
    Active params events defeq (frameAt trace pv j) ∧ cell (frameAt trace pv j).cur 6 = x ∧
      cell (frameAt trace pv j).cur 15 = y ∧ cell (frameAt trace pv j).cur 45 = rank ∧
      (mode = true → cell (frameAt trace pv j).cur 50 = 1) := by
  have matched : defeq.matches a = true :=
    matched_of_provider inventory provider selected (.head _) rfl
  obtain ⟨_, _, _, sent⟩ := provider.received
  have live := provider.live
  have bus : route.bus = 21 := congrArg (fun e : Event => e.1.1) sent
  have values := congrArg (fun e : Event => e.1.2) sent
  rcases route_cases provider.listed selected with rfl | rfl | rfl | rfl
  · simp only [emit, Route.provider, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at values
    obtain ⟨rfl, rfl, flag, rfl⟩ := values
    refine ⟨active_of_row routing.range provider.accepted provider.included matched live,
      rfl, rfl, rfl, ?_⟩
    rintro rfl
    exact absurd flag (by decide)
  · simp only [emit, Route.provider, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at values
    obtain ⟨rfl, rfl, _, rfl⟩ := values
    exact ⟨active_of_row routing.range provider.accepted provider.included matched live.1,
      rfl, rfl, rfl, fun _ => live.2⟩
  · exact absurd bus (by decide)
  · exact absurd bus (by decide)

/-- A Red provider row of `red-proj-string`. -/
theorem proj_of_provider {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F}
    (inventory : checkInventory key = true) (routing : Routing key params pvs traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x, y, rank])
    (selected : route.air = 233) (register : route.register = 168) :
    Active params events projString (frameAt trace pv j) ∧ cell (frameAt trace pv j).cur 37 = x ∧
      cell (frameAt trace pv j).cur 46 = y ∧ cell (frameAt trace pv j).cur 139 = rank := by
  have matched : projString.matches a = true :=
    matched_of_provider inventory provider selected (.tail _ (.tail _ (.head _))) rfl
  obtain ⟨_, _, _, sent⟩ := provider.received
  have live := provider.live
  have values := congrArg (fun e : Event => e.1.2) sent
  rcases route_cases provider.listed selected with rfl | rfl | rfl | rfl
  · exact absurd register (by decide)
  · exact absurd register (by decide)
  · simp only [emit, Route.provider, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at values
    obtain ⟨rfl, rfl, rfl⟩ := values
    exact ⟨active_of_row routing.range provider.accepted provider.included matched live,
      rfl, rfl, rfl⟩
  · exact absurd register (by decide)

/-- A Red provider row of `red-iota-string`. -/
theorem iota_of_provider {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F}
    (inventory : checkInventory key = true) (routing : Routing key params pvs traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x, y, rank])
    (selected : route.air = 233) (register : route.register = 251) :
    Active params events iotaString (frameAt trace pv j) ∧ cell (frameAt trace pv j).cur 46 = x ∧
      cell (frameAt trace pv j).cur 55 = y ∧ cell (frameAt trace pv j).cur 273 = rank := by
  have matched : iotaString.matches a = true :=
    matched_of_provider inventory provider selected (.tail _ (.tail _ (.tail _ (.head _)))) rfl
  obtain ⟨_, _, _, sent⟩ := provider.received
  have live := provider.live
  have values := congrArg (fun e : Event => e.1.2) sent
  rcases route_cases provider.listed selected with rfl | rfl | rfl | rfl
  · exact absurd register (by decide)
  · exact absurd register (by decide)
  · exact absurd register (by decide)
  · simp only [emit, Route.provider, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at values
    obtain ⟨rfl, rfl, rfl⟩ := values
    exact ⟨active_of_row routing.range provider.accepted provider.included matched live,
      rfl, rfl, rfl⟩

/-- The Red providers of the group are the registers 168 and 251. -/
theorem red_register {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {message : List F}
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 message)
    (selected : route.air = 233) : route.register = 168 ∨ route.register = 251 := by
  obtain ⟨_, _, _, sent⟩ := provider.received
  have bus : route.bus = 20 := congrArg (fun e : Event => e.1.1) sent
  rcases route_cases provider.listed selected with rfl | rfl | rfl | rfl
  · exact absurd bus (by decide)
  · exact absurd bus (by decide)
  · exact .inl rfl
  · exact .inr rfl

end VLean.K.Judgment.StringRules
