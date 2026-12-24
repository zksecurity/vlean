import Proof.K.Judgment.Grouped.Inventory
import Proof.K.Judgment.Stuck.Premises

/-! A routed Red or DefEq provider on AIR 234 is the selected row of one
listed member. The routing inventory gives the register, the message and
the selector of the row. The layout guard gives the polynomials, requests
and range checks of the member on that row. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl Expressions JudgmentRouting
open LevelNorm (Member)
open Normal (Active)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {traces : List (Option Trace)} {events : List Event}
  {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
  {bus : Nat} {msg : List F}

/-- The selected row of a routed provider satisfies its member. -/
theorem active {m : Member} (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events bus msg)
    (selected : route.air = 234) (listed : m ∈ members)
    (live : cell (frameAt trace pv j).cur m.selector = 1) :
    Active params events m (frameAt trace pv j) := by
  have airAt := provider.airAt
  rw [selected] at airAt
  have matched := matches_at inventory listed airAt
  exact ⟨live, fun mem => (row_total provider.accepted).1 _ (m.zero_mem matched mem),
    fun mem => provider.included _ (L.row_emit provider.accepted (m.read_mem matched mem)),
    fun mem gate => (Range.split_of_row routing.range provider.accepted provider.included
      (m.split_mem matched mem) gate).2⟩

theorem route_bus
    (provider : ProviderRow key route a params pvs traces trace pv j out events bus msg) :
    route.bus = bus := by
  obtain ⟨_, _, _, sent⟩ := provider.received
  exact congrArg (fun e : Event => e.1.1) sent

theorem route_message
    (provider : ProviderRow key route a params pvs traces trace pv j out events bus msg) :
    route.message.map (total params (frameAt trace pv j)) = msg := by
  obtain ⟨_, _, _, sent⟩ := provider.received
  exact congrArg (fun e : Event => e.1.2) sent

/-- The Red providers of AIR 234 in the routing inventory. -/
def redRoutes : List Route := [
  ⟨234, 36, 20, [.cur 56, .cur 65, .cur 131], 347, .grouped 0⟩,
  ⟨234, 82, 20, [.cur 74, .cur 83, .cur 149], 348, .grouped 1⟩,
  ⟨234, 579, 20, [.cur 54, .cur 63, .cur 272], 363, .grouped 13⟩]

/-- The DefEq providers of AIR 234 in the routing inventory. -/
def defeqRoutes : List Route := [
  ⟨234, 399, 21, [.cur 32, .cur 50, .lit 0, .cur 102], 357, .grouped 10⟩,
  ⟨234, 400, 21, [.cur 32, .cur 50, .lit 1, .cur 102], 358, .groupedStrict 10 107⟩,
  ⟨234, 443, 21, [.cur 14, .cur 35, .lit 0, .cur 95], 359, .grouped 11⟩,
  ⟨234, 444, 21, [.cur 14, .cur 35, .lit 1, .cur 95], 360, .groupedStrict 11 100⟩,
  ⟨234, 496, 21, [.cur 14, .cur 39, .lit 0, .cur 123], 361, .grouped 12⟩,
  ⟨234, 497, 21, [.cur 14, .cur 39, .lit 1, .cur 123], 362, .groupedStrict 12 128⟩]

theorem red_route
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 msg)
    (selected : route.air = 234) : route ∈ redRoutes := by
  have mem : route ∈ routes.filter (fun u => u.air == 234 && u.bus == 20) :=
    List.mem_filter.mpr ⟨provider.listed, by simp [selected, route_bus provider]⟩
  exact mem

theorem defeq_route
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21 msg)
    (selected : route.air = 234) : route ∈ defeqRoutes := by
  have mem : route ∈ routes.filter (fun u => u.air == 234 && u.bus == 21) :=
    List.mem_filter.mpr ⟨provider.listed, by simp [selected, route_bus provider]⟩
  exact mem

end VLean.K.Judgment.Grouped
