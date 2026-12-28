import Proof.K.Judgment.Grouped.DeltaNat
import Proof.K.Judgment.Grouped.AppEv
import Proof.K.Judgment.Grouped.RedEv
import Proof.K.Judgment.Grouped.DeltaOpen
import Proof.K.Judgment.Grouped.IotaEta
import Proof.K.Judgment.Grouped.EtaFields
import Proof.K.Judgment.Stuck
import Proof.K.Judgment.Normal

/-! AIR 234 provides three reductions and six equality judgments. The
simultaneous induction supplies Normal and Stuck below the current rank,
and the declaration and rule reads are ranked at the limit of the induction.
The eta case reuses the ordinary recursor certificate. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context}

structure Checks (key : OracleCircuit) : Prop where
  rows : checkInventory key = true
  safe : checkNatSafe key = true
  apps : checkApps key = true
  major : checkEtaMajor key = true
  data : checkEtaData key = true
  fields : checkEtaFields key = true
  ranks : checkEtaRanks key = true

/-- The delta-nat Red providers of AIR 234, registers 36 and 82. -/
theorem red_delta_nat {limit : Nat} (inventory : checkInventory key = true)
    (store : Store key params pvs heights traces events d)
    (buses : JudgmentRouting.checkInventory key = true)
    (ranks : Ranks.checkProviderInventory key = true)
    (stuckRanks : Normal.checkStuckRanks key = true)
    (delta : Delta.checkInventory key = true)
    (arrayReader : d.readLevels = Arrays.readLevels traces)
    (classes : ReadsPrimitive d Γ.1 events)
    (levelInst : Constants.ReadsLInstS d traces events)
    (declarations : Constants.ReadsConstType key params pvs traces events d Γ limit)
    (values : Delta.ReadsConstValue key params pvs traces events d Γ limit)
    {x y k : F} {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} (lt : k.val < limit)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ k.val)
    (stuckEarlier : Normal.StuckBelow (d.reading traces) Γ events k.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x, y, k])
    (selected : route.air = 234) (register : route.register ≠ 579) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  have routing := Routing.of_batch store.batch buses ranks
  have valuesAt := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp delta).1).2
  have types := (Bool.and_eq_true_iff.mp delta).2
  have listed := red_route provider selected
  have message := route_message provider
  have live := provider.live
  simp only [redRoutes, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · simp only [List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    exact deltaNatLeft_row (active inventory routing provider rfl (.head _) live) store routing
      stuckRanks types valuesAt arrayReader classes levelInst (declarations.mono lt.le)
      (values.mono lt.le) earlier stuckEarlier
  · simp only [List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    exact deltaNatRight_row (active inventory routing provider rfl (.tail _ (.head _)) live)
      store routing stuckRanks types valuesAt arrayReader classes levelInst
      (declarations.mono lt.le) (values.mono lt.le) earlier stuckEarlier
  · exact (register rfl).elim

/-- The `red-iota-eta` provider of AIR 234, register 579. -/
theorem red_iota_eta {limit : Nat} (inventory : checkInventory key = true)
    (etaRows : checkEtaMajor key = true) (etaData : checkEtaData key = true)
    (etaFields : checkEtaFields key = true) (etaRanks : checkEtaRanks key = true)
    (tails : Projection.checkTail key = true) (appRows : checkApps key = true)
    (store : Store key params pvs heights traces events d)
    (buses : JudgmentRouting.checkInventory key = true)
    (ranks : Ranks.checkProviderInventory key = true)
    (stuckRanks : Normal.checkStuckRanks key = true)
    (concat : Stuck.checkConcat key = true) (spines : Spine.checkInventory key = true)
    (types : Constants.checkDeclarationRanks key = true)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (arrayReader : d.readLevels = Arrays.readLevels traces)
    (declarationReads : Stuck.RankedDeclarations Γ d events limit)
    (universes : Projection.ReadsSlotUniverses d Γ events)
    (rules : Iota.RankedRules Γ d traces events limit)
    (levelInst : Constants.ReadsLInstS d traces events)
    (declarations : Constants.ReadsConstType key params pvs traces events d Γ limit)
    (firing : Iota.ReadsFiring key params pvs traces events d Γ limit)
    {x y k : F} {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} (lt : k.val < limit)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ k.val)
    (stuckEarlier : Normal.StuckBelow (d.reading traces) Γ events k.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x, y, k])
    (selected : route.air = 234) (register : route.register = 579) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  have routing := Routing.of_batch store.batch buses ranks
  have listed := red_route provider selected
  have message := route_message provider
  have live := provider.live
  simp only [redRoutes, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact absurd register (by decide)
  · exact absurd register (by decide)
  · simp only [List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    have spineReads : Spine.ReadsSpine d traces events := Spine.readsSpine store spines
    have concatReads : Stuck.ReadsConcat d traces events := Stuck.readsConcat store concat
    exact iotaEta_row
      (active inventory routing provider rfl
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) live)
      store routing stuckRanks types etaRanks arrayReader spineReads concatReads
      (readsApps store appRows) (Projection.readsPiTail store tails)
      (declarationReads.mono lt.le) (rules.mono lt.le) levelInst
      (declarations.mono lt.le) (firing.mono lt.le)
      (readsEtaMajor store routing spineReads concatReads (declarationReads.mono lt.le)
        universes arrayReader (readsEtaFields store routing etaRanks etaFields)
        (readsEtaData store routing levels reader etaData) etaRanks etaRows)
      earlier stuckEarlier

/-- The three Red providers of AIR 234. -/
theorem red {limit : Nat} (inventory : checkInventory key = true)
    (etaRows : checkEtaMajor key = true) (etaData : checkEtaData key = true)
    (etaFields : checkEtaFields key = true) (etaRanks : checkEtaRanks key = true)
    (tails : Projection.checkTail key = true) (appRows : checkApps key = true)
    (store : Store key params pvs heights traces events d)
    (buses : JudgmentRouting.checkInventory key = true)
    (ranks : Ranks.checkProviderInventory key = true)
    (stuckRanks : Normal.checkStuckRanks key = true)
    (concat : Stuck.checkConcat key = true) (spines : Spine.checkInventory key = true)
    (delta : Delta.checkInventory key = true)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (arrayReader : d.readLevels = Arrays.readLevels traces)
    (declarationReads : Stuck.RankedDeclarations Γ d events limit)
    (universes : Projection.ReadsSlotUniverses d Γ events)
    (rules : Iota.RankedRules Γ d traces events limit)
    (classes : ReadsPrimitive d Γ.1 events)
    (levelInst : Constants.ReadsLInstS d traces events)
    (declarations : Constants.ReadsConstType key params pvs traces events d Γ limit)
    (values : Delta.ReadsConstValue key params pvs traces events d Γ limit)
    (firing : Iota.ReadsFiring key params pvs traces events d Γ limit)
    {x y k : F} {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} (lt : k.val < limit)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ k.val)
    (stuckEarlier : Normal.StuckBelow (d.reading traces) Γ events k.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x, y, k])
    (selected : route.air = 234) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  by_cases register : route.register = 579
  · exact red_iota_eta inventory etaRows etaData etaFields etaRanks tails appRows store buses
      ranks stuckRanks concat spines (Bool.and_eq_true_iff.mp delta).2 levels reader
      arrayReader declarationReads universes rules levelInst declarations firing lt earlier
      stuckEarlier provider selected register
  · exact red_delta_nat inventory store buses ranks stuckRanks delta arrayReader classes
      levelInst declarations values lt earlier stuckEarlier provider selected register

/-- A provider in mode 0 does not serve a strict request. -/
private theorem lazy_mode {mode : Bool} {gate : F} (eq : (0 : F) = if mode then 1 else 0) :
    mode = true → gate = 1 := by
  intro strict
  subst strict
  exact absurd eq (by decide)

/-- The six DefEq providers of AIR 234. -/
theorem defeq {limit : Nat} (inventory : checkInventory key = true)
    (safes : checkNatSafe key = true) (appRows : checkApps key = true)
    (store : Store key params pvs heights traces events d)
    (buses : JudgmentRouting.checkInventory key = true)
    (ranks : Ranks.checkProviderInventory key = true)
    (normalRows : Normal.checkInventory key = true)
    (stuckRanks : Normal.checkStuckRanks key = true)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (arrayReader : d.readLevels = Arrays.readLevels traces)
    (delta : Delta.checkInventory key = true)
    (classes : ReadsPrimitive d Γ.1 events) (natOp : Shape.ReadsNatOp d Γ.1 events)
    (levelInst : Constants.ReadsLInstS d traces events)
    (declarations : Constants.ReadsConstType key params pvs traces events d Γ limit)
    (values : Delta.ReadsConstValue key params pvs traces events d Γ limit)
    {x y k : F} {mode : Bool} {route : Route} {a : Air} {trace : Trace} {pv : Array F}
    {j : Nat} {out : List Event} (lt : k.val < limit)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ k.val)
    (normals : Normal.Below (d.reading traces) Γ events k.val)
    (stuck : Normal.StuckBelow (d.reading traces) Γ events k.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, k])
    (selected : route.air = 234) :
    DefEq Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) mode := by
  have routing := Routing.of_batch store.batch buses ranks
  have valuesAt := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp delta).1).2
  have types := (Bool.and_eq_true_iff.mp delta).2
  have listed := defeq_route provider selected
  have message := route_message provider
  have live := provider.live
  simp only [defeqRoutes, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message <;>
    obtain ⟨rfl, rfl, modeEq, rfl⟩ := message
  · exact redEv_row (active inventory routing provider rfl (.tail _ (.tail _ (.head _))) live)
      store routing levels reader arrayReader classes natOp safes stuckRanks normalRows earlier
      normals stuck (lazy_mode modeEq)
  · exact redEv_row
      (active inventory routing provider rfl (.tail _ (.tail _ (.head _))) live.1)
      store routing levels reader arrayReader classes natOp safes stuckRanks normalRows earlier
      normals stuck (fun _ => live.2)
  · exact appEv_row
      (active inventory routing provider rfl (.tail _ (.tail _ (.tail _ (.head _)))) live)
      store routing arrayReader classes natOp safes stuckRanks normalRows earlier normals stuck
      (lazy_mode modeEq)
  · exact appEv_row
      (active inventory routing provider rfl (.tail _ (.tail _ (.tail _ (.head _)))) live.1)
      store routing arrayReader classes natOp safes stuckRanks normalRows earlier normals stuck
      (fun _ => live.2)
  · exact deltaOpen_row
      (active inventory routing provider rfl
        (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) live)
      store routing types valuesAt arrayReader classes natOp levelInst
      (readsApps store appRows) safes stuckRanks normalRows (declarations.mono lt.le)
      (values.mono lt.le) earlier normals stuck (lazy_mode modeEq)
  · exact deltaOpen_row
      (active inventory routing provider rfl
        (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) live.1)
      store routing types valuesAt arrayReader classes natOp levelInst
      (readsApps store appRows) safes stuckRanks normalRows (declarations.mono lt.le)
      (values.mono lt.le) earlier normals stuck (fun _ => live.2)

end VLean.K.Judgment.Grouped
