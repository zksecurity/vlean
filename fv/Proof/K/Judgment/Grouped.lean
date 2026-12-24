import Proof.K.Judgment.Grouped.DeltaNat
import Proof.K.Judgment.Grouped.AppEv
import Proof.K.Judgment.Grouped.RedEv
import Proof.K.Judgment.Grouped.DeltaOpen
import Proof.K.Judgment.Grouped.IotaEta
import Proof.K.Judgment.Grouped.EtaFields
import Proof.K.Judgment.Stuck
import Proof.K.Judgment.Normal

/-! The Red and DefEq providers of AIR 234, `group-evaluation-guards`, in
the shapes of `Remaining.red` and `Remaining.defeq` of
`Proof.K.Judgment.Induction` at `route.air = 234`.

`defeq` covers the six DefEq registers: `defeq-red-ev`, `defeq-app-ev` and
`defeq-delta-nat`, each in both modes. `red` covers the three Red
registers: `red_delta_nat` the delta-nat registers 36 and 82, and
`red_iota_eta` register 579 of `red-iota-eta`.

Every recursive premise is a unit request of the provider row at a
strictly smaller rank. The Normal and Stuck requests below the rank of a
DefEq row are interpreted by `guards_below` from the judgments below that
rank with `Normal.step` and `Stuck.step`.

`red_iota_eta` interprets the EtaFields, EtaMajor and EtaData providers of
AIRs 195, 196, 198 and 199, the PiTail providers of AIR 218 and the Apps,
Spine and Concat providers from their layout guards. It takes as premises
the unit reads that have no interpreted provider on this base: the
declaration tables of `ReadsRules` and the firing premises of
`ReadsFiring`. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context}

theorem below_of_le {reading : Point.Reading} {large small : Nat}
    (h : Point.Below key params pvs traces events reading Γ large) (le : small ≤ large) :
    Point.Below key params pvs traces events reading Γ small :=
  ⟨fun s => h.check (s.trans_le le), fun s => h.infer (s.trans_le le),
    fun s => h.red (s.trans_le le), fun s => h.defeq (s.trans_le le)⟩

/-- The Normal and Stuck requests below a rank are interpreted from the
Check, Infer, Red and DefEq judgments below that rank. -/
theorem guards_below (store : Store key params pvs heights traces events d)
    (normalRows : Normal.checkInventory key = true)
    (stuckRanks : Normal.checkStuckRanks key = true)
    (stuckRows : Stuck.checkInventory key = true) (concat : Stuck.checkConcat key = true)
    (spines : Spine.checkInventory key = true)
    (buses : JudgmentRouting.checkInventory key = true)
    (ranks : Ranks.checkProviderInventory key = true)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (arrayReader : d.readLevels = Arrays.readLevels traces)
    (declarationReads : Stuck.ReadsDeclarations Γ d events)
    (guards : Equality.ShapeGuards (d.reading traces) Γ events)
    (slots : Normal.ReadsSlots Γ.1 d events) (n : Nat)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ n) :
    Normal.Below (d.reading traces) Γ events n ∧
      Normal.StuckBelow (d.reading traces) Γ events n := by
  induction n with
  | zero =>
    exact ⟨fun lt _ => (Nat.not_lt_zero _ lt).elim, fun lt _ => (Nat.not_lt_zero _ lt).elim⟩
  | succ n ih =>
    obtain ⟨normals, stuck⟩ := ih (below_of_le earlier (Nat.le_succ n))
    have stuckAt {k : F} (lt : k.val < n.succ) :
        Normal.StuckBelow (d.reading traces) Γ events k.val :=
      fun less req => stuck (less.trans_le (Nat.le_of_lt_succ lt)) req
    refine ⟨?_, ?_⟩
    · intro i stage k lt sent
      exact Normal.step store normalRows stuckRanks (Spine.readsSpine store spines) guards slots
        declarationReads.publicSlot declarationReads.recData sent
        (normals.mono (Nat.le_of_lt_succ lt)) (stuckAt lt)
    · intro i k neutral lt sent
      exact Stuck.step store stuckRows stuckRanks spines concat buses ranks levels reader
        arrayReader declarationReads sent (below_of_le earlier lt.le) (stuckAt lt)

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
    (declarationReads : Stuck.ReadsDeclarations Γ d events)
    (universes : Projection.ReadsSlotUniverses d Γ events)
    (rules : ReadsRules Γ d traces events)
    (levelInst : Constants.ReadsLInstS d traces events)
    (declarations : Constants.ReadsConstType key params pvs traces events d Γ limit)
    (firing : ReadsFiring key params pvs traces events d Γ limit)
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
      (readsApps store appRows) (Projection.readsPiTail store tails) declarationReads rules
      levelInst (declarations.mono lt.le) (firing.mono lt.le)
      (readsEtaMajor store routing spineReads concatReads declarationReads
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
    (declarationReads : Stuck.ReadsDeclarations Γ d events)
    (universes : Projection.ReadsSlotUniverses d Γ events)
    (rules : ReadsRules Γ d traces events)
    (classes : ReadsPrimitive d Γ.1 events)
    (levelInst : Constants.ReadsLInstS d traces events)
    (declarations : Constants.ReadsConstType key params pvs traces events d Γ limit)
    (values : Delta.ReadsConstValue key params pvs traces events d Γ limit)
    (firing : ReadsFiring key params pvs traces events d Γ limit)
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
    (stuckRows : Stuck.checkInventory key = true) (concat : Stuck.checkConcat key = true)
    (spines : Spine.checkInventory key = true)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (arrayReader : d.readLevels = Arrays.readLevels traces)
    (declarationReads : Stuck.ReadsDeclarations Γ d events)
    (guards : Equality.ShapeGuards (d.reading traces) Γ events)
    (ctor : ∀ {i kind tail}, ((7, i :: kind :: tail), (1 : F)) ∈ events →
      Γ.1.kind (d.slot i) = .ctorSlot → kind = 5)
    (delta : Delta.checkInventory key = true)
    (classes : ReadsPrimitive d Γ.1 events) (natOp : Shape.ReadsNatOp d Γ.1 events)
    (levelInst : Constants.ReadsLInstS d traces events)
    (declarations : Constants.ReadsConstType key params pvs traces events d Γ limit)
    (values : Delta.ReadsConstValue key params pvs traces events d Γ limit)
    {x y k : F} {mode : Bool} {route : Route} {a : Air} {trace : Trace} {pv : Array F}
    {j : Nat} {out : List Event} (lt : k.val < limit)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ k.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, k])
    (selected : route.air = 234) :
    DefEq Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) mode := by
  have routing := Routing.of_batch store.batch buses ranks
  have valuesAt := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp delta).1).2
  have types := (Bool.and_eq_true_iff.mp delta).2
  have slots : Normal.ReadsSlots Γ.1 d events :=
    ⟨fun req eq => declarationReads.kind req (by rw [eq]; rfl),
      fun req eq => declarationReads.kind req (by rw [eq]; rfl),
      fun req eq => declarationReads.kind req (by rw [eq]; rfl), ctor⟩
  obtain ⟨normals, stuck⟩ := guards_below store normalRows stuckRanks stuckRows concat spines
    buses ranks levels reader arrayReader declarationReads guards slots k.val earlier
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
