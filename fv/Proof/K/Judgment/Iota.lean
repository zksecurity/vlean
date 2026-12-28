import Proof.K.Judgment.Iota.Firing
import Proof.K.Judgment.Iota.K
import Proof.K.Judgment.Iota.NatSafe
import Proof.K.Judgment.Iota.Certificate
import Proof.K.Judgment.Quotient.Apps
import Proof.K.Judgment.Projection.Tail

/-! The Red cases of AIRs 166, 167 and 168 in the simultaneous judgment
induction: `red-iota`, `red-iota-succ` and `red-iota-k`.

Each theorem takes the provider row of a Red request and the induction
hypotheses below its rank, and derives the Core reduction with the
`IotaStep` constructor of its row. Every premise of that constructor is
read from the row: the layouts in `Iota.Layout` are checked against the
exported circuit, and each judgment premise has a checked rank gap below
the row's rank.

Spine, Concat, Apps, PiTail, NatSafe, the positive former and the iota
certificates are read from their own provider rows, and so are the
ParameterPairs and PeelArgs walks of a certificate. `red_of_checks` states
what is left: the fields of `Open`. They are `RankedRules` of `Iota.Ranked`
and `ReadsLInst` of `Iota.Premises`, next to `Stuck.RankedDeclarations`,
`Constants.ReadsLInstS`, `Constants.ReadsConstType` and `Shape.ReadsNatOp`.

The declaration and rule reads are interpreted only below the limit of the
judgments. Each row checks a rank gap from its RecData, CtorData and RecK
requests to its own rank, so the limit can be the rank of the row. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Iota
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store)
local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context}
  {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
  {x y rank : F}

/-- Collect the reads of the iota rows. The Spine, Concat, Apps and
PiTail readers come from their checked provider rows. -/
theorem Reads.of_inventory {limit : Nat} (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (ranks : Constants.checkDeclarationRanks key = true)
    (levelArrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (spines : Spine.checkInventory key = true) (concat : Stuck.checkConcat key = true)
    (apps : Quotient.checkApps key = true) (piTail : Projection.checkTail key = true)
    (decls : Stuck.RankedDeclarations Γ d events limit)
    (linst : Constants.ReadsLInstS d traces events)
    (constType : Constants.ReadsConstType key params pvs traces events d Γ limit)
    (rules : RankedRules Γ d traces events limit) :
    Reads key params pvs heights traces events d Γ limit :=
  ⟨store, routing, ranks, levelArrays, Spine.readsSpine store spines,
    Stuck.readsConcat store concat, Quotient.readsApps store apps, Projection.readsPiTail store piTail, decls, linst,
    constType, rules⟩

private theorem layouts (inventory : checkInventory key = true) :
    ordinary.matches key = true ∧ successor.matches key = true ∧ kRule.matches key = true := by
  simp only [checkInventory, Cols.matches, Bool.and_eq_true] at inventory
  exact ⟨inventory.1.1.1, inventory.1.2.1, inventory.2.1⟩

/-- AIR 166, `red-iota`. -/
theorem red_iota_row (inventory : checkInventory key = true)
    (reads : Reads key params pvs heights traces events d Γ rank.val)
    (firing : ReadsFiring key params pvs traces events d Γ rank.val)
    (natOp : Shape.ReadsNatOp d Γ.1 events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x,y,rank])
    (selected : route.air = 166)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  obtain ⟨h, rfl, rfl, rfl⟩ := Rule.of_provider (l := ordinary) (layouts inventory).1
    reads.routing provider selected (by decide) (by
      intro t listed eq
      have mem : t ∈ routes.filter (fun u => u.air == 166) :=
        List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr eq⟩
      change t ∈ [ordinaryCols.route] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨rfl, rfl⟩)
  exact ordinary_row h reads firing natOp ih

/-- AIR 167, `red-iota-succ`. Its NatSafe premise may come from a Stuck
term, so the row also takes the Stuck hypotheses below its rank. -/
theorem red_iota_succ_row (inventory : checkInventory key = true)
    (reads : Reads key params pvs heights traces events d Γ rank.val)
    (firing : ReadsFiring key params pvs traces events d Γ rank.val)
    (safe : ReadsNatSafe key params pvs traces events d Γ)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x,y,rank])
    (selected : route.air = 167)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val)
    (stuck : Normal.StuckBelow (d.reading traces) Γ events rank.val) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  obtain ⟨h, rfl, rfl, rfl⟩ := Rule.of_provider (l := successor) (layouts inventory).2.1
    reads.routing provider selected (by decide) (by
      intro t listed eq
      have mem : t ∈ routes.filter (fun u => u.air == 167) :=
        List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr eq⟩
      change t ∈ [succCols.route] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨rfl, rfl⟩)
  exact successor_row h reads firing safe ih stuck

/-- AIR 168, `red-iota-k`. -/
theorem red_iota_k_row (inventory : checkInventory key = true)
    (reads : Reads key params pvs heights traces events d Γ rank.val)
    (level : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x,y,rank])
    (selected : route.air = 168)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  obtain ⟨h, rfl, rfl, rfl⟩ := Rule.of_provider (l := kRule) (layouts inventory).2.2
    reads.routing provider selected (by decide) (by
      intro t listed eq
      have mem : t ∈ routes.filter (fun u => u.air == 168) :=
        List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr eq⟩
      change t ∈ [kCols.route] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨rfl, rfl⟩)
  exact k_row h reads level reader ih

/-- The three rows in the shape of the Red arm of `Judgment.Remaining`:
the hypotheses below the request's rank and its provider row. -/
theorem red_rows (inventory : checkInventory key = true)
    (reads : Reads key params pvs heights traces events d Γ rank.val)
    (firing : ReadsFiring key params pvs traces events d Γ rank.val)
    (natOp : Shape.ReadsNatOp d Γ.1 events)
    (safe : ReadsNatSafe key params pvs traces events d Γ)
    (level : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val)
    (stuck : Normal.StuckBelow (d.reading traces) Γ events rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x,y,rank])
    (selected : route.air ∈ [166, 167, 168]) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at selected
  rcases selected with plain | succ | kLike
  · exact red_iota_row inventory reads firing natOp provider plain ih
  · exact red_iota_succ_row inventory reads firing safe provider succ ih stuck
  · exact red_iota_k_row inventory reads level reader provider kLike ih

/-- The static checks of the three rows and of the providers they read. -/
structure Checks (key : OracleCircuit) : Prop where
  rows : checkInventory key = true
  ranks : Constants.checkDeclarationRanks key = true
  spines : Spine.checkInventory key = true
  concat : Stuck.checkConcat key = true
  apps : Quotient.checkApps key = true
  piTail : Projection.checkTail key = true
  natSafe : checkNatSafe key = true
  stuckRanks : Normal.checkStuckRanks key = true
  formers : checkFormer key = true
  certificates : checkCertificate key = true
  pairs : checkPairs key = true
  peel : checkPeel key = true
  equal : Arrays.Equality.checkInventory key = true
  levels : Levels.checkAir key = true
  predicates : Levels.Predicates.checkInventory key = true

def checks (key : OracleCircuit) : Bool :=
  checkInventory key && Constants.checkDeclarationRanks key && Spine.checkInventory key &&
  Stuck.checkConcat key && Quotient.checkApps key && Projection.checkTail key && checkNatSafe key &&
  Normal.checkStuckRanks key && checkFormer key && checkCertificate key && checkPairs key &&
  checkPeel key && Arrays.Equality.checkInventory key && Levels.checkAir key &&
  Levels.Predicates.checkInventory key

/-- The unit reads that are still premises of the three rows. The reads of
declarations and rules hold below `limit`, like the declared types. -/
structure Open (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context) (limit : Nat) : Prop where
  decls : Stuck.RankedDeclarations Γ d events limit
  linst : Constants.ReadsLInstS d traces events
  linstPlain : ReadsLInst d traces events
  constType : Constants.ReadsConstType key params pvs traces events d Γ limit
  natOp : Shape.ReadsNatOp d Γ.1 events
  rules : RankedRules Γ d traces events limit

/-- Premises at a limit serve the rows at every smaller rank. -/
theorem Open.mono {m n : Nat} (h : Open key params pvs traces events d Γ n) (le : m ≤ n) :
    Open key params pvs traces events d Γ m :=
  { h with
    decls := h.decls.mono le
    constType := Constants.ReadsConstType.mono h.constType le
    rules := h.rules.mono le }

/-- The Red arm for AIRs 166, 167 and 168 from the static checks, the
evaluated batch and the reads that are still premises. The batch supplies
the readers of its level arrays, of instantiation and of level
normalization. -/
theorem red_of_checks (checks : Checks key)
    (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (levelArrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (reader : d.readLevel = Levels.read traces)
    (inst : Application.ReadsInst d traces events)
    (norms : Equality.LevelNorms (d.reading traces) events)
    (premises : Open key params pvs traces events d Γ rank.val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val)
    (stuck : Normal.StuckBelow (d.reading traces) Γ events rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x,y,rank])
    (selected : route.air ∈ [166, 167, 168]) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  have reads : Reads key params pvs heights traces events d Γ rank.val :=
    .of_inventory store routing checks.ranks levelArrays checks.spines checks.concat checks.apps
      checks.piTail premises.decls premises.linst premises.constType premises.rules
  have certified : ReadsCertificate key params pvs traces events d Γ rank.val :=
    readsCertificate store checks.ranks levelArrays reads.spines reads.concat premises.linstPlain
      premises.constType (readsPeelArgs store routing inst checks.peel)
      (readsParameterPairs store routing checks.pairs) checks.equal norms checks.certificates
  exact red_rows checks.rows reads
    (readsFiring store checks.ranks premises.constType reads.piTail checks.levels
      checks.predicates reader checks.formers checks.certificates certified)
    premises.natOp (readsNatSafe store routing checks.natSafe checks.stuckRanks) checks.levels
    reader ih stuck provider selected

end VLean.K.Judgment.Iota
