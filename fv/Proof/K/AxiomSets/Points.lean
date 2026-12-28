import Proof.K.AxiomSets
import Proof.K.AxiomSets.Union
import Proof.K.Point.Active

/-! Follow a point's actual AXSET union into its type and its body.
The latter is crucial for theorems since the address omits the proof.
Axioms add a singleton instead. No store flag is assumed for the output. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets
open Swirl Expressions ExportCore
open VLean.K.AxiomSets.Union (AxiomUnion OpensBelow)
open private point_routes from Proof.K.Point.Opening

local notation "c" => Swirl.Expr.cur

private def expression (id start : Nat) : Interaction :=
  ⟨3, c id :: (List.range' start 8).map c, c 0, 1⟩

private def combine (id first second : Nat) : Interaction :=
  ⟨38, [c id, c first, c second, .lit 0], c 0, 1⟩

private def readsFor : Nat → List Interaction
  | 201 => [expression 24 87, combine 27 94 143]
  | 203 => [expression 33 105, expression 34 170, combine 36 112 177]
  | 202 | 204 => [expression 33 105, expression 34 194, combine 36 112 201]
  | _ => []

def checkPointUnions (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => (readsFor a.id).all a.interactions.contains

def ExprSet (events : List Event) (id set : F) : Prop :=
  ∃ k x y z lbr fvb lpb, ((3, [id,k,x,y,z,lbr,fvb,lpb,set]), (1 : F)) ∈ events

def ExprBelow (events : List Event) (log : J0.Log) (id : F) (bound : List J0.Digest) : Prop :=
  ∃ set, ExprSet events id set ∧ OpensBelow events log set bound

variable {key : OracleCircuit} {a : Air} {params : Array F} {r : Frame}
  {out events : List Event} {route : Route}
  {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
  {log : J0.Log} {bound : List J0.Digest}

private theorem expr_set {id start : Nat} (live : cell r.cur 0 = 1)
    (sent : emit params r (expression id start) ∈ events) :
    ExprSet events (cell r.cur id) (cell r.cur (start+7)) :=
  ⟨cell r.cur start, cell r.cur (start+1), cell r.cur (start+2), cell r.cur (start+3),
    cell r.cur (start+4), cell r.cur (start+5), cell r.cur (start+6), by
      change ((3, _), cell r.cur 0) ∈ events at sent
      rw [live] at sent
      exact sent⟩

private theorem combine_sent {id first second : Nat} (live : cell r.cur 0 = 1)
    (sent : emit params r (combine id first second) ∈ events) :
    AxiomUnion events (cell r.cur id) (cell r.cur first) (cell r.cur second) 0 := by
  simpa only [AxiomUnion, emit, combine, total, List.map_cons, List.map_nil, live] using sent

set_option maxRecDepth 4096 in
theorem point_requests (checked : checkPointUnions key = true)
    (member : a ∈ key.circuit.airs) (h : ActiveRow route a params r out events)
    (point : route.air ∈ [201,202,203,204]) :
    ∃ ty extra, ExprSet events (cell r.cur (Point.typeCol route.air)) ty ∧
      AxiomUnion events (pointSetId route.air r) ty extra 0 ∧
      ((route.air = 201 ∧ extra = cell r.cur 143) ∨
       (route.air ≠ 201 ∧ ExprSet events (cell r.cur 34) extra)) := by
  have inv := List.all_eq_true.mp checked a member
  rw [h.airId] at inv
  have sent (it : Interaction) (mem : it ∈ readsFor route.air) : emit params r it ∈ events :=
    h.included _ (L.row_emit h.accepted (List.contains_iff_mem.mp (List.all_eq_true.mp inv it mem)))
  rcases point_routes h.listed point with rfl | rfl | rfl | rfl
  · exact ⟨_, _, expr_set h.live (sent (expression 24 87) (by decide)),
      combine_sent h.live (sent (combine 27 94 143) (by decide)), .inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, _, expr_set h.live (sent (expression 33 105) (by decide)),
      combine_sent h.live (sent (combine 36 112 201) (by decide)),
      .inr ⟨by decide, expr_set h.live (sent (expression 34 194) (by decide))⟩⟩
  · exact ⟨_, _, expr_set h.live (sent (expression 33 105) (by decide)),
      combine_sent h.live (sent (combine 36 112 177) (by decide)),
      .inr ⟨by decide, expr_set h.live (sent (expression 34 170) (by decide))⟩⟩
  · exact ⟨_, _, expr_set h.live (sent (expression 33 105) (by decide)),
      combine_sent h.live (sent (combine 36 112 201) (by decide)),
      .inr ⟨by decide, expr_set h.live (sent (expression 34 194) (by decide))⟩⟩

structure Checks (key : OracleCircuit) : Prop where
  inventory : checkInventory key = true
  order : checkStoreOrder key = true
  prefixes : Union.checkPrefixOrder key = true
  unions : Union.checkRequests key = true
  reads : checkPointReads key = true
  operands : checkPointUnions key = true

theorem point_dependencies (batch : Batch key params pvs heights traces events)
    (checks : Checks key) (setup : SetupLogged params log) (signed : Union.EmptySigned params)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    (member : a ∈ key.circuit.airs) (h : ActiveRow route a params r out events)
    (point : route.air ∈ [201,202,203,204])
    (opening : Opens log bound (route.entry params r).axiomSet) (sorted : bound.Pairwise (· < ·)) :
    ExprBelow events log (cell r.cur (Point.typeCol route.air)) bound ∧
      ((route.air = 201 ∧ OpensBelow events log (cell r.cur 143) bound) ∨
       (route.air ≠ 201 ∧ ExprBelow events log (cell r.cur 34) bound)) := by
  obtain ⟨ty, extra, typeRead, sent, choice⟩ := point_requests checks.operands member h point
  obtain ⟨_, _, dest⟩ := point_read checks.reads member h point
  obtain ⟨typeSet, added, _⟩ := Union.union_of_request batch checks.inventory checks.order
    checks.prefixes checks.unions setup signed compress good sent dest opening sorted
  refine ⟨⟨ty, typeRead, typeSet⟩, ?_⟩
  rcases choice with ⟨ax, rfl⟩ | ⟨other, body⟩
  · exact .inl ⟨ax, added⟩
  · exact .inr ⟨other, _, body, added⟩

/-- For an axiom the extra input is a singleton. Its store record
may be opaque, but the singleton lookup still fixes its opening. -/
theorem axiom_mem (batch : Batch key params pvs heights traces events)
    (checks : Checks key) (setup : SetupLogged params log) (signed : Union.EmptySigned params)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    (inventory : Point.Axiom.checkInventory key = true)
    (judgments : JudgmentRouting.checkInventory key = true)
    (ranks : Ranks.checkProviderInventory key = true)
    (member : a ∈ key.circuit.airs) (h : ActiveRow route a params r out events)
    (ax : route.air = 201)
    (opening : Opens log bound (route.entry params r).axiomSet) (sorted : bound.Pairwise (· < ·)) :
    (route.entry params r).address ∈ bound := by
  have operands := point_dependencies batch checks setup signed compress good member h
    (by simp [ax]) opening sorted
  obtain ⟨_, _, digest, addresses, read, opened, _, subset⟩ :=
    (operands.2.resolve_right fun other => other.1 ax).2
  have premises := Point.Axiom.premises_of_provider inventory
    (Judgment.Routing.of_batch batch judgments ranks) member h ax
  obtain ⟨_, _, _, single, committed⟩ :=
    singleton_of_request batch checks.inventory setup compress premises.axiomSingleton
  have same := (reads_agree batch checks.inventory checks.order single read).2.2
  have one := opened.unique good (same ▸ committed)
  apply subset
  rw [Point.Axiom.provider_address h ax, one]
  exact List.mem_singleton_self _

open EndToEnd
open J0.Encoding (logOf unpack)
attribute [local irreducible] VLean.K.setupParams

/-- An allowed address comes from an actual execution of the corresponding
canonical permission program in the shared log. -/
def Permitted (log : J0.Log) (claim : Claim) (addr : J0.Digest) : Prop :=
  ∃ permission ∈ claim.allowed, ∃ d, Encoder.PermissionOpening log permission d ∧ unpack d = addr

private theorem permission_at {allowed : List Permission} {addresses : List EndToEnd.Digest}
    (pairs : List.Forall₂ (Encoder.PermissionOpening log) allowed addresses)
    {d : EndToEnd.Digest} (mem : d ∈ addresses) :
    ∃ p ∈ allowed, Encoder.PermissionOpening log p d := by
  induction pairs with
  | nil => simp at mem
  | cons head _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, List.mem_cons_self, head⟩
    obtain ⟨p, member, opening⟩ := ih later
    exact ⟨p, List.mem_cons_of_mem _ member, opening⟩

/-- The permission bound belongs to this provider's CORE. The address of
a theorem by itself omits its proof, and cannot determine this bound. -/
theorem statement_dependencies {claim : Claim} {pub : Public} {p : Equiv.Perm Block}
    {seen : Finset Block} (prepared : Prepared K.setupParams pub p seen)
    (batch : Batch key (pub.setup.params .K) pvs heights traces events)
    (checks : Checks key) (compress : UnitCompressLogged (logOf p seen) events)
    (good : ¬J0.Bad (logOf p seen)) (member : a ∈ key.circuit.airs)
    (h : ActiveRow route a (pub.setup.params .K) r out events) (selected : route.air = 203)
    (statement : StatementOpening p seen claim (route.entry (pub.setup.params .K) r)) :
    ∃ bound : List J0.Digest, bound.length ≤ 3 ∧
      (∀ addr ∈ bound, Permitted (logOf p seen) claim addr) ∧
      ExprBelow events (logOf p seen) (cell r.cur 33) bound ∧
      ExprBelow events (logOf p seen) (cell r.cur 34) bound := by
  obtain ⟨_, _, run, le⟩ := prepared.kernelRun
  obtain ⟨_, _, _, _, _, _, allowed, bound, _, _, _, len, mem, sorted, hash, perms⟩ := statement
  have opening : Opens (logOf p seen) (bound.map unpack)
      (route.entry (pub.setup.params .K) r).axiomSet := by
    simpa only [Opens, List.length_map] using hash
  have deps := point_dependencies batch checks (setup_of_prepared prepared)
    (Union.empty_signed_of_run run le) compress good member h (by simp [selected])
    opening (List.pairwise_map.mpr sorted)
  refine ⟨bound.map unpack, by simpa using len, ?_, ?_,
    (deps.2.resolve_left fun hx => by omega).2⟩
  · intro addr ha
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    obtain ⟨perm, hp, opened⟩ := permission_at perms (mem _ hd)
    exact ⟨perm, hp, d, opened, rfl⟩
  · rw [selected] at deps
    exact deps.1

end VLean.K.AxiomSets
