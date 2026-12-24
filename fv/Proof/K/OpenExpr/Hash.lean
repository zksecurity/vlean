import Proof.K.OpenExpr.Routing
import Proof.K.Judgment.Setup
import Proof.K.ExportCore

/-! The OpenExprHash compression chains. The first compression either
uses a setup header or absorbs a header with a row-local scalar. -/

set_option autoImplicit false
namespace VLean.K.OpenExpr
open Swirl J0 ExportCore
open private root_digest from Proof.K.ExportCore.SetupReplay

abbrev SeedIndex := Fin 5

def seedSlot (seed : SeedIndex) : Nat := 16 * (5 + seed.val)
def seedTag (seed : SeedIndex) : F := ofNat (18 + seed.val)
def Seeds (params : Array F) (log : Log) : Prop :=
  ∀ seed : SeedIndex, Judgment.Seed params log (seedSlot seed) (header (seedTag seed))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem seed_layout (seed : SeedIndex) :
    SetupData.literals.size = 459 ∧ SetupData.literals[0]? = some EndToEnd.zero ∧
    SetupData.literals[6 + seed.val]? = some #v[seedTag seed,0,0,0,0,0,0,0] ∧
    SetupData.steps[5 + seed.val]? = some (0, 6 + seed.val) ∧
    SetupData.roots[5 + seed.val]? = some (464 + seed.val) := by
  fin_cases seed <;> refine ⟨rfl, rfl, rfl, ?_, rfl⟩ <;>
    rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten] <;> rfl

attribute [local irreducible] SetupData.steps SetupData.roots SetupData.literals

theorem seeds_of_replay {arena : Nat → Vector F 8} {params : Array F} {log : Log}
    (replay : SetupReplay arena params log) : Seeds params log := by
  intro seed
  obtain ⟨sz, zeroAt, literalAt, stepAt, rootAt⟩ := seed_layout seed
  constructor
  · have call := replay.step _ _ _ stepAt
    rw [replay.literal _ _ zeroAt, replay.literal _ _ literalAt, sz,
      show 459 + (5 + seed.val) = 464 + seed.val by omega] at call
    rw [seedSlot, root_digest replay rootAt]
    exact call
  · intro j hj
    obtain ⟨pos, neg⟩ := replay.root _ _ rootAt ⟨j, hj⟩
    change params[seedSlot seed + 2 * j]? = _ at pos
    change params[seedSlot seed + (2 * j + 1)]? = _ at neg
    rw [show seedSlot seed + 1 + 2 * j = seedSlot seed + (2 * j + 1) by omega]
    simp only [cell, pos, neg, Option.getD_some]

inductive HashPlan where
  | seeded (seed : SeedIndex) (firstBlock firstState : Nat) (rest : List Nat)
  | scalar (tag : F) (scalarCol firstState : Nat) (blocks : List Nat)

def Kind.hashPlan (k : Kind) : Option HashPlan :=
  match k.val with
  | 1 => some (.scalar 27 3 24 [14])
  | 3 => some (.seeded 0 38 54 [46])
  | 4 => some (.seeded 1 14 35 [25])
  | 5 => some (.seeded 2 14 35 [25])
  | 6 => some (.seeded 3 14 35 [25])
  | 7 => some (.seeded 4 14 46 [25, 36])
  | 8 => some (.scalar 23 4 57 [38, 47])
  | _ => none

def HashPlan.header (p : HashPlan) (r : Frame) : Digest :=
  match p with
  | .seeded seed .. => J0.header (seedTag seed)
  | .scalar tag col .. => tag :: cell r.cur col :: List.replicate 6 0

def HashPlan.payload (p : HashPlan) (r : Frame) : List Digest :=
  (match p with
    | .seeded _ first _ rest => first :: rest
    | .scalar _ _ _ blocks => blocks).map (rowDigest r)

def HashPlan.result (p : HashPlan) : Nat :=
  match p with
  | .seeded _ _ state rest | .scalar _ _ state rest => state + 8 * rest.length

private def route : ExportCore.Route := ⟨25, 0, 118, 1, 0, 0, .chain 0 (.row 0) (.row 0) (.row 0) 0⟩

private def scalarStep (tag : F) (col out : Nat) : Interaction :=
  ⟨2, List.replicate 8 (.lit 0) ++ [.lit tag, .cur col] ++ List.replicate 6 (.lit 0) ++
    (Limbs.row out).exprs, .cur 0, 1⟩

private def steps (state : Nat) : List Nat → List Interaction
  | [] => []
  | block :: rest => route.rowStep state (.row block) :: steps (state + 8) rest

def HashPlan.interactions : HashPlan → List Interaction
  | .seeded seed first state rest => route.seedStep (seedSlot seed) (.row first) state :: steps state rest
  | .scalar tag col state blocks => scalarStep tag col state :: steps state blocks

def checkHashInventory (key : OracleCircuit) : Bool :=
  kinds.all fun k => match k.hashPlan with
    | none => true
    | some p => (key.circuit.airs[k.air]?).any fun a => p.interactions.all a.interactions.contains

private theorem scalar_logged {params : Array F} {r : Frame} {events : List Event} {log : Log}
    (tag : F) (col out : Nat) (live : cell r.cur 0 = 1)
    (compress : UnitCompressLogged log events)
    (sent : emit params r (scalarStep tag col out) ∈ events) :
    (⟨zero, tag :: cell r.cur col :: List.replicate 6 0, rowDigest r out⟩ : Call) ∈ log := by
  let head : Digest := tag :: cell r.cur col :: List.replicate 6 0
  have event : ((2, zero ++ head ++ rowDigest r out), (1 : F)) ∈ events := by
    simpa [scalarStep, emit, zero, head, Limbs.exprs, rowDigest, total, live, List.append_assoc, Function.comp_def]
      using sent
  have feed : List.zipWith (· + ·) (rowDigest r out) zero = rowDigest r out := by
    apply List.ext_getElem (by simp [rowDigest, zero])
    intro i _ _
    simp only [zero, List.getElem_zipWith, List.getElem_replicate, Fin.add_zero]
  have call := compress zero head (rowDigest r out) (by simp [zero]) (by simp [head])
    (by simp [rowDigest]) event
  simpa only [feed] using call

private theorem steps_logged {params : Array F} {r : Frame} {events : List Event} {log : Log}
    (blocks : List Nat) (state : Nat) (live : cell r.cur 0 = 1)
    (compress : UnitCompressLogged log events)
    (sent : ∀ i ∈ steps state blocks, emit params r i ∈ events) :
    Absorb log (rowDigest r state) (blocks.map (rowDigest r))
      (rowDigest r (state + 8 * blocks.length)) := by
  induction blocks generalizing state with
  | nil => exact .done
  | cons block rest ih =>
    rw [List.length_cons, show state + 8 * (rest.length + 1) = state + 8 + 8 * rest.length by omega]
    exact .step (by simpa only [read_row] using
      logged_rowStep (route := route) state (.row block) compress live (sent _ (by simp [steps])))
      (ih (state + 8) (fun i hi => sent i (List.mem_cons_of_mem _ hi)))

private theorem plan_logged {params : Array F} {r : Frame} {events : List Event} {log : Log}
    (p : HashPlan) (live : cell r.cur 0 = 1) (seeds : Seeds params log)
    (compress : UnitCompressLogged log events)
    (sent : ∀ i ∈ p.interactions, emit params r i ∈ events) :
    Absorb log zero (p.header r :: p.payload r) (rowDigest r p.result) := by
  cases p with
  | seeded seed first state rest =>
    have setup := seeds seed
    have firstCall := logged_seedStep (route := route) (seedSlot seed) (.row first) state
      setup.negative compress live (sent _ (by simp [HashPlan.interactions]))
    exact .step setup.start (.step (by simpa only [read_row] using firstCall)
      (steps_logged rest state live compress (fun i hi => sent i (List.mem_cons_of_mem _ hi))))
  | scalar tag col state blocks =>
    exact .step (scalar_logged tag col state live compress (sent _ (by simp [HashPlan.interactions])))
      (steps_logged blocks state live compress (fun i hi => sent i (List.mem_cons_of_mem _ hi)))

theorem ProviderRow.hash {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {traces : List (Option Trace)} {events : List Event}
    {k : Kind} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
    {id bound : F} {digest : Digest} {p : HashPlan} {log : Log}
    (provider : ProviderRow key params pvs traces events k a trace pv j out id bound digest)
    (checked : checkHashInventory key = true) (plan : k.hashPlan = some p)
    (seeds : Seeds params log) (compress : UnitCompressLogged log events) :
    let r := frameAt trace pv j
    Absorb log zero (p.header r :: p.payload r) digest := by
  have shape := List.all_eq_true.mp checked k (List.mem_finRange k)
  simp only [plan, provider.airAt, Option.any_some] at shape
  have logged := plan_logged p provider.live seeds compress (fun i hi =>
    provider.included _ (L.row_emit provider.accepted (List.contains_iff_mem.mp
      (List.all_eq_true.mp shape i hi))))
  have result : p.result = k.output := by
    fin_cases k <;> simp [Kind.hashPlan] at plan
    all_goals subst p; rfl
  rw [result] at logged
  rw [provider.digestEq]
  exact logged

end VLean.K.OpenExpr
