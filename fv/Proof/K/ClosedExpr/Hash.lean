import Proof.K.ClosedExpr.Routing

/-! Scalar headers start with a bus 2 compression. The other headers
come from replayed setup, with EXPR_SORT in the slot before EXPR_CONST. -/

set_option autoImplicit false
namespace VLean.K.ClosedExpr
open Swirl J0 ExportCore
open private route steps scalarStep steps_logged scalar_logged from Proof.K.OpenExpr.Hash
open private root_digest from Proof.K.ExportCore.SetupReplay

abbrev SeedIndex := Fin 6

def seedSlot (seed : SeedIndex) : Nat := 16 * (4 + seed.val)
def seedTag (seed : SeedIndex) : F := ofNat (17 + seed.val)
def Seeds (params : Array F) (log : Log) : Prop :=
  ∀ seed : SeedIndex, Judgment.Seed params log (seedSlot seed) (header (seedTag seed))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem sort_layout :
    SetupData.literals.size = 459 ∧ SetupData.literals[0]? = some EndToEnd.zero ∧
    SetupData.literals[5]? = some #v[17,0,0,0,0,0,0,0] ∧
    SetupData.steps[4]? = some (0, 5) ∧ SetupData.roots[4]? = some 463 := by
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]
  rfl

attribute [local irreducible] SetupData.steps SetupData.roots SetupData.literals

theorem seeds_of_replay {arena : Nat → Vector F 8} {params : Array F} {log : Log}
    (replay : SetupReplay arena params log) : Seeds params log := by
  intro seed
  obtain ⟨index, lt⟩ := seed
  cases index with
  | zero =>
    obtain ⟨sz, zeroAt, literalAt, stepAt, rootAt⟩ := sort_layout
    constructor
    · have call := replay.step _ _ _ stepAt
      rw [replay.literal _ _ zeroAt, replay.literal _ _ literalAt, sz] at call
      change (⟨zero, header 17, paramDigest params (16 * 4)⟩ : Call) ∈ log
      rw [root_digest replay rootAt]
      exact call
    · intro j hj
      obtain ⟨pos, neg⟩ := replay.root _ _ rootAt ⟨j, hj⟩
      change params[64 + 2 * j]? = _ at pos
      change params[64 + (2 * j + 1)]? = _ at neg
      change cell params (64 + 1 + 2 * j) = -cell params (64 + 2 * j)
      rw [show 64 + 1 + 2 * j = 64 + (2 * j + 1) by omega]
      simp only [cell, pos, neg, Option.getD_some]
  | succ index =>
    let seed : OpenExpr.SeedIndex := ⟨index, by omega⟩
    have slot : seedSlot ⟨index + 1, lt⟩ = OpenExpr.seedSlot seed := by
      simp only [seedSlot, OpenExpr.seedSlot, seed]
      omega
    have tag : seedTag ⟨index + 1, lt⟩ = OpenExpr.seedTag seed := by
      simp only [seedTag, OpenExpr.seedTag, seed]
      congr 1
      omega
    rw [slot, tag]
    exact OpenExpr.seeds_of_replay replay seed

inductive HashPlan where
  | seeded (seed : SeedIndex) (block state : Nat) (rest : List Nat)
  | scalar (tag : F) (col state : Nat) (blocks : List Nat)

def Kind.hashPlan : Kind → Option HashPlan
  | .bvar => some (.scalar 16 3 10 [])
  | .sort => some (.seeded 0 10 18 [])
  | .const => some (.seeded 1 10 26 [18])
  | .app => some (.seeded 2 10 26 [18])
  | .lam => some (.seeded 3 10 26 [18])
  | .pi => some (.seeded 4 10 26 [18])
  | .letE => some (.seeded 5 10 34 [18, 26])
  | .proj => some (.scalar 23 4 26 [10, 18])
  | .literal => none

def HashPlan.blocks (p : HashPlan) (r : Frame) : List Digest :=
  match p with
  | .seeded seed block _ rest => header (seedTag seed) :: (block :: rest).map (rowDigest r)
  | .scalar tag col _ bs => (tag :: cell r.cur col :: List.replicate 6 0) :: bs.map (rowDigest r)

def HashPlan.result : HashPlan → Nat
  | .seeded _ _ state rest | .scalar _ _ state rest => state + 8 * rest.length

def HashPlan.interactions : HashPlan → List Interaction
  | .seeded seed block state rest => route.seedStep (seedSlot seed) (.row block) state :: steps state rest
  | .scalar tag col state blocks => scalarStep tag col state :: steps state blocks

def checkHashInventory (key : OracleCircuit) : Bool :=
  kinds.all fun k => match k.hashPlan with
    | none => true
    | some p => (key.circuit.airs[k.air]?).any fun a => p.interactions.all a.interactions.contains

private theorem plan_logged {params : Array F} {r : Frame} {events : List Event} {log : Log}
    (p : HashPlan) (live : cell r.cur 0 = 1) (seeds : Seeds params log)
    (compress : UnitCompressLogged log events)
    (sent : ∀ i ∈ p.interactions, emit params r i ∈ events) :
    Absorb log zero (p.blocks r) (rowDigest r p.result) := by
  cases p with
  | seeded seed block state rest =>
    have setup := seeds seed
    have firstCall := logged_seedStep (route := route) (seedSlot seed) (.row block) state
      setup.negative compress live (sent _ (by simp [HashPlan.interactions]))
    exact .step setup.start (.step (by simpa only [read_row] using firstCall)
      (steps_logged rest state live compress (fun i hi => sent i (List.mem_cons_of_mem _ hi))))
  | scalar tag col state blocks =>
    exact .step (scalar_logged tag col state live compress (sent _ (by simp [HashPlan.interactions])))
      (steps_logged blocks state live compress (fun i hi => sent i (List.mem_cons_of_mem _ hi)))

theorem ProviderRow.hash {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {traces : List (Option Trace)} {events : List Event}
    {k : Kind} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
    {id : F} {digest : Digest} {p : HashPlan} {log : Log}
    (provider : ProviderRow key params pvs traces events k a trace pv j out id digest)
    (checked : checkHashInventory key = true) (plan : k.hashPlan = some p)
    (seeds : Seeds params log) (compress : UnitCompressLogged log events) :
    Absorb log zero (p.blocks (frameAt trace pv j)) digest := by
  have shape := List.all_eq_true.mp checked k k.listed
  simp only [plan, provider.airAt, Option.any_some] at shape
  have logged := plan_logged p provider.live seeds compress (fun i hi =>
    provider.included _ (L.row_emit provider.accepted (List.contains_iff_mem.mp
      (List.all_eq_true.mp shape i hi))))
  have result : p.result = k.output := by
    cases k <;> simp [Kind.hashPlan] at plan
    all_goals subst p; rfl
  rw [result] at logged
  rw [provider.digestEq]
  exact logged

end VLean.K.ClosedExpr
