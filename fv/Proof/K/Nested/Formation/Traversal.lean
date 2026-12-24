import Proof.K.Nested.Formation.Closing
import Proof.K.Nested.Walk

/-! Join the recursive walk to the root and seed loops. The only constructor
walk used at the root starts with the member's own constructors. The header
gives the lookup of every name in this list, and its holes are free variables. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl Expressions CoreSoundness
open Judgment.Application (Store)
open Infer (Bundle Unit readA)
open Judgment.Normal (provider_of_request)
open Walk (readNames readCtors readAct readProg holesOf readGroup)
variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {K : RootWalk.Block} {block first : F}

/-- The two columns of the frame group are parallel, including for a
frame used directly as the seed of an outside class. -/
theorem frameLengths (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (inventory : Walk.checkFrame key = true)
    {h n act pK pH pB us ds gN gT : F}
    (sent : Unit events 273 [block, first, h, n, act, pK, pH, pB, us, ds, gN, gT]) :
    (readNames B d traces gN).length = (readA B d traces gT).length := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 273 ≠ 2) sent
  simp only [Walk.frameMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  subst among
  change [_, _, _, _, _, _, _, _, _, _, _, _] = _ at payload
  simp only [total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  rw [(Walk.length_at B store live 168).2.1, (Walk.length_at B store live 175).1,
    (show cell r.cur 172 = cell r.cur 179 from live.column (rhs := .cur 179) (by decide))]

def ctorAt (K : RootWalk.Block) (n : ConLeche.Name) : ConLeche.ConstantVal × Nat :=
  (K.table n).getD default

theorem ctorAt_list {ns : List ConLeche.Name} {xs : List (ConLeche.ConstantVal × Nat)}
    (looked : ns.mapM K.table = some xs) : ns.map (ctorAt K) = xs := by
  induction ns generalizing xs with
  | nil => exact Option.some.inj looked
  | cons n ns ih =>
    rw [List.mapM_cons] at looked
    cases here : K.table n with
    | none => rw [here] at looked; contradiction
    | some x =>
      cases tail : ns.mapM K.table with
      | none => rw [here, tail] at looked; contradiction
      | some ys =>
        rw [here, tail] at looked
        obtain rfl : x :: ys = xs := Option.some.inj looked
        rw [List.map_cons, ctorAt, here, ih tail]
        rfl

theorem emptyStack {keys holes bases : F}
    (hk : readA B d traces keys = []) (hh : readA B d traces holes = [])
    (hb : readA B d traces bases = []) :
    Walk.Stack B d traces keys holes bases ∧ readProg B d traces keys holes bases = [] := by
  constructor
  · constructor <;> simp only [hk, hh, hb, List.not_mem_nil, false_implies, implies_true]
  · simp [readProg, hk, holesOf]

theorem present {xs : List ConLeche.Expr} (opened : RootWalk.Openers xs) : .bvar 0 ∉ xs := by
  intro mem
  obtain ⟨_, _, eq⟩ := opened _ mem
  contradiction

theorem walkOfSteps
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (inventory : Walk.checkInventory key = true)
    (steps : Walk.Meaning events d traces block first B K.ctx (ctorAt K) K.rows) :
    RootWalk.Walk events d traces block first B K := by
  have frames : Walk.checkFrame key = true := by
    simp only [Walk.checkInventory, Bool.and_eq_true] at inventory
    simp only [inventory]
  refine ⟨?_, ?_, ?_, steps.sites, steps.instLit, ?_⟩
  · intro h n act pK pH pB base nF j cur ks nds res sent ha hk hh hb
    obtain ⟨stack, nil⟩ := emptyStack hk hh hb
    have result := (steps.walk h).tele sent stack
    rw [nil, readAct, ha, List.map_nil] at result
    exact ⟨_, result⟩
  · intro h n act pK pH pB hi us ds names holes cs j sent ha hk hh hb opened L table
    obtain ⟨stack, nil⟩ := emptyStack hk hh hb
    have result := (steps.walk h).ctors sent stack (present opened)
    rw [nil, readAct, ha, List.map_nil, readCtors, ← List.map_drop, ctorAt_list table] at result
    exact result
  · intro h n act pK pH pB us ds ns ts sent ha hk hh hb
    obtain ⟨stack, nil⟩ := emptyStack hk hh hb
    have result := (steps.walk h).frame sent stack
    rw [nil, readAct, ha, List.map_nil, readGroup] at result
    have parallel := frameLengths (B := B) store frames sent
    exact ⟨_, List.map_fst_zip parallel.le, List.map_snd_zip parallel.ge, result⟩
  · intro names us ds holes cty out sent _ opened
    exact steps.crest sent (present opened)

end VLean.K.Nested.Formation
