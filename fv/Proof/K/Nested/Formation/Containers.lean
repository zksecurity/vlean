import Proof.K.Nested.Typing.Normalized
import Proof.K.Nested.RootWalk.Container
import Proof.K.Nested.RootWalk.Certificate
import Proof.K.Nested.RootWalk.View
import Proof.K.Nested.Classes.External
import Proof.K.Nested.Tables.External

/-! The walk and the class reader use the same list of constructor names.
The walk reads names, while the class reader also checks the empty universe
array on each constant. The latter is recovered here from the keep row. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open CoreSoundness RootWalk
open Judgment.Application (Store)
open Judgment.Normal (provider_of_request)
open Infer (Bundle Unit)
open Shift (readTerms)
open Select (name)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {block first : F}
  {before : Context} {groups : List SourceGroup} {roles : Roles}
  {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness}

theorem containerTerms (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : RootWalk.HelperChecks key) (checked : checkContainer key = true)
    {C i acc np : F} (sent : Unit events 285 [block, first, C, i, acc, np]) :
    readTerms indexNames (Arrays.withLevels d traces) traces acc =
      (readN B d traces acc).map (fun n => .const n []) := by
  induction rank : 2 ^ 28 - i.val using Nat.strong_induction_on generalizing i acc np with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch checked (by decide : 285 ≠ 2) sent
    simp only [containerMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · have empty := array_empty store live (start := 86) (by decide) (by decide)
      simp only [readN, readTerms, Replace.readNames, empty, List.map_nil]
    · have less := (Select.next_index (live.natBound (col := 163) (by decide))).2
      have tail := ih _ less (live.request (bus := 285)
        (message := [c 110, c 157, c 117, k 1 +ₑ c 163, c 93, c 160]) (by decide)) rfl
      have single := array_single store live (start := 215) (prior := 202) (entry := 148) (by decide)
        (by decide) (by decide) (by decide) (array_empty store live (start := 202) (by decide) (by decide))
      have joined := Judgment.Stuck.readsConcat store checks.apart.infer.concat
        (live.request (bus := 60) (message := [c 215, c 93, c 86]) (by decide))
      have read := (Select.expr_const store live (start := 148) (by decide)).2
        (live.column (rhs := k 3) (by decide))
      have array := live.record (bus := 6) (start := 190) (width := 6) (by decide)
      have off : cell r.cur 191 = 0 := live.poly (e := c 191) (by decide)
      have start : cell r.cur (148 + 3) = cell r.cur 190 := live.column (rhs := c 190) (by decide)
      change Unit events 6 [cell r.cur 190, cell r.cur 191, cell r.cur 192,
        cell r.cur 193, cell r.cur 194, cell r.cur 195] at array
      rw [off] at array
      have nil := Select.level_nil store array
      simp only [total, readN, readTerms, Replace.readNames] at tail joined ⊢
      rw [joined, single, read, start, nil, List.singleton_append, List.map_cons, List.map_cons,
        List.map_cons, tail]
      rfl
    · exact ih _ (Select.next_index (live.natBound (col := 147) (by decide))).2
        (live.request (bus := 285)
          (message := [c 103, c 141, c 110, k 1 +ₑ c 147, c 86, c 144]) (by decide)) rfl

theorem resultTerms (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : RootWalk.HelperChecks key) (containers : checkContainer key = true)
    (results : checkRes key = true) {C np cs : F} (sent : Unit events 286 [block, first, C, np, cs]) :
    readTerms indexNames (Arrays.withLevels d traces) traces cs =
      (readN B d traces cs).map (fun n => .const n []) := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch results (by decide : 286 ≠ 2) sent
  simp only [resMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    change [_, _, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
    exact containerTerms store checks containers (live.request (bus := 285)
      (message := [c 103, c 141, c 110, k 0, c 86, c 144]) (by decide))

theorem constructorNames {env : ConLeche.Env} {C : ConLeche.Name}
    {ns : List ConLeche.Name} {xs : List (ConLeche.ConstantVal × Nat × Nat)}
    (lists : Lists env.find? C ns xs) : ns = xs.map (·.1.name) := by
  induction lists with
  | nil => rfl
  | @cons n x _ _ sent _ ih =>
    obtain ⟨ci, found, entry⟩ := Option.bind_eq_some_iff.mp sent
    have same := FamilySoundness.NestedSourceEnv.find_name found
    have own : ci.name = x.1.name := by
      unfold ConLeche.nestCtorEntry at entry
      split at entry <;> simp at entry
      split at entry <;> try simp at entry
      split at entry <;> simp at entry
      rw [← entry.2]
      rfl
    exact congrArg₂ List.cons (same.symm.trans own) ih

/-- The declarations exposed by the view, together with the walk over
a container's constructors, give all four source reads of the classes. -/
theorem classSource (set : Compare.Setting key params pvs heights traces events d)
    (checks : RootWalk.HelperChecks key) (layout : RootWalk.checkInventory key = true)
    (slots : SlotEquality events d)
    {roots : Digest → SourceGroup} {ctors : Nat → List Constant}
    (views : Tables.ViewInputs key params pvs traces events d block first src p w roots ctors)
    (observed : View.SourceObservations before d events)
    (negative : View.NegativeReads d events before first.val src.entries)
    (former : Select.Materialized events d traces block first src)
    (constructor : MaterializedCtors events d traces block first src) (roles : Roles) :
    Classes.SourceReads events d traces block first src.environment := by
  have same := Typing.withLevels_eq set.readLevel set.readLevels
  have store : Store key params pvs heights traces events (Arrays.withLevels d traces) :=
    same.symm ▸ set.store
  have view : Views events d traces block first (walkBundle roles src p) src.environment.find? :=
    views_of_family store views.checked views.owner (same.symm ▸ views.history) (same.symm ▸ views.source)
      (same.symm ▸ views.data) (same.symm ▸ former) (same.symm ▸ constructor)
      (same.symm ▸ negative) (same.symm ▸ observed)
  have inputs : Classes.SourceInputs key params pvs traces events d block first src roots ctors :=
    ⟨views.checked, views.history, views.source, views.data, negative, observed, fun sent => former sent⟩
  simp only [RootWalk.checkInventory, Bool.and_eq_true] at layout
  have entries : checkEntry key = true := by simp only [layout]
  have containers : checkContainer key = true := by simp only [layout]
  have results : checkRes key = true := by simp only [layout]
  refine Classes.sourceReads_of_view set.store set.readLevels inputs ?_ ?_
  · intro i np cs sent
    obtain ⟨xs, target, recorded⟩ :=
      npContainerRes_of_request (K := certificateBlock roles src p w)
        store checks entries containers results slots view sent
    refine ⟨xs.map fun e => (e.1, e.2.2), ?_, ?_⟩
    · unfold ConLeche.targetCtorsOf ConLeche.nestContainer
      simp only [ConLeche.mkFEnv_find?_fun]
      exact target
    · have eq := resultTerms (B := walkBundle roles src p) store checks containers results sent
      rw [same, constructorNames (env := src.environment) recorded, List.map_map] at eq
      rw [eq, List.map_map]
      rfl
  · intro i slot np nf sent
    have read := npCtorEntry_of_request (K := certificateBlock roles src p w) store checks
      entries slots view sent
    rcases read with ⟨_, cv, found⟩ | ⟨bad, _⟩
    · obtain ⟨ci, entry, ok⟩ := Option.bind_eq_some_iff.mp found
      exact ⟨ci, cv, entry, ok⟩
    · exact absurd bad (by decide)

end VLean.K.Nested.Formation
