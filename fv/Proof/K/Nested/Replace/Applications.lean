import Proof.K.Nested.Replace.PhApp
import Proof.K.Nested.Replace.Walk
import Proof.K.Nested.ArrayOps.Take

set_option autoImplicit false
namespace VLean.K.Nested.Replace
open Swirl Expressions CoreSoundness
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open Shift (readTerm TakeReads)
open LevelNorm (need)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {names : Names}

local notation "atC" => cell r.cur
local notation "tr" => readTerm names d traces

private theorem ph_no {e b n : Nat}
    (result : PhResult names d 0 0 0 ((tr (atC e)).phApp? (atC b).val (atC n).val)) :
    (tr (atC e)).phApp? (atC b).val (atC n).val = none :=
  result.elim (fun h => h.2.2.2) (fun h => (by decide : (0 : F) ≠ 1) h.1 |>.elim)

private theorem ph_yes {e b n slot us : Nat}
    (result : PhResult names d 1 (atC slot) (atC us) ((tr (atC e)).phApp? (atC b).val (atC n).val)) :
    (tr (atC e)).phApp? (atC b).val (atC n).val =
      some (names.constant (d.slot (atC slot)), readLevels names d (atC us)) :=
  result.elim (fun h => (by decide : (1 : F) ≠ 0) h.1 |>.elim) (fun h => h.2)

private theorem hole_noPh {e xs us b n : Nat}
    (result : PhResult names d 0 0 0 ((tr (atC e)).phApp? (atC b).val (atC n).val)) :
    (Operation.apps xs us b n).hole names d traces r (tr (atC e)) = none := by
  simp [Operation.hole, ConLeche.Expr.appHole?, ph_no result]

private theorem hole_levels {e xs us b n slot v : Nat}
    (result : PhResult names d 1 (atC slot) (atC v) ((tr (atC e)).phApp? (atC b).val (atC n).val))
    (different : readLevels names d (atC v) ≠ readLevels names d (atC us)) :
    (Operation.apps xs us b n).hole names d traces r (tr (atC e)) = none := by
  simp [Operation.hole, ConLeche.Expr.appHole?, ph_yes result, ConLeche.nestCanonSub, different]

private theorem hole_member {e xs us b n slot : Nat}
    (result : PhResult names d 1 (atC slot) (atC us) ((tr (atC e)).phApp? (atC b).val (atC n).val))
    (members : MemberReads events d traces) (inj : Function.Injective names.constant)
    (request : ((46, [atC slot, atC xs, 0]), (1 : F)) ∈ events) :
    (Operation.apps xs us b n).hole names d traces r (tr (atC e)) = none := by
  simp only [Operation.hole, ConLeche.Expr.appHole?, ph_yes result, Option.bind_some,
    ConLeche.nestCanonSub, beq_self_eq_true, ite_true, member_miss names inj members request, Option.map_none]

private theorem keep_const {e xs us b n : Nat} {slot : ConLeche.Name} {ls : List ConLeche.Level}
    (shape : tr (atC e) = .const slot ls)
    (miss : (Operation.apps xs us b n).hole names d traces r (tr (atC e)) = none) :
    tr (atC e) = (Operation.apps xs us b n).apply names d traces r (tr (atC e)) := by
  rw [shape] at miss ⊢
  simp only [Operation.apply, ConLeche.Expr.replaceApps]
  rw [show (ConLeche.Expr.const slot ls).appHole? _ _ _ = none from miss, Option.getD_none]

private theorem apps_hit (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) (take : TakeReads events (Arrays.readArray d traces))
    (members : MemberReads events d traces) (inj : Function.Injective names.constant)
    (ph : checkPh key = true) (levels : K.Levels.checkAir key = true)
    (readLevel : d.readLevel = K.Levels.read traces)
    {sel : Nat} {tag : F} (kind : tag = 4 ∨ tag = 3)
    (live : Active params events (appsHit sel tag) r) :
    tr (atC 148) = (Operation.apps 141 173 83 138).apply names d traces r (tr (atC 110)) := by
  have result : PhResult names d 1 (atC 86) (atC 173)
      ((tr (atC 110)).phApp? (atC 83).val (atC 138).val) := npPhApp_of_request store ph names
    (live.request (message := [c 110, c 83, c 138, k 1, c 86, c 173])
      (by simp [appsHit, member]))
  have matched := ph_yes result
  have index := first_member store get take members names inj live
    (slot := 86) (xs := 141) (i := 135) (entry := 119) (pre := 157)
    (by intro it mem; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ mem)))
    (by simp [appsHit, member, node]) (by simp [appsHit, member, node])
  have out := fvar_at (names := names) store live (start := 148) (index := .add (c 135) (c 138))
    (by simp [appsHit, member, findReads]) (by simp [appsHit, member, node]) (by simp [appsHit, member, node])
  have type := live.column (col := 151) (rhs := c 164) (by simp [appsHit, member, node])
  obtain ⟨row, sorted, ht, hx, _, _⟩ := Apps.expr_at store live (start := 164)
    (by simp [appsHit, member, findReads])
  have st := live.column (col := 165) (rhs := k 2) (by simp [appsHit, member, node])
  have su := live.column (col := 166) (rhs := c 128) (by simp [appsHit, member, node])
  have zeroTag := live.poly (e := c 129) (by simp [appsHit, member, node])
  have level := LevelMax.record store.batch levels
    (live.record (bus := 4) (start := 128) (width := 7) (by
      simp [appsHit, member, findReads, Judgment.Normal.record, LevelNorm.level]))
  have zero := level.shape.isZero zeroTag
  have indexVal := LevelNorm.val_add (live.natBound (col := 135) (by simp [appsHit, member]))
    (live.natBound (col := 138) (by simp [appsHit, member]))
  have out' : tr (atC 148) = .fvar ((atC 138).val + (atC 135).val) (.sort .zero) := by
    rw [out]
    simp only [total] at type st su
    simp [readTerm, total, indexVal, Nat.add_comm, show 148 + 3 = 151 by decide, type,
      sorted, construct, ht, hx, st, su, readLevel, zero, term, CoreSoundness.level]
  have hole : (Operation.apps 141 173 83 138).hole names d traces r (tr (atC 110)) =
      some (tr (atC 148)) := by
    simp only [Operation.hole, ConLeche.Expr.appHole?, matched, Option.bind_some,
      ConLeche.nestCanonSub, beq_self_eq_true, ite_true, index, Option.map_some, out']
  obtain ⟨src, value, ht', _, _, _⟩ := Apps.expr_at store live (start := 110)
    (by simp [appsHit, member])
  have st := live.column (col := 111) (rhs := k tag) (by
    rcases kind with h | h <;> subst tag <;> simp [appsHit, member, node])
  rcases kind with h | h <;> subst tag
  all_goals
    simp only [total] at st
    simp [construct, ht', st] at value
    simp only [readTerm, value, term, Operation.hole] at hole
    simp only [readTerm, value, term, Operation.apply, ConLeche.Expr.replaceApps, hole, Option.getD_some]

/-- Every checked unit request on bus 179 reads K49 with the canonical K50
substitution. A hit stops the walk at the whole application. A miss
continues the walk into both application children. -/
theorem npRepApps_of_request (store : Store key params pvs heights traces events d)
    (checked : checkApps key = true) (ph : checkPh key = true)
    (get : Arrays.checkGet key = true) (take : ArrayOps.checkTake key = true)
    (concat : Judgment.Stuck.checkConcat key = true) (members : MemberReads events d traces)
    (levelStore : K.Levels.checkAir key = true)
    (clNeq : Levels.checkClNeq key = true) (lConcat : Levels.checkLConcat key = true)
    (neq : Levels.checkNpLvNeqA key = true)
    (readLevel : d.readLevel = K.Levels.read traces) (decoder : d.readLevels = Arrays.readLevels traces)
    (names : Names) (constantNames : Function.Injective names.constant)
    (levelNames : Function.Injective names.levelParam)
    {e xs us b n out : F} (sent : ((179, [e, xs, us, b, n, out]), (1 : F)) ∈ events) :
    readTerm names d traces out = (readTerm names d traces e).replaceApps
      (ConLeche.nestCanonSub (readNames names d traces xs) (readLevels names d us) n.val)
      b.val n.val := by
  have takeReads : TakeReads events (Arrays.readArray d traces) := ArrayOps.takeReads store take concat
  have placeholder {e b n ok slot us : F} (request : ((178, [e, b, n, ok, slot, us]), (1 : F)) ∈ events) :=
    npPhApp_of_request store ph names request
  have different {u v : F} (request : ((218, [u, v]), (1 : F)) ∈ events) :=
    levels_ne store levelStore clNeq lConcat neq decoder names levelNames request
  induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on generalizing e out with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 179 ≠ 2) sent
    simp only [appsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [appsHit, appNoPh, appLevels, appMember, constNoPh, constLevels, constMember,
        leaf, literal, compound, member, Operation.args, List.map_cons, List.map_nil,
        total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    · exact apps_hit store get takeReads members constantNames ph levelStore readLevel (.inl rfl) live
    · refine binary_of_live store (.inl rfl) live ?_ (fun _ => ?_)
      · intro old new smaller request
        exact ih _ (rank ▸ smaller) request rfl
      · exact hole_noPh (placeholder (live.request (message := [c 104, c 101, c 131, k 0, k 0, k 0]) (by decide)))
    · refine binary_of_live store (.inl rfl) live ?_ (fun _ => ?_)
      · intro old new smaller request
        exact ih _ (rank ▸ smaller) request rfl
      · exact hole_levels
          (placeholder (live.request (message := [c 128, c 101, c 155, k 1, c 104, c 180]) (by decide)))
          (different (live.request (message := [c 180, c 174]) (by decide)))
    · refine binary_of_live store (.inl rfl) live ?_ (fun _ => ?_)
      · intro old new smaller request
        exact ih _ (rank ▸ smaller) request rfl
      · exact hole_member
          (placeholder (live.request (message := [c 128, c 101, c 155, k 1, c 104, c 174]) (by decide)))
          members constantNames (live.request (message := [c 104, c 158, k 0]) (by decide))
    · exact apps_hit store get takeReads members constantNames ph levelStore readLevel (.inr rfl) live
    · apply keep_const (const_at store live (start := 86) (by decide) (by decide))
      exact hole_noPh (placeholder (live.request (message := [c 86, c 83, c 95, k 0, k 0, k 0]) (by decide)))
    · apply keep_const (const_at store live (start := 110) (by decide) (by decide))
      exact hole_levels
        (placeholder (live.request (message := [c 110, c 83, c 119, k 1, c 86, c 135]) (by decide)))
        (different (live.request (message := [c 135, c 129]) (by decide)))
    · apply keep_const (const_at store live (start := 110) (by decide) (by decide))
      exact hole_member
        (placeholder (live.request (message := [c 110, c 83, c 119, k 1, c 86, c 129]) (by decide)))
        members constantNames (live.request (message := [c 86, c 122, k 0]) (by decide))
    · refine binary_of_live store (.inr (.inl rfl)) live ?_ (fun h => (by decide : (5 : F) ≠ 4) h |>.elim)
      intro old new smaller request
      exact ih _ (rank ▸ smaller) request rfl
    · refine binary_of_live store (.inr (.inr rfl)) live ?_ (fun h => (by decide : (6 : F) ≠ 4) h |>.elim)
      intro old new smaller request
      exact ih _ (rank ▸ smaller) request rfl
    all_goals
      first
      | exact leaf_of_live store (.inl rfl) live
      | exact leaf_of_live store (.inr (.inl rfl)) live
      | exact leaf_of_live store (.inr (.inr rfl)) live
      | exact literal_of_live store live
      | refine let_of_live store live ?_
      | refine proj_of_live store live ?_
    all_goals
      intro old new smaller request
      exact ih _ (rank ▸ smaller) request rfl

end VLean.K.Nested.Replace
