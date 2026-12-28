import Proof.K.Nested.Close.Recursion
import Proof.K.Nested.Substitution
import Proof.K.Nested.ArrayOps

set_option autoImplicit false
namespace VLean.K.Nested.Close
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open Judgment.Stuck (array_nil array_snoc checkConcat readsConcat)
open CoreSoundness (Names term)
open Shift (readTerm readTerms)
open Substitution (positionalNames parameterNames)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame}

local notation "atC" => cell r.cur

/-- The stores and checked provider inventories used by the operations of NpMap. -/
structure MapChecks (key : OracleCircuit) : Prop where
  map : checkMap key = true
  concat : checkConcat key = true
  get : Arrays.checkGet key = true
  inst1 : Shift.checkOne key = true
  lift : Lift.checkLift key = true
  instLift : Lift.checkInstLift key = true
  drop : checkDrop key = true
  abs : checkAbs key = true
  pre : checkPre key = true
  range : Lift.checkRange key = true
  repF : Apps.checkRep key = true
  erase : Apps.checkErase key = true
  levels : Levels.checkAir key = true
  levelConcat : Nested.Levels.checkLConcat key = true
  lsubst : Substitution.checkSubst key = true
  lsubstArray : Substitution.checkSubstArray key = true
  linst : Substitution.checkExpr key = true

/-- Pointwise operations, with universe indices translated to distinct numeric names.
The fallback for op 1 is unused on a cons row, which has a checked Get at zero.
Unassigned operation codes can only use the empty-array row. -/
noncomputable def mapElement (constant : Nat → ConLeche.Name) (d : Decoders)
    (traces : List (Option Trace)) (op : Nat) (n1 n2 n3 ea la : F) (e : ConLeche.Expr) :
    ConLeche.Expr :=
  let names := positionalNames constant
  match op with
  | 1 => e.instantiate1 ((readTerms names d traces ea)[0]?.getD (.sort .zero)) n1.val
  | 2 => e.liftLooseBVars n1.val n2.val
  | 4 => e.dropVars n1.val
  | 5 => (e.dropVars n1.val).liftLooseBVars n2.val n3.val
  | 6 => ConLeche.Expr.abstractPrefix n1.val n2.val e
  | 7 => e.replaceFVars (fun i => (Apps.tableLookup (Arrays.readArray d traces ea) i).map (term names id))
  | 8 =>
    let us := Arrays.readLevels traces la
    e.instantiateLevelParams (parameterNames us.length) (us.map (CoreSoundness.level names))
  | 9 => e.fvarTypeD
  | 10 => e.instantiateLift (readTerms names d traces ea) n1.val
  | 11 => e.eraseFVarTys
  | _ => e

def indexedElement (op : F) (n1 j : Nat) (x : ConLeche.Expr) : ConLeche.Expr :=
  if op = 3 then x.liftLooseBVars n1 j else .fvar (n1+j) x

/-- Both indexed operations use the suffix at n3 and the current accumulator
size as the index passed to the element function. -/
def MapMeaning (constant : Nat → ConLeche.Name) (d : Decoders) (traces : List (Option Trace))
    (op n1 n2 n3 ea la xs ys : F) : Prop :=
  let names := positionalNames constant
  if op = 3 ∨ op = 12 then
    n2 = 0 ∧ readTerms names d traces ys =
      List.mapIdx.go (indexedElement op n1.val) ((readTerms names d traces xs).drop n3.val)
        (readTerms names d traces ea).toArray
  else
    readTerms names d traces ys =
      (readTerms names d traces xs).map (mapElement constant d traces op.val n1 n2 n3 ea la)

private noncomputable def mapRank (names : Names) (d : Decoders) (traces : List (Option Trace))
    (op index xs : F) : Nat :=
  ((readTerms names d traces xs).drop (if op = 3 ∨ op = 12 then index.val else 0)).length

private theorem pointwiseCons (store : Store key params pvs heights traces events d)
    (concat : checkConcat key = true) (constant : Nat → ConLeche.Name)
    {sel x y : Nat} {op : F} {zeros : List Swirl.Expr} {reads : List Interaction}
    (live : Active params events (mapCons sel op x y zeros reads) r)
    (ordinary : ¬ (op = 3 ∨ op = 12))
    (head : readTerm (positionalNames constant) d traces (atC y) =
      mapElement constant d traces op.val (atC 113) (atC 116) (atC 119) (atC 100) (atC 107)
        (readTerm (positionalNames constant) d traces (atC x)))
    (rec : ∀ {xs ys : F}, mapRank (positionalNames constant) d traces op (atC 119) xs <
        mapRank (positionalNames constant) d traces op (atC 119) (atC (x+16)) →
      ((175, [op, atC 113, atC 116, atC 119, atC 100, atC 107, xs, ys]), (1 : F)) ∈ events →
      MapMeaning constant d traces op (atC 113) (atC 116) (atC 119) (atC 100) (atC 107) xs ys) :
    MapMeaning constant d traces op (atC 113) (atC 116) (atC 119) (atC 100) (atC 107)
      (atC (x+16)) (atC (y+16)) := by
  have empty := array_nil live store (start := 122)
    (by simp [mapCons, member, Apps.arrayRecord]) (live.poly (e := c 123) (by simp [mapCons, member]))
  have single {col : Nat}
      (mem : Apps.arrayRecord sel (col+9) ∈ (mapCons sel op x y zeros reads).reads)
      (fields : ∀ z ∈ snocZeros sel (col+9) 122 col, z ∈ (mapCons sel op x y zeros reads).zeros) :
      Arrays.readArray d traces (atC (col+9)) = [readExpr d traces (atC col)] := by
    have snoc := array_snoc live store (start := col+9) (prior := 122) (entry := col) mem
      (live.column (rhs := k 1) (fields _ (by simp [snocZeros, mapCons, member])))
      (live.column (rhs := c 122) (fields _ (by simp [snocZeros, mapCons, member])))
      (live.column (rhs := c col) (fields _ (by simp [snocZeros, mapCons, member])))
    simpa [empty] using snoc
  have left := single (col := x) (by simp [mapCons, member])
    (by intro z hz; simp [mapCons, member, hz])
  have right := single (col := y) (by simp [mapCons, member])
    (by intro z hz; simp [mapCons, member, hz])
  have input := readsConcat store concat
    (live.request (bus := 60) (message := [c (x+9), c (x+23), c (x+16)])
      (by simp [mapCons, member, Nat.add_assoc]))
  have output := readsConcat store concat
    (live.request (bus := 60) (message := [c (y+9), c (y+23), c (y+16)])
      (by simp [mapCons, member, Nat.add_assoc]))
  simp only [total, left, right, List.singleton_append] at input output
  have smaller : mapRank (positionalNames constant) d traces op (atC 119) (atC (x+23)) <
      mapRank (positionalNames constant) d traces op (atC 119) (atC (x+16)) := by
    simp [mapRank, ordinary, readTerms, input]
  have tail := rec smaller (live.request (bus := 175)
    (message := [k op, c 113, c 116, c 119, c 100, c 107, c (x+23), c (y+23)])
    (by simp [mapCons, member, Nat.add_assoc]))
  simp only [MapMeaning, ordinary, ite_false, readTerms, output, input, List.map_cons,
    List.cons.injEq] at tail ⊢
  exact ⟨head, tail⟩

private theorem mapNil_of_live (store : Store key params pvs heights traces events d)
    (constant : Nat → ConLeche.Name) (live : Active params events mapNil r) :
    MapMeaning constant d traces (atC 122) (atC 113) (atC 116) (atC 119)
      (atC 100) (atC 107) (atC 125) (atC 132) := by
  have n3 := Occur.excluded_of_live live (start := 121) (tag := 3) (flag := 139) (by decide)
  have n12 := Occur.excluded_of_live live (start := 121) (tag := 12) (flag := 141) (by decide)
  have src := array_nil live store (start := 125) (by decide) (live.poly (e := c 126) (by decide))
  have out := array_nil live store (start := 132) (by decide) (live.poly (e := c 133) (by decide))
  simp [MapMeaning, n3, n12, readTerms, src, out]

private theorem goNil_of_live (store : Store key params pvs heights traces events d)
    (constant : Nat → ConLeche.Name) {sel : Nat} {op : F} (indexed : op = 3 ∨ op = 12)
    (live : Active params events (mapGoNil sel op) r) :
    MapMeaning constant d traces op (atC 113) 0 (atC 116) (atC 100) (atC 107) (atC 119) (atC 100) := by
  obtain ⟨len, bound⟩ := arrayLength store live (positionalNames constant) (start := 119)
    (by simp [mapGoNil, member])
  have diff := live.bound (s := Occur.splitAt sel (.add (c 116) (.mul (c 123) (k (-1)))) 126)
    (by simp [mapGoNil, member]) live.live
  have le := le28 bound diff (right := atC 116) (by simp only [Occur.splitAt, total]; grind)
  simp [MapMeaning, indexed, List.drop_eq_nil_of_le (len.trans_le le), List.mapIdx.go]

private theorem goCons_of_live (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) (constant : Nat → ConLeche.Name)
    {sel : Nat} {op : F} {zeros : List Swirl.Expr} {reads : List Interaction}
    (live : Active params events (mapGoCons sel op zeros reads) r) (indexed : op = 3 ∨ op = 12)
    (head : readTerm (positionalNames constant) d traces (atC 142) =
      indexedElement op (atC 120).val (atC 104).val (readTerm (positionalNames constant) d traces (atC 126)))
    (rec : ∀ {j ea : F}, mapRank (positionalNames constant) d traces op j (atC 135) <
        mapRank (positionalNames constant) d traces op (atC 123) (atC 135) →
      ((175, [op, atC 120, 0, j, ea, atC 114, atC 135, atC 151]), (1 : F)) ∈ events →
      MapMeaning constant d traces op (atC 120) 0 j ea (atC 114) (atC 135) (atC 151)) :
    MapMeaning constant d traces op (atC 120) 0 (atC 123) (atC 100) (atC 114) (atC 135) (atC 151) := by
  let names := positionalNames constant
  have entry := getTerm store get names (xs := atC 135) (index := atC 123) (x := atC 126)
    (live.request (bus := 8) (message := [c 135, c 123, c 126]) (by simp [mapGoCons, member]))
  have suffix := drop_eq_cons entry
  have next := valAddOne (live.natBound (col := 123) (by simp [mapGoCons, member]))
  have len := (arrayLength store live names (start := 100) (by simp [mapGoCons, member])).1
  have push := array_snoc live store (start := 107) (prior := 100) (entry := 142)
    (by simp [mapGoCons, member, Apps.arrayRecord])
    (live.column (rhs := k 1) (by simp [mapGoCons, member, snocZeros]))
    (live.column (rhs := c 100) (by simp [mapGoCons, member, snocZeros]))
    (live.column (rhs := c 142) (by simp [mapGoCons, member, snocZeros]))
  have smaller : mapRank names d traces op (1 + atC 123) (atC 135) <
      mapRank names d traces op (atC 123) (atC 135) := by
    simp [mapRank, indexed, next, suffix]
  have rest := rec smaller (live.request (bus := 175)
    (message := [k op, c 120, k 0, .add (k 1) (c 123), c 107, c 114, c 135, c 151])
    (by simp [mapGoCons, member]))
  have pushed : (readTerms names d traces (atC 107)).toArray =
      (readTerms names d traces (atC 100)).toArray.push (readTerm names d traces (atC 142)) := by
    apply Array.toList_inj.mp
    simp [readTerms, readTerm, push]
  simp only [MapMeaning, indexed, ite_true, true_and, next, total] at rest ⊢
  rw [suffix, List.mapIdx.go, rest, pushed]
  change (readTerms names d traces (atC 100)).length = (atC 104).val at len
  simp only [← show positionalNames constant = names from rfl] at len head
  rw [← show positionalNames constant = names from rfl, List.size_toArray, len, head]

private theorem fvtype_of_live (store : Store key params pvs heights traces events d)
    (names : Names) (live : Active params events mapFvType r) :
    readTerm names d traces (atC 159) = (readTerm names d traces (atC 129)).fvarTypeD := by
  obtain ⟨_, value, ht, _, hy, _⟩ := Apps.expr_at store live (start := 129) (by decide)
  have tag := live.column (col := 130) (rhs := k 1) (by decide)
  have ty := live.column (col := 132) (rhs := c 159) (by decide)
  simp [readTerm, value, construct, ht, hy, tag, ty, total, term, ConLeche.Expr.fvarTypeD]

private theorem fvtypeOther_of_live (store : Store key params pvs heights traces events d)
    (names : Names) (live : Active params events mapOther r) :
    readTerm names d traces (atC 159) = (readTerm names d traces (atC 129)).fvarTypeD := by
  obtain ⟨_, value, ht, _, _, _⟩ := Apps.expr_at store live (start := 129) (by decide)
  have tag := Occur.excluded_of_live live (start := 129) (tag := 1) (flag := 189) (by decide)
  have same := live.column (col := 159) (rhs := c 129) (by decide)
  have notFvar : (atC 130).val ≠ 1 := fun e => tag (Fin.ext e)
  simp only [total] at same
  rw [same]
  simp only [readTerm, value, construct, ht]
  split <;> simp_all [term, Core.Primitive.Literal.expr, ConLeche.Expr.fvarTypeD]

private theorem hole_of_live (store : Store key params pvs heights traces events d)
    (names : Names) (live : Active params events mapHoleGo r) :
    readTerm names d traces (atC 142) =
      indexedElement 12 (atC 120).val (atC 104).val (readTerm names d traces (atC 126)) := by
  obtain ⟨_, value, ht, hx, hy, _⟩ := Apps.expr_at store live (start := 142) (by decide)
  have tag := live.column (col := 143) (rhs := k 1) (by decide)
  have index := live.column (col := 144) (rhs := .add (c 104) (c 120)) (by decide)
  have ty := live.column (col := 145) (rhs := c 126) (by decide)
  have acc := (arrayLength store live names (start := 100) (by decide)).2
  change (atC 104).val < 2 ^ 28 at acc
  have base := live.natBound (col := 120) (by decide)
  have val : (atC 104 + atC 120).val = (atC 120).val + (atC 104).val := by
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  have ne : (12 : F) ≠ 3 := by decide
  simp [readTerm, value, construct, ht, hx, hy, tag, index, ty, total, term, indexedElement, ne, val]

/-- Each unit NpMap request reads either a pointwise map or one of the two
indexed accumulator operations, with all recursive requests checked. -/
theorem npMap_of_request (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : MapChecks key) (constant : Nat → ConLeche.Name) {op n1 n2 n3 ea la xs ys : F}
    (sent : ((175, [op, n1, n2, n3, ea, la, xs, ys]), (1 : F)) ∈ events) :
    MapMeaning constant (Arrays.withLevels d traces) traces op n1 n2 n3 ea la xs ys := by
  let names := positionalNames constant
  induction rank : mapRank names (Arrays.withLevels d traces) traces op n3 xs
      using Nat.strong_induction_on generalizing op n1 n2 n3 ea la xs ys with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checks.map (by decide : 175 ≠ 2) sent
    simp only [mapMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _, _, _, _] = [op, n1, n2, n3, ea, la, xs, ys] at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    all_goals
      first
      | exact mapNil_of_live store constant live
      | exact goNil_of_live store constant (by decide) live
      | refine goCons_of_live store checks.get constant live (by decide) ?_ ?_
        rotate_left
        · intro _ _ smaller sent
          exact ih _ (rank ▸ smaller) sent rfl
      | refine pointwiseCons store checks.concat constant live (by decide) ?_ ?_
        rotate_left
        · intro _ _ smaller sent
          exact ih _ (rank ▸ smaller) sent rfl
    · have entry := getTerm store checks.get names
        (live.request (bus := 8) (message := [c 100, k 0, c 129]) (by decide))
      have image := Shift.npInst1_of_request store checks.inst1 names
        (live.request (bus := 165) (message := [c 138, c 129, c 113, c 168]) (by decide))
      change (readTerms names (Arrays.withLevels d traces) traces (cell r.cur 100))[0]? =
        some (readTerm names (Arrays.withLevels d traces) traces (cell r.cur 129)) at entry
      simpa [mapElement, show (1 : F).val = 1 from rfl, entry, names, total] using image
    · exact Lift.npLift_of_request store checks.lift names
        (live.request (bus := 167) (message := [c 129, c 113, c 116, c 159]) (by decide))
    · have image := Lift.npLift_of_request store checks.lift names
        (live.request (bus := 167) (message := [c 126, c 120, c 104, c 142]) (by decide))
      simpa [indexedElement, total] using image
    · exact npDrop_of_request store checks.drop checks.inst1 checks.levels rfl names
        (live.request (bus := 169) (message := [c 129, c 113, c 159]) (by decide))
    · have dropped := npDrop_of_request store checks.drop checks.inst1 checks.levels rfl names
        (live.request (bus := 169) (message := [c 129, c 113, c 189]) (by decide))
      have lifted := Lift.npLift_of_request store checks.lift names
        (live.request (bus := 167) (message := [c 189, c 116, c 119, c 159]) (by decide))
      simp only [total] at dropped lifted
      rw [lifted, dropped]
      rfl
    · exact npAbsPre_of_request store checks.pre checks.abs checks.range names
        (live.request (bus := 171) (message := [c 113, c 116, c 129, c 159]) (by decide))
    · exact Apps.npRepF_conLeche_of_request store checks.get checks.repF names
        (live.request (bus := 176) (message := [c 129, c 100, c 159]) (by decide))
    · exact Substitution.npLInst_conLeche store checks.levels checks.get checks.levelConcat checks.lsubst
        checks.lsubstArray checks.linst constant id
        (live.request (bus := 174) (message := [c 129, c 107, c 159]) (by decide))
    · exact fvtype_of_live store names live
    · exact fvtypeOther_of_live store names live
    · exact Lift.npInstLift_of_request store checks.lift checks.instLift checks.get names
        (live.request (bus := 168) (message := [c 129, c 100, c 113, c 159]) (by decide))
    · exact Apps.npErase_conLeche_of_request store checks.levels rfl checks.erase names
        (live.request (bus := 177) (message := [c 129, c 159]) (by decide))
    · exact hole_of_live store names live

/-- The generic nil row is the only provider for an unassigned operation code. -/
theorem npMap_unassigned_of_request (store : Store key params pvs heights traces events d)
    (checked : checkMap key = true) {op n1 n2 n3 ea la xs ys : F}
    (unassigned : op.val ∉ List.range' 1 12)
    (sent : ((175, [op, n1, n2, n3, ea, la, xs, ys]), (1 : F)) ∈ events) :
    Arrays.readArray d traces xs = [] ∧ Arrays.readArray d traces ys = [] := by
  obtain ⟨m, among, r, live, message⟩ :=
    provider_of_request store.batch checked (by decide : 175 ≠ 2) sent
  simp only [mapMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change [cell r.cur 122, cell r.cur 113, cell r.cur 116, cell r.cur 119,
      cell r.cur 100, cell r.cur 107, cell r.cur 125, cell r.cur 132] =
      [op, n1, n2, n3, ea, la, xs, ys] at message
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    exact ⟨array_nil live store (start := 125) (by decide) (live.poly (e := c 126) (by decide)),
      array_nil live store (start := 132) (by decide) (live.poly (e := c 133) (by decide))⟩
  all_goals
    change [_, _, _, _, _, _, _, _] = [op, n1, n2, n3, ea, la, xs, ys] at message
    rw [← (List.cons.inj message).1] at unassigned
    exact False.elim (unassigned (by
      simp only [total]
      decide))

end VLean.K.Nested.Close
