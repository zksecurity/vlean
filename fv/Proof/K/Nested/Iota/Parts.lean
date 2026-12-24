import Proof.K.Nested.Iota.Fire
import Proof.K.Nested.Iota.Frame
import Proof.K.Nested.Typing.Scope

/-! `NpPartsOf` and `NpPartsAt`: the two readings of the parts of a rule's
equation, from the recursor's type and from its constructor. -/

set_option autoImplicit false
namespace VLean.K.Nested.Iota
open Swirl Expressions
open CoreSoundness (Names term level)
open Compare (Setting UnitRequest)
open Core.Families.Nested.PublicCheck (indexNames formals encode)
open Judgment.Normal (Active provider_of_request)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The parts of an equation in four stored arrays. -/
noncomputable def readParts (names : Names) (d : Decoders) (traces : List (Option Trace))
    (fd idx us ps : F) : ConLeche.IotaParts :=
  ⟨readTerms names d traces fd, readTerms names d traces idx, readLvls names traces us,
    readTerms names d traces ps⟩

/-- The parts of rule `i` read from the recursor's own type. The firing mode
of the rule has no part in this reading. -/
def PartsOfMeaning (names : Names) (d : Decoders) (traces : List (Option Trace)) (sh : ConLeche.BlockShape)
    (r i fd idx us ps : F) : Prop :=
  ∃ rc rl, sh.recs[r.val]? = some rc ∧ rc.rules[i.val]? = some rl ∧
    ConLeche.iotaPartsOf rc.cvR rc.mI rc.rP i.val { rl with fire := ConLeche.recFire sh rc } =
      some (readParts names d traces fd idx us ps)

/-- The parts of rule `i` read through its constructor at the rule's firing
mode. The constructor has the parameters `np` and the stored type `ctype`. -/
def PartsAtMeaning (names : Names) (d : Decoders) (traces : List (Option Trace)) (sh : ConLeche.BlockShape)
    (find : ConLeche.Name → Option ConLeche.ConstantInfo) (r i fd idx us ps : F) : Prop :=
  ∃ rc rl cv np nf parent, sh.recs[r.val]? = some rc ∧ rc.rules[i.val]? = some rl ∧
    find rl.ctor = some (.ctorInfo cv np nf parent) ∧
    ConLeche.iotaPartsAt cv np rc.mI rc.rP { rl with fire := ConLeche.recFire sh rc } =
      some (readParts names d traces fd idx us ps)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {names : Names} {sh : ConLeche.BlockShape} {pre large : Nat}
  {find : ConLeche.Name → Option ConLeche.ConstantInfo} {annotations : Nat → Option Nat}

/-- A difference of values, when the field difference does not wrap. -/
theorem val_sub_of_le {x y z : F} (sum : x + y = z) (le : y.val ≤ z.val) : x.val = z.val - y.val := by
  have eq := congrArg Fin.val sum
  rw [Fin.val_add] at eq
  omega

/-- A frame has the prefix length of the recursor, and its motive variable
is a prefix binder. -/
theorem frame_facts {cv : ConLeche.ConstantVal} {major rP : Nat} {pre' doms : List ConLeche.Expr}
    {body : ConLeche.Expr} {u : ConLeche.Level}
    (frame : ConLeche.iotaFrame cv major rP = some (pre', doms, body, u)) :
    pre'.length = rP ∧ ∀ i, body.getAppFn = .bvar i → major - rP + 1 ≤ i ∧ i < major - rP + 1 + rP := by
  simp only [ConLeche.iotaFrame, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at frame
  obtain ⟨⟨ps, rest⟩, outer, ⟨ds, b⟩, inner, l, motive, rfl, rfl, rfl, rfl⟩ := frame
  have len := stripPis_length _ _ _ _ outer
  refine ⟨len, fun i head => ?_⟩
  simp only [ConLeche.motiveLevel?, head, len] at motive
  split at motive
  · next inside => exact inside
  · exact absurd motive (by simp)

theorem npPartsOf_of_request (set : Setting key params pvs heights traces events d)
    (checked : checkInventory key = true) (look : Lookups events d traces names)
    {b first i j fd idx us ps : F}
    (block : BlockReads events d traces names b first sh pre large find annotations)
    (sent : UnitRequest events 388 [b, first, i, j, fd, idx, us, ps]) :
    PartsOfMeaning names d traces sh i j fd idx us ps := by
  obtain ⟨m, among, r, live, message⟩ :=
    provider_of_request set.store.batch (checkedBus checked (rows := partsOfMembers) (by simp [buses]))
      (by decide : 388 ≠ 2) sent
  simp only [partsOfMembers, List.mem_singleton] at among
  subst among
  change [cell r.cur 68, cell r.cur 155, cell r.cur 361, cell r.cur 228, cell r.cur 141, cell r.cur 247,
    cell r.cur 419, cell r.cur 328] = _ at message
  simp only [List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
  obtain ⟨rc, rl, found, rule, _, fields⟩ := block.rule (live.request (bus := 229)
    (message := [c 68, c 155, c 361, c 228, c 87, c 325, c 364, c 158]) (by decide))
  obtain ⟨rc', found', prefixLen, major, _, _, type⟩ := block.recursor (live.request (bus := 228)
    (message := [c 68, c 155, c 361, c 376, c 319, c 400, c 322, c 403, c 84, c 167]) (by decide))
  cases found.symm.trans found'
  obtain ⟨_, _, recPrefix⟩ := block.header (live.request (bus := 222)
    (message := [c 68, c 155, c 212, c 209, c 194, c 182, c 179, c 197, c 185, c 203, c 188, c 191,
      c 200, c 206, c 215, c 221, c 176, c 218]) (by decide))
  obtain ⟨rc', found', frame⟩ := npIotaFrame_of_request set checked look block (live.request (bus := 386)
    (message := [c 68, c 155, c 361, c 342, c 120, c 75, c 412]) (by decide))
  cases found.symm.trans found'
  have minors := npMinors_of_request set checked look block (live.request (bus := 387)
    (message := [c 68, c 155, c 361, ((c 215 +ₑ (c 279 *ₑ k (-1))) +ₑ c 319), c 346, c 45])
    (by decide)) rc _ _ _ _ found frame
  obtain ⟨prefixSize, motive⟩ := frame_facts frame
  have headBody := (look.spine (live.request (bus := 15) (message := [c 75, c 59, c 52]) (by decide))).1
  have varBody := bvar_at set names live (start := 59) (x := 279) (by decide) (by decide) (by decide)
  have pick := look.get (live.request (bus := 8) (message := [c 45, c 228, c 352]) (by decide))
  have varPick := bvar_at set names live (start := 352) (x := 349) (by decide) (by decide) (by decide)
  have minor := look.get (live.request (bus := 8) (message := [c 342, c 349, c 111]) (by decide))
  have strip := look.strip (live.request (bus := 199) (message := [c 111, c 325, c 148, c 263]) (by decide))
  have domain := look.get (live.request (bus := 8) (message := [c 120, c 319, c 298]) (by decide))
  obtain ⟨headMajor, argsMajor⟩ :=
    look.spine (live.request (bus := 15) (message := [c 298, c 307, c 291]) (by decide))
  have constMajor := const_at set names live (start := 307) (us := 419) (by decide) (by decide) (by decide)
  have none : readTerms names d traces (cell r.cur 134) = [] :=
    terms_nil set names live (start := 134) (by decide) (by decide)
  have fields' := look.liftIdx (live.request (bus := 175)
    (message := [k 3, (c 215 +ₑ (c 349 *ₑ k (-1))), k 0, k 0, c 134, c 282, c 148, c 141]) (by decide)) none
  obtain ⟨binders, count⟩ :=
    look.piAll (live.request (bus := 201) (message := [c 263, c 316, c 127, c 238]) (by decide))
  have argsMinor := (look.spine (live.request (bus := 15) (message := [c 238, c 254, c 231]) (by decide))).2
  have firsts := look.take (live.request (bus := 197) (message := [c 231, c 319, c 272]) (by decide))
  have indices := look.dropLift (live.request (bus := 175)
    (message := [k 5, c 316, (c 215 +ₑ (c 349 *ₑ k (-1))), c 325, c 134, c 282, c 272, c 247]) (by decide))
  have kept := look.take (live.request (bus := 197) (message := [c 291, c 288, c 335]) (by decide))
  have pinned := look.drop (live.request (bus := 175)
    (message := [k 4, c 319, k 0, k 0, c 134, c 282, c 335, c 328]) (by decide))
  obtain ⟨len, lenBound⟩ : (readTerms names d traces (cell r.cur 291)).length = (cell r.cur 295).val ∧
      (cell r.cur 295).val < 2 ^ 28 := terms_length set names live (start := 291) (by decide)
  obtain ⟨size, _⟩ : (readTerms names d traces (cell r.cur 342)).length = (cell r.cur 346).val ∧
      (cell r.cur 346).val < 2 ^ 28 := terms_length set names live (start := 342) (by decide)
  have nBound := live.natBound (col := 319) (by decide)
  have pBound := live.natBound (col := 215) (by decide)
  have amount := truncated_at live (len := 295) (n := 319) (out := 288) (short := 373) (long := 425)
    (both := 426) (lo := 427) (hi := 428) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (live.natBound (col := 288) (by decide)) nBound lenBound
  simp only [total] at type recPrefix major fields headBody pick minor strip domain headMajor argsMajor
  simp only [total] at fields' binders count argsMinor firsts indices kept pinned minors frame motive
  have width : rc.mI - rc.rP = (cell r.cur 319).val := by omega
  obtain ⟨low, high⟩ := motive _ (headBody.trans varBody)
  rw [width] at low high
  have mot : (cell r.cur 215 + cell r.cur 279 * -1 + cell r.cur 319).val =
      rc.rP + (cell r.cur 319).val - (cell r.cur 279).val := by
    have sum := val_add pBound nBound
    rw [val_sub_of_le (show _ + cell r.cur 279 = cell r.cur 215 + cell r.cur 319 by grind) (by omega), sum]
    omega
  rw [mot, ← size, ← minorsOf_eq] at minors
  -- The chosen minor premise is the listed position `q`.
  rw [minors.2, List.getElem?_map, varPick] at pick
  obtain ⟨q, listed, same⟩ := Option.map_eq_some_iff.mp pick
  cases ConLeche.Expr.bvar.inj same
  have inside : (cell r.cur 349).val < rc.rP := by
    have mem := List.mem_of_getElem? listed
    rw [minorsOf_eq, List.mem_filter, List.mem_range] at mem
    exact mem.1.trans_eq prefixSize
  have lift : (cell r.cur 215 + cell r.cur 349 * -1).val = rc.rP - (cell r.cur 349).val := by
    rw [val_sub_of_le (show _ + cell r.cur 349 = cell r.cur 215 by grind) (by omega)]
    omega
  refine ⟨rc, rl, found, rule, ?_⟩
  simp only [ConLeche.iotaPartsOf, frame, width, Option.bind_eq_bind, Option.bind_some, headBody, varBody,
    listed, List.getD_eq_getElem?_getD, minor, domain, Option.getD_some, fields, strip, headMajor,
    constMajor, argsMajor, piTele_eq, binders, argsMinor, Option.pure_def]
  simp only [readParts, fields', indices, firsts, pinned, kept, lift, count, amount, len]

/-- The constructor's reading of the parts, once the levels and parameters of
the rule's firing mode are known. -/
private theorem partsAt_core (look : Lookups events d traces names) (named : Named names)
    {b first slot arity ctype np nf lv ct cpre cbody ps rev inst fd concl hd args idx fields : F}
    (block : BlockReads events d traces names b first sh pre large find annotations)
    {rl : ConLeche.RecRule} {major rP : Nat}
    (ctor : UnitRequest events 245 [b, first, slot, arity, ctype, np, nf])
    (enough : arity.val ≤ (Arrays.readLevels traces lv).length)
    (instance_ : UnitRequest events 174 [ctype, lv, ct]) (outer : UnitRequest events 199 [ct, np, cpre, cbody])
    (reversed : UnitRequest events 108 [ps, rev]) (lifted : UnitRequest events 168 [cbody, rev, 0, inst])
    (inner : UnitRequest events 199 [inst, fields, fd, concl]) (spine : UnitRequest events 15 [concl, hd, args])
    (dropped : UnitRequest events 198 [args, np, idx])
    (name : rl.ctor = indexNames.constant (d.slot slot)) (size : rl.nfields = fields.val)
    (levels : rl.ctorLevels (formals arity.val) = readLvls names traces lv)
    (parameters : rl.iotaParams rP np.val = readTerms names d traces ps)
    (length : (readTerms names d traces ps).length = np.val) (le : rP ≤ major)
    (count : (readTerms names d traces idx).length = major - rP) :
    ∃ cv parent, find rl.ctor = some (.ctorInfo cv np.val nf.val parent) ∧
      ConLeche.iotaPartsAt cv np.val major rP rl = some (readParts names d traces fd idx lv ps) := by
  obtain ⟨cv, parent, found, lps, type, bound⟩ := block.constructor ctor
  have formal : (formals arity.val).length = arity.val := by simp [formals]
  have specialized : cv.type.instantiateLevelParams cv.levelParams (readLvls names traces lv) =
      readTerm names d traces ct := by
    rw [type, lps, readTerm, look.levelInst instance_]
    exact (term_instantiate named (Typing.formals_nodup _) (by rw [formal]; exact enough)
      (by rw [formal]; exact bound)).symm
  refine ⟨cv, parent, name ▸ found, ?_⟩
  have strip := look.strip inner
  rw [look.instLift lifted, look.reverse reversed] at strip
  change ((readTerm names d traces cbody).instantiateLift _ 0).stripPis _ = _ at strip
  have indices := look.dropL dropped
  rw [← (look.spine spine).2] at indices
  have ready : (readTerms names d traces ps).length = np.val ∧ rP ≤ major ∧
      ((readTerm names d traces concl).getAppArgs.drop np.val).length = major - rP :=
    ⟨length, le, indices ▸ count⟩
  have parameters' : rl.iotaParams rP np.val = readTerms names d traces ps := parameters
  simp only [ConLeche.iotaPartsAt, lps, levels, parameters'] at specialized ⊢
  simp only [specialized, look.strip outer, Option.bind_eq_bind, Option.bind_some, size, strip,
    guard, ready, and_self, ite_true, Option.pure_def, readParts, indices]

theorem npPartsAt_of_request (set : Setting key params pvs heights traces events d)
    (checked : checkInventory key = true) (look : Lookups events d traces names) (named : Named names)
    (own : ∀ i, names.levelParam (large + i) = indexNames.levelParam i) {b first i j fd idx us ps : F}
    (block : BlockReads events d traces names b first sh pre large find annotations)
    (sent : UnitRequest events 389 [b, first, i, j, fd, idx, us, ps]) :
    PartsAtMeaning names d traces sh find i j fd idx us ps := by
  obtain ⟨m, among, r, live, message⟩ :=
    provider_of_request set.store.batch (checkedBus checked (rows := partsAtMembers) (by simp [buses]))
      (by decide : 389 ≠ 2) sent
  simp only [partsAtMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    change [cell r.cur 48, cell r.cur 154, cell r.cur 268, cell r.cur 227, cell r.cur 147, cell r.cur 230,
      cell r.cur 246, cell r.cur 261] = _ at message
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    obtain ⟨rc, rl, found, rule, name, size⟩ := block.rule (live.request (bus := 229)
      (message := [c 48, c 154, c 268, c 227, c 114, c 258, c 278, c 157]) (by decide))
    obtain ⟨rc', found', prefixLen, major, _, _, _⟩ := block.recursor (live.request (bus := 228)
      (message := [c 48, c 154, c 268, c 287, c 252, c 311, c 255, c 314, c 80, c 166]) (by decide))
    cases found.symm.trans found'
    obtain ⟨largeEq, _, recPrefix⟩ := block.header (live.request (bus := 222)
      (message := [c 48, c 154, c 211, c 208, c 193, c 181, c 178, c 196, c 184, c 202, c 187, c 190,
        c 199, c 205, c 214, c 220, c 175, c 217]) (by decide))
    have psLen : (readTerms names d traces (cell r.cur 261)).length = (cell r.cur 265).val :=
      (terms_length set names live (start := 261) (by decide)).1
    have idxLen : (readTerms names d traces (cell r.cur 230)).length = (cell r.cur 234).val :=
      (terms_length set names live (start := 230) (by decide)).1
    have usLen : (Arrays.readLevels traces (cell r.cur 246)).length = (cell r.cur 250).val :=
      (levels_length set live (start := 246) (by decide)).1
    have psCount : cell r.cur 265 = cell r.cur 86 := live.column (col := 265) (rhs := c 86) (by decide)
    have idxCount : cell r.cur 234 = cell r.cur 252 := live.column (col := 234) (rhs := c 252) (by decide)
    rw [psCount] at psLen
    rw [idxCount] at idxLen
    simp only [total] at name size prefixLen major largeEq recPrefix
  · have fire := npFire_of_request set checked look block (live.request (bus := 385)
      (message := [c 48, c 154, c 268, k 0, k 0, k 0]) (by decide))
    obtain ⟨rc', found', ⟨_, fire⟩ | ⟨one, _⟩⟩ := fire
    swap
    · exact absurd (show (0 : F) = 1 from one) (by decide)
    cases found.symm.trans found'
    have arity : cell r.cur 250 = cell r.cur 45 := live.column (col := 250) (rhs := c 45) (by decide)
    have params' := (look.levelParams (live.request (bus := 48) (message := [c 246, c 181]) (by decide))).2
    have pins := (look.bvarSeq (live.request (bus := 205) (message := [c 261, c 214]) (by decide))).2
    have fits : (cell r.cur 86).val ≤ (cell r.cur 214).val :=
      le_at live (live.natBound (col := 86) (by decide)) (lo := 323) (hi := 324)
        (e := (c 86 *ₑ k (-1)) +ₑ c 214) (by decide) (by simp only [total]; grind)
    simp only [total] at params' pins
    rw [usLen, arity, largeEq] at params'
    rw [psLen, recPrefix, ← prefixLen] at pins
    obtain ⟨cv, parent, ctor, parts⟩ := partsAt_core (rl := { rl with fire := ConLeche.recFire sh rc })
      (major := rc.mI) (rP := rc.rP) look named block
      (live.request (bus := 245) (message := [c 48, c 154, c 114, c 45, c 138, c 86, c 83]) (by decide))
      (by simp only [total]; rw [usLen, arity])
      (live.request (bus := 174) (message := [c 138, c 246, c 105]) (by decide))
      (live.request (bus := 199) (message := [c 105, c 86, c 98, c 62]) (by decide))
      (live.request (bus := 108) (message := [c 261, c 271]) (by decide))
      (live.request (bus := 168) (message := [c 62, c 271, k 0, c 237]) (by decide))
      (live.request (bus := 199) (message := [c 237, c 258, c 147, c 89]) (by decide))
      (live.request (bus := 15) (message := [c 89, c 71, c 55]) (by decide))
      (live.request (bus := 198) (message := [c 55, c 86, c 230]) (by decide))
      name size
      (by
        simp only [ConLeche.RecRule.ctorLevels, fire, readLvls, total]
        rw [params']
        simp only [formals, List.map_map]
        exact List.map_congr_left fun i _ => congrArg ConLeche.Level.param (own i).symm)
      (by
        have small : min (cell r.cur 86).val rc.rP = (cell r.cur 86).val := by omega
        simp only [ConLeche.RecRule.iotaParams, fire, total]
        rw [pins, small])
      psLen (by omega) (by simp only [total]; omega)
    exact ⟨rc, rl, cv, _, _, parent, found, rule, ctor, parts⟩
  · have fire := npFire_of_request set checked look block (live.request (bus := 385)
      (message := [c 48, c 154, c 268, k 1, c 246, c 261]) (by decide))
    obtain ⟨rc', found', ⟨zero, _⟩ | ⟨_, fire⟩⟩ := fire
    · exact absurd (show (1 : F) = 0 from zero) (by decide)
    cases found.symm.trans found'
    have fits : (cell r.cur 45).val ≤ (cell r.cur 250).val :=
      le_at live (live.natBound (col := 45) (by decide)) (lo := 323) (hi := 324)
        (e := (c 45 *ₑ k (-1)) +ₑ c 250) (by decide) (by simp only [total]; grind)
    obtain ⟨cv, parent, ctor, parts⟩ := partsAt_core (rl := { rl with fire := ConLeche.recFire sh rc })
      (major := rc.mI) (rP := rc.rP) look named block
      (live.request (bus := 245) (message := [c 48, c 154, c 114, c 45, c 138, c 86, c 83]) (by decide))
      (by simp only [total]; rw [usLen]; exact fits)
      (live.request (bus := 174) (message := [c 138, c 246, c 105]) (by decide))
      (live.request (bus := 199) (message := [c 105, c 86, c 98, c 62]) (by decide))
      (live.request (bus := 108) (message := [c 261, c 271]) (by decide))
      (live.request (bus := 168) (message := [c 62, c 271, k 0, c 237]) (by decide))
      (live.request (bus := 199) (message := [c 237, c 258, c 147, c 89]) (by decide))
      (live.request (bus := 15) (message := [c 89, c 71, c 55]) (by decide))
      (live.request (bus := 198) (message := [c 55, c 86, c 230]) (by decide))
      name size
      (by simp only [ConLeche.RecRule.ctorLevels, fire])
      (by simp only [ConLeche.RecRule.iotaParams, fire])
      psLen (by omega) (by simp only [total]; omega)
    exact ⟨rc, rl, cv, _, _, parent, found, rule, ctor, parts⟩

end VLean.K.Nested.Iota
