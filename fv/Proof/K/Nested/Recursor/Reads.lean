import Proof.K.Nested.Recursor.Inventory
import Proof.K.Nested.Occur
import Proof.K.Nested.Typing
import Proof.K.Nested.Tables
import Proof.K.Spine
import Proof.Families.NestedWalkedGenRec
import Proof.Families.NestedPublicWalkedGeneratorBridge

/-! The lookups which the `recursor` rules make in the other certificate
families, and the reading of a stored recursor term as an encoded one.

`View.BlockTables` reads the universe and parameter counts and the generated
recursor types. The predicates below add the columns that only these rules
read. Each states what one entry denotes in the public block `p` and the
witness `w`. None states a clause that these rules check: the prefix length,
the class counts, the target and the rule shapes are compared by the rows. -/

set_option autoImplicit false
namespace VLean.K.Nested.Recursor
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open CoreSoundness (Names term level)
open Shift (readTerm readTerms)
open Typing (levelNames Request)
open FamilySoundness.NestedWalkedGenRec (pubGenWithData_spec pubCtorsWith_spec)

/-! ### Terms at the level representation -/

/-- The universe names of a recursor are the range `[0, nu + L)`. -/
theorem paramNames_recursor (b : Block) :
    Occur.paramNames (levelNames b.large) 0 (b.numUniverses + b.large.toNat) = recursorFormals b := by
  unfold Occur.paramNames recursorFormals formals
  rw [Nat.sub_zero, ← List.range_eq_range']
  cases b.large
  · simp [levelNames, indexNames]
  · simp [levelNames, indexNames, List.range_succ_eq_map, Function.comp_def]

private theorem param_small {b : Block} {i : Nat}
    (mem : (levelNames b.large).levelParam i ∈ recursorFormals b) : i < b.numUniverses + b.large.toNat := by
  unfold recursorFormals formals at mem
  cases large : b.large
  · simpa [large, levelNames, indexNames] using mem
  · cases i with
    | zero => simp
    | succ i => simpa [large, levelNames, indexNames, motiveName] using mem

private theorem level_small {b : Block} {u : Level}
    (defined : (level (levelNames b.large) u).allParamsDefined (recursorFormals b) = true) :
    lpb u ≤ b.numUniverses + b.large.toNat := by
  induction u with
  | param i =>
    exact param_small (List.contains_iff_mem.mp (by
      simpa [level, ConLeche.Level.allParamsDefined] using defined))
  | _ => simp_all [level, lpb, ConLeche.Level.allParamsDefined, Nat.max_le]

private theorem levels_small {b : Block} {us : List Level}
    (defined : ∀ u ∈ us, (level (levelNames b.large) u).allParamsDefined (recursorFormals b) = true) :
    us.foldr (fun u n => max (lpb u) n) 0 ≤ b.numUniverses + b.large.toNat := by
  induction us with
  | nil => exact Nat.zero_le _
  | cons u us ih =>
    exact Nat.max_le.mpr ⟨level_small (defined u (by simp)),
      ih fun x mem => defined x (List.mem_cons_of_mem _ mem)⟩

/-- A stored term whose reading declares its universe names is within the
recursor's universe arity. -/
theorem small_of_defined {b : Block} {e : VLean.Expr}
    (defined : (term (levelNames b.large) id e).allLevelParamsDefined (recursorFormals b) = true) :
    exprLpb e ≤ b.numUniverses + b.large.toNat := by
  induction e with
  | sort u => exact level_small defined
  | const c us =>
    refine levels_small fun u mem => ?_
    simp only [term, ConLeche.Expr.allLevelParamsDefined, List.all_map, List.all_eq_true] at defined
    exact defined u mem
  | _ => simp_all [term, exprLpb, ConLeche.Expr.allLevelParamsDefined, Nat.max_le]

/-- Such a term reads as its encoding at the recursor's universe names. -/
theorem encode_of_defined {b : Block} {d : Decoders} {traces : List (Option Trace)} {e : F}
    (defined : (readTerm (levelNames b.large) d traces e).allLevelParamsDefined (recursorFormals b) = true) :
    readTerm (levelNames b.large) d traces e = encode (recursorFormals b) (readExpr d traces e) :=
  Typing.term_recursorFormals b (small_of_defined defined)

/-! ### Entries of the certificate -/

/-- The class code: 0 at an outside class, `t + 1` at member `t`. -/
def memberCode : Option Nat → Nat
  | none => 0
  | some t => t + 1

/-- The entries read by these rules at one certificate key, beyond
`View.BlockTables`. -/
structure EntryReads (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (b first : F) (p : PublicBlock) (w : RelaxedWitness) : Prop where
  header : ∀ {q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec},
    Request events 222 [b, first, q, nu, np, l, nm, nr, na, ns, nc, nmin, nrt, nt, rp, sort, isProp, rec] →
    p.original.members.length = nm.val ∧ p.recursors.length = nr.val ∧ w.gtys.length = nr.val ∧
      w.read.slots.length = ns.val ∧ w.classes.length = nc.val ∧ p.recPrefix = rp.val ∧
      ((shape p w.sort).isProp = true ↔ isProp = 1)
  recursors : ∀ {r id ni tgt nr ty cls gty},
    Request events 228 [b, first, r, id, ni, tgt, nr, ty, cls, gty] →
    ∃ rc gens, p.recursors[r.val]? = some rc ∧ rc.constant.type = readExpr d traces ty ∧
      rc.numIndices = ni.val ∧ rc.rules.length = nr.val ∧ min r.val p.original.members.length = tgt.val ∧
      w.read.recCls[r.val]? = some cls.val ∧ w.gens[r.val]? = some gens ∧ gens.length = nr.val
  rules : ∀ {r j id nf rhs gen}, Request events 229 [b, first, r, j, id, nf, rhs, gen] →
    ∃ rc row gens, p.recursors[r.val]? = some rc ∧ rc.rules[j.val]? = some row ∧
      row.ctor = d.slot id ∧ row.numFields = nf.val ∧ row.rhs = readExpr d traces rhs ∧
      w.gens[r.val]? = some gens ∧
      gens[j.val]? = some (encode (recursorFormals p.original) (readExpr d traces gen))
  classes : ∀ {i ind lvls ds npc ni member nc ty},
    Request events 232 [b, first, i, ind, lvls, ds, npc, ni, member, nc, ty] →
    ∃ M, w.classes[i.val]? = some M ∧
      M.lvls = (d.readLevels lvls).map (level (levelNames p.original.large)) ∧
      M.ds = readTerms (levelNames p.original.large) d traces ds ∧ M.nIdx = ni.val ∧
      memberCode M.member = member.val ∧ M.ctors.length = nc.val
  classCtors : ∀ {i j id nf}, Request events 233 [b, first, i, j, id, nf] →
    ∃ M x, w.classes[i.val]? = some M ∧ M.ctors[j.val]? = some x ∧
      x.1.name = indexNames.constant (d.slot id) ∧ x.2 = nf.val
  genCtors : ∀ {i j id nf tyD tyN s}, Request events 234 [b, first, i, j, id, nf, tyD, tyN, s] →
    ∃ x, (w.gen.ctors.getD i.val [])[j.val]? = some x ∧ x.nF = nf.val
  recLevels : ∀ {ps holes tHoles phs chs idLv shLv recLv elim names recs apps},
    Request events 223 [b, first, ps, holes, tHoles, phs, chs, idLv, shLv, recLv, elim, names, recs, apps] →
    (d.readLevels recLv).map (level (levelNames p.original.large)) =
      (recursorFormals p.original).map .param

/-- The generated type and right-hand side requests, computed by the generator
family (`docs/nested-public/contract.md` §1.14). -/
structure GeneratorReads (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (b first : F) (p : PublicBlock) (w : RelaxedWitness) : Prop where
  type : ∀ {i out}, Request events 365 [b, first, i, out] →
    ConLeche.classGenRecTy w.gen i.val = some (readTerm (levelNames p.original.large) d traces out)
  rule : ∀ {i j lvs out x}, Request events 368 [b, first, i, j, lvs, out] →
    (w.gen.ctors.getD i.val [])[j.val]? = some x →
    ConLeche.classGenRule w.gen
        (ConLeche.classRecOf w.read.recCls (generatedConsts (shape p w.sort).recs w.gtys))
        ((d.readLevels lvs).map (level (levelNames p.original.large))) i.val x =
      some (readTerm (levelNames p.original.large) d traces out)

/-- Two rules of one recursor whose constructors have one address name them by
one slot id. `NpKeys` compares ids, while the certificate's `ruleKeys` compares
addresses. A slot id determines its address, but the converse is proved only
for the point kinds (`Slot.PointNames.point_address_same_id`). -/
def ConstructorIds (events : List Event) (d : Decoders) (b first : F) : Prop :=
  ∀ {r j j' id id' : F} {fields fields' xs ys : List F},
    Request events 229 ([b, first, r, j, id] ++ fields) →
    Request events 229 ([b, first, r, j', id'] ++ fields') →
    Request events 7 (id :: xs) → Request events 7 (id' :: ys) → d.slot id = d.slot id' → id = id'

/-! ### The shape of the generator input -/

/-- What these rules use of the generator input besides its two functions. -/
structure GeneratorShape (p : PublicBlock) (w : RelaxedWitness) : Prop where
  parameters : w.gen.nP = p.original.numParams
  slots : w.gen.slots = w.read.slots
  classes : w.classes.map stripM = w.gen.cls.map stripM
  constructors : ∀ i, (w.gen.ctors.getD i []).length = (w.gen.cls.getD i default).ctors.length

/-- The certificate's `generated` and `agree` clauses give this shape. -/
theorem GeneratorShape.of_generated {fe : ConLeche.FEnv} {p : PublicBlock} {w : RelaxedWitness}
    (generated : pubGenWithData fe (shape p w.sort) w.params w.read w.data = some w.gen)
    (agree : w.classes.map stripM = w.gen.cls.map stripM) : GeneratorShape p w := by
  rw [pubGenWithData_eq] at generated
  obtain ⟨parameters, _, slots, _, _, ctors, _, _⟩ := pubGenWithData_spec generated
  obtain ⟨count, entries⟩ := pubCtorsWith_spec ctors
  refine ⟨parameters, slots, agree, fun i => ?_⟩
  rcases Nat.lt_or_ge i w.gen.cls.length with inside | outside
  · rw [(entries i inside).1, List.length_map]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (count ▸ outside),
      List.getElem?_eq_none outside]
    rfl

/-! ### The layouts of the providers used -/

/-- The layout checks of the K providers whose proofs these rules use, besides
the typing and comparison families. -/
structure HelperChecks (key : OracleCircuit) : Prop where
  levels : Levels.checkAir key = true
  get : Arrays.checkGet key = true
  concat : Judgment.Stuck.checkConcat key = true
  spine : Spine.checkInventory key = true
  strip : Tele.checkStrip key = true
  stripLams : Tele.checkStripL key = true
  opened : Tele.checkOpen key = true
  one : Shift.checkOne key = true
  bvarSeq : Tele.checkBvarSeq key = true
  map : Close.checkMap key = true
  lift : Lift.checkLift key = true
  prefixed : Close.checkPre key = true
  abs : Close.checkAbs key = true
  range : Lift.checkRange key = true
  bound : Occur.checkLBB key = true
  noFvar : Occur.checkNoFv key = true
  levelConcat : Nested.Levels.checkLConcat key = true
  levelIn : Occur.checkLvIn key = true
  levelsIn : Occur.checkLvInA key = true
  levelRange : Occur.checkLpIn key = true
  tables : Tables.checkInventory key = true

end VLean.K.Nested.Recursor
