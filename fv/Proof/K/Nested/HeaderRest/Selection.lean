import Proof.K.Nested.HeaderRest.Consumers
import Proof.K.Nested.Select.Premises

/-! The header entries read by the selection and apartness families.

Both families state their lookups at an inference bundle `B` with the names
of the certificate. Two clauses of `Select.Rows` have a part which no header
row checks: the minor slot named by a generated constructor, and the field
classification of bus 355. They remain premises of `selectRows`. The class
clause needs the prefix openers of the classes, and the array clause the
former holes. The header rows check neither. -/

set_option autoImplicit false
noncomputable section
namespace VLean.K.Nested.HeaderRest
open Swirl Expressions Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open CoreSoundness (level)
open Judgment.Application (Store)
open Header (hdr)
open Infer (Bundle Unit readE readA)
open Typing (levelNames)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {j : Nat} {T : Tables} {H : Header.Tables} {p : PublicBlock} {w : RelaxedWitness}
  {B : Bundle}

/-- The header data of the witness, as the apartness family reads it. -/
def headerOf (p : PublicBlock) (w : RelaxedWitness) : Apart.Header :=
  ⟨shape p w.sort, w.gen.formerTys, w.params, w.classes⟩

/-- The row lookups of the selection family. -/
theorem selectRows (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checked : checkInventory key = true) (names : B.names = levelNames p.original.large)
    (h : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (tables : Recovers key params pvs traces events r T)
    (block : Header.Represents (Arrays.withLevels d traces) traces r H p w)
    (rep : Represents (Arrays.withLevels d traces) traces r H T p w)
    (minorSlot : ∀ {i n slot nf tyD tyN s : F},
      Unit events 234 [cell r.cur 56, cell r.cur 80, i, n, slot, nf, tyD, tyN, s] →
      ∃ ihs, ConLeche.classMinorSlot (m := ConLeche.CheckM) w.read i.val (name d slot) = .ok (s.val, ihs))
    (fields : ∀ {i n s fvs : F}, Unit events 355 [cell r.cur 56, cell r.cur 80, i, n, s, fvs, 0] →
      ∀ x ihs, (w.gen.ctors.getD i.val [])[n.val]? = some x →
        ConLeche.classMinorSlot (m := ConLeche.CheckM) w.read i.val x.cv.name = .ok (s.val, ihs) →
        ConLeche.classFieldsOf (m := ConLeche.CheckM) (shape p w.sort) x.cv.name ihs 0 (readA B d traces fvs) =
          .ok x.kinds) :
    Select.Rows events d traces (cell r.cur 56) (cell r.cur 80) B (headerOf p w) w.gen w.read where
  counts := by
    intro q nu np large members nr na ns nc nmin nrt nt rp sort isProp rec sent
    have read := Header.header_read store.batch (base_check checked) h sent rfl
    simp only [hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at read
    obtain ⟨_, _, _, _, rfl, _, rfl, _, _, _, rfl, _⟩ := read
    refine ⟨block.numParams, ?_, ?_⟩
    · rw [← base.members_length]
      simpa [headerOf, shape, ConLeche.BlockShape.k] using congrArg List.length block.members
    · rw [← tables.classes_length]
      simpa [headerOf] using congrArg List.length rep.classes
  clsCtor := by
    intro i n slot nf sent
    obtain ⟨M, q, found, at_, same, _⟩ := rep.classCtor_read tables store.batch checked h sent
    exact ⟨q, by simp only [headerOf, List.getD_eq_getElem?_getD, found, Option.getD_some, at_], same⟩
  genCtor := by
    intro i n slot nf tyD tyN s sent
    obtain ⟨z, found, same, count, _, walked, _⟩ := rep.genCtor_read tables store.batch checked h sent
    obtain ⟨ihs, minor⟩ := minorSlot sent
    exact ⟨z, ihs, found, same, count, by rw [walked, ← names], same ▸ minor⟩
  kind := by
    intro i n f code t tele sent
    obtain ⟨z, found, at_⟩ := rep.kind_read tables store.batch checked h sent
    refine ⟨z, found, fun zero => ?_, fun one => ?_⟩
    · rw [at_, ite_eq_left zero]
    · rw [at_, ite_eq_right (by rw [one]; decide)]
  fields := fields

/-- The class lookup of `Select.Outside`. The openers of a class are not in
the tables. -/
theorem outsideCls (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checked : checkInventory key = true) (names : B.names = levelNames p.original.large)
    (h : Header.Row key params pvs traces events hdr j r)
    (tables : Recovers key params pvs traces events r T)
    (rep : Represents (Arrays.withLevels d traces) traces r H T p w)
    (openers : ∀ M ∈ w.classes, M.pfvs = w.params) {i ind lvls ds nPc nIdx member nCtors formerTy : F}
    (sent : Unit events 232 [cell r.cur 56, cell r.cur 80, i, ind, lvls, ds, nPc, nIdx, member, nCtors, formerTy]) :
    ∃ M, (headerOf p w).classes[i.val]? = some M ∧ M.ind = Select.name d ind ∧
      Select.readL B traces lvls = M.lvls ∧ readA B d traces ds = M.ds ∧ M.nPc = nPc.val ∧
      M.ctors.length = nCtors.val ∧ M.pfvs = (headerOf p w).pfvs := by
  obtain ⟨M, found, h1, h2, h3, h4, _, _, h7, _⟩ := rep.class_read tables store.batch checked h sent
  refine ⟨M, found, h1, ?_, ?_, h4, h7, openers M (List.mem_of_getElem? found)⟩
  · rw [h2, ← names]
    rfl
  · rw [h3, ← names]

/-- The array lookup of `Apart.Reads` and `Select.Outside`, without its
clause for the former holes: the parameters, the member names and the shifted
levels are those of the block. -/
theorem outsideArrays (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checked : checkInventory key = true) (take : ArrayOps.checkTake key = true)
    (concat : Judgment.Stuck.checkConcat key = true) (get : Arrays.checkGet key = true)
    (levels : Levels.checkAir key = true) (inventory : checkLevelParams key = true)
    (names : B.names = levelNames p.original.large)
    (h : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (block : Header.Represents (Arrays.withLevels d traces) traces r H p w)
    (rep : Represents (Arrays.withLevels d traces) traces r H T p w)
    {ps holes tHoles phs chs idLv shLv recLv elim ns recs apps : F}
    (sent : Unit events 223 [cell r.cur 56, cell r.cur 80, ps, holes, tHoles, phs, chs, idLv, shLv, recLv, elim, ns,
      recs, apps]) :
    readA B d traces ps = (headerOf p w).pfvs ∧ readA B d traces holes = w.holes ∧
      Replace.readNames B.names (Arrays.withLevels d traces) traces ns = (headerOf p w).shape.memberNames ∧
      Select.readL B traces shLv = (headerOf p w).shape.lps.map .param := by
  have base' := base_check checked
  have read := Header.header_arrays_read store.batch base' h sent rfl
  simp only [Header.hdrArrays, List.map_cons, List.map_nil, total, List.cons.injEq] at read
  obtain ⟨_, _, rfl, rfl, _, _, _, _, rfl, _, _, rfl, _⟩ := read
  have facts := Header.header_facts store h
  refine ⟨by rw [headerOf, rep.params, ← names], by rw [rep.holes, ← names], ?_, ?_⟩
  · -- The block array lists the formers in the order of the member table.
    have array : Arrays.readArray (Arrays.withLevels d traces) traces (cell r.cur 56) =
        (H.members.map fun x => d.slot x.slot).map fun i => .const i [] := by
      apply List.ext_getElem?
      intro t
      rcases Nat.lt_or_ge t H.members.length with lt | ge
      · have at_ := List.getElem?_eq_getElem lt
        rw [(Header.member_facts store base' get rfl h base at_).former, List.getElem?_map, List.getElem?_map, at_]
        rfl
      · rw [List.getElem?_eq_none (by rw [facts.block_length, ← base.members_length]; exact ge),
          List.getElem?_eq_none (by simpa using ge)]
    have indices : p.original.members.map (·.former.index) = H.members.map fun x => d.slot x.slot := by
      have same := congrArg (List.map (·.1)) block.members
      rw [List.map_map, List.map_map] at same
      exact same
    have constant : B.names.constant = indexNames.constant := rfl
    rw [Replace.readNames, array, ← indices]
    simp [headerOf, ConLeche.BlockShape.memberNames, shape, encodeConstant, Replace.entryName, constant,
      Function.comp_def]
  · have lps : (headerOf p w).shape.lps = formals p.original.numUniverses := by
      have size : p.original.members.length = (cell r.cur 99).val := by
        rw [← base.members_length]
        simpa using congrArg List.length block.members
      have pos := facts.members_pos
      cases members : p.original.members with
      | nil => rw [members] at size; simp at size; omega
      | cons m ms => simp [headerOf, ConLeche.BlockShape.lps, shape, members, encodeConstant]
    rw [Select.readL, (header_levels store checked take concat levels inventory h).shifted, lps, names,
      ← block.numUniverses, ← block.large]
    cases p.original.large <;>
      simp [levelRange, levelNames, indexNames, formals, level, Function.comp_def]

end VLean.K.Nested.HeaderRest
