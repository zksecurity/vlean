import Proof.K.Nested.Classes.Majors

/-! The constructors listed for a class (`NpClsCtors`, bus 344) and the count of the
classes of each member (`NpMemScan` and `NpMemScanAll`, buses 347 and 350). -/

set_option autoImplicit false
namespace VLean.K.Nested.Classes
open Swirl Expressions Core.Families.Nested
open Core.Families.Nested.PublicCheck
open CoreSoundness (term level declarationNames)
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (on eq need natural)
open Shift (readTerm readTerms)
open Tables (blockNames)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness} {rows : ClassRows}
  {slotClass : Nat → Nat}

/-- What a unit NpClsCtors request says: from constructor `j` on, the class's constructor
entries name the constructors of its major, with their field counts. -/
def CtorsMeaning (rows : ClassRows) (env : ConLeche.Env) (sh : ConLeche.BlockShape)
    (cls j : Nat) : Prop :=
  j ≤ rows.numCtors cls ∧ ∀ i, j ≤ i → i < rows.numCtors cls →
    ∃ cv, (rows.ctors env sh cls)[i]? = some (cv, (rows.ctor cls i).2) ∧
      cv.name = indexNames.constant (rows.ctor cls i).1

private theorem CtorsMeaning.step {env : ConLeche.Env} {sh : ConLeche.BlockShape} {cls j slot nf : Nat}
    {cv : ConLeche.ConstantVal} (entry : rows.ctor cls j = (slot, nf))
    (listed : (rows.ctors env sh cls)[j]? = some (cv, nf)) (name : cv.name = indexNames.constant slot)
    (rest : CtorsMeaning rows env sh cls (j + 1)) : CtorsMeaning rows env sh cls j := by
  refine ⟨by have := rest.1; omega, ?_⟩
  intro i le lt
  rcases Nat.eq_or_lt_of_le le with rfl | after
  · rw [entry]
    exact ⟨cv, listed, name⟩
  · exact rest.2 i after lt

/-- Every constructor of `targetCtorsOf` is the stored record of its own name. -/
private theorem targetCtors_get {env : ConLeche.Env} {I : ConLeche.Name} {np i nf : Nat}
    {ctors : List (ConLeche.ConstantVal × Nat)} {cv : ConLeche.ConstantVal}
    (container : ConLeche.targetCtorsOf (ConLeche.mkFEnv env) I = some (np, ctors))
    (hit : ctors[i]? = some (cv, nf)) :
    ∃ ci n, env.find? cv.name = some ci ∧ ConLeche.nestCtorEntry I ci = some (cv, n, nf) := by
  unfold ConLeche.targetCtorsOf ConLeche.nestContainer at container
  simp only [ConLeche.mkFEnv_find?_fun] at container
  split at container
  case h_2 => simp at container
  next caps _ =>
    generalize kept : caps.ctors.filterMap (fun n => (env.find? n).bind (ConLeche.nestCtorEntry I)) =
      cs at container
    have same : ctors = cs.map fun x => (x.1, x.2.2) := by
      cases cs <;> simp at container
      · simpa using container.2.symm
      · rw [← container.2]
        simp
    rw [same, List.getElem?_map, Option.map_eq_some_iff] at hit
    obtain ⟨⟨cv', n, nf'⟩, at_i, eq⟩ := hit
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    have mem := List.mem_of_getElem? at_i
    rw [← kept, List.mem_filterMap] at mem
    obtain ⟨name, _, read⟩ := mem
    obtain ⟨ci, found, entry⟩ := Option.bind_eq_some_iff.mp read
    refine ⟨ci, n, ?_, entry⟩
    have own : ci.name = cv'.name := by
      unfold ConLeche.nestCtorEntry at entry
      split at entry <;> try simp at entry
      split at entry <;> try simp at entry
      split at entry <;> try simp at entry
      rw [← entry.2.1]
      rfl
    rw [← own, FamilySoundness.NestedSourceEnv.find_name found]
    exact found

theorem npClsCtors_of_request (store : Store key params pvs heights traces events d)
    (reader : d.readLevels = Arrays.readLevels traces)
    (checked : checkInventory key = true) (helpers : HelperChecks key) {env : ConLeche.Env}
    (sort : ConLeche.Level) (reads : HeaderReads events d traces b first p w rows slotClass)
    (source : SourceReads events d traces b first env) {cls j : F}
    (sent : ((344, [b, first, cls, j]), (1 : F)) ∈ events) :
    CtorsMeaning rows env (shape p sort) cls.val j.val := by
  induction rank : 2 ^ 28 - j.val using Nat.strong_induction_on generalizing j with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
      (checkedBus checked (bus := 344) (rows := [clsctorsNil, clsctorsMember, clsctorsOutside])
        (by simp [buses])) (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      change [_, _, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
    · obtain ⟨_, _, _, _, _, _, nc⟩ := reads.classes (live.request (bus := 232)
        (message := [c 65, c 82, c 72, c 94, c 118, c 75, c 133, c 130, c 124,
          c 127, c 85]) (by decide))
      simp only [total] at nc
      exact ⟨nc.ge, fun i le lt => by omega⟩
    · have next := valAddOne (live.natBound (col := 136) (by decide))
      have further := live.request (bus := 344)
        (message := [c 65, c 100, c 72, k 1 +ₑ c 136]) (by decide)
      have entry := reads.ctors (live.request (bus := 233)
        (message := [c 65, c 100, c 72, c 136, c 157, c 154]) (by decide))
      obtain ⟨m, ctor, atMember, atCtor, slot, fields⟩ := reads.constructors (live.request (bus := 227)
        (message := [c 65, c 100, c 181, c 136, c 157, c 154, c 75, c 84]) (by decide))
      obtain ⟨_, _, _, _, _, member, _⟩ := reads.classes (live.request (bus := 232)
        (message := [c 65, c 100, c 72, c 112, c 139, c 93, c 151, c 148, k 1 +ₑ c 181,
          c 145, c 103]) (by decide))
      simp only [total] at further entry atMember atCtor slot fields member
      rw [valAddOne (live.natBound (col := 181) (by decide))] at member
      have listed : (rows.ctors env (shape p sort) (cell r.cur 72).val)[(cell r.cur 136).val]? =
          some (encodeConstant (formals p.original.numUniverses) ctor.toConstant,
            (cell r.cur 154).val) := by
        simp only [ClassRows.ctors, member, Tables.shape_members, List.getElem?_map, atMember,
          Option.map_some, Option.getD_some, Tables.memberShape, atCtor, fields]
      have small := live.natBound (col := 136) (by decide)
      have rest := ih _ (rank ▸ (by simp only [total, next]; omega)) further rfl
      simp only [total, next] at rest
      exact rest.step entry listed (by rw [← slot]; rfl)
    · have next := valAddOne (live.natBound (col := 128) (by decide))
      have further := live.request (bus := 344)
        (message := [c 65, c 92, c 72, k 1 +ₑ c 128]) (by decide)
      have entry := reads.ctors (live.request (bus := 233)
        (message := [c 65, c 92, c 72, c 128, c 149, c 146]) (by decide))
      obtain ⟨ctors, container, names⟩ := source.container (live.request (bus := 286)
        (message := [c 65, c 92, c 104, c 143, c 75]) (by decide))
      have found := Occur.getTermAt store helpers.infer.get indexNames
        (live.request (bus := 8) (message := [c 75, c 128, c 173]) (by decide))
      have named := const_row store reader indexNames live (start := 173) (by decide) (by decide)
      rw [show cell r.cur 175 = cell r.cur 149 from
        live.column (col := 175) (rhs := c 149) (by decide)] at named
      obtain ⟨ci, cv, stored, kept⟩ := source.ctorEntry (live.request (bus := 284)
        (message := [c 65, c 92, c 104, c 149, k 1, c 89, c 146]) (by decide))
      obtain ⟨ind, _, _, _, _, member, _⟩ := reads.classes (live.request (bus := 232)
        (message := [c 65, c 92, c 72, c 104, c 131, c 82, c 143, c 140, k 0,
          c 137, c 95]) (by decide))
      simp only [total] at further entry container names found stored kept ind member
      rw [names, named, List.getElem?_map, Option.map_eq_some_iff] at found
      obtain ⟨⟨cv', nf'⟩, hit, same⟩ := found
      simp only [ConLeche.Expr.const.injEq] at same
      obtain ⟨ci', n, stored', kept'⟩ := targetCtors_get container hit
      rw [same.1, stored, Option.some.injEq] at stored'
      subst stored'
      rw [kept] at kept'
      simp only [Option.some.injEq, Prod.mk.injEq] at kept'
      obtain ⟨rfl, _, rfl⟩ := kept'
      have listed : (rows.ctors env (shape p sort) (cell r.cur 72).val)[(cell r.cur 128).val]? =
          some (cv, (cell r.cur 146).val) := by
        simp only [ClassRows.ctors, member, show (0 : F).val = 0 from rfl, ind, container,
          Option.map_some, Option.getD_some, hit]
      have small := live.natBound (col := 128) (by decide)
      have rest := ih _ (rank ▸ (by simp only [total, next]; omega)) further rfl
      simp only [total, next] at rest
      exact rest.step entry listed same.1

/-- The number of classes from `start` on whose entry gives member `t`. -/
def memberHits (rows : ClassRows) (t start : Nat) : Nat :=
  (((List.range rows.count).drop start).filter fun i => rows.member i == t + 1).length

theorem npMemScan_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true)
    (reads : HeaderReads events d traces b first p w rows slotClass) {t cls hits : F}
    (sent : ((347, [b, first, t, cls, hits]), (1 : F)) ∈ events) :
    cls.val ≤ rows.count ∧ hits.val = memberHits rows t.val cls.val := by
  induction rank : 2 ^ 28 - cls.val using Nat.strong_induction_on generalizing cls hits with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
      (checkedBus checked (bus := 347) (rows := [memscanNil, memscanHit, memscanMiss])
        (by simp [buses])) (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
    · have count : rows.count = (cell r.cur 87).val := (reads.counts
        (live.request (bus := 222) (message := header 65 72 75) (by decide))).2.2.2.2.2.2.1
      refine ⟨count.ge, ?_⟩
      rw [memberHits, ← count, List.drop_eq_nil_of_le (by simp)]
      rfl
    · have small := live.natBound (col := 72) (by decide)
      have next := valAddOne small
      obtain ⟨le, tail⟩ := ih _ (rank ▸ (by simp only [total, next]; omega)) (live.request (bus := 347)
        (message := [c 65, c 82, c 136, k 1 +ₑ c 72, c 94]) (by decide)) rfl
      obtain ⟨_, _, _, _, _, member, _⟩ := reads.classes (live.request (bus := 232)
        (message := [c 65, c 82, c 72, c 97, c 121, c 75, c 133, c 130, k 1 +ₑ c 136,
          c 127, c 85]) (by decide))
      simp only [total, next] at le tail member
      rw [valAddOne (live.natBound (col := 136) (by decide))] at member
      refine ⟨by omega, ?_⟩
      rw [valAddOne (live.natBound (col := 94) (by decide)), tail, memberHits, memberHits,
        List.drop_eq_getElem_cons (i := (cell r.cur 72).val) (by simpa using le), List.getElem_range,
        List.filter_cons, member]
      simp
    · have small := live.natBound (col := 34) (by decide)
      have next := valAddOne small
      obtain ⟨le, tail⟩ := ih _ (rank ▸ (by simp only [total, next]; omega)) (live.request (bus := 347)
        (message := [c 27, c 44, c 101, k 1 +ₑ c 34, c 56]) (by decide)) rfl
      obtain ⟨_, _, _, _, _, member, _⟩ := reads.classes (live.request (bus := 232)
        (message := [c 27, c 44, c 34, c 59, c 83, c 37, c 98, c 95, c 89,
          c 92, c 47]) (by decide))
      have differ := nonzero_row live (value := (k (-1) +ₑ c 89) +ₑ (c 101 *ₑ k (-1)))
        (flag := 104) (inverse := 105) (by decide) (by decide)
      simp only [total, next] at le tail member
      have other : ¬ rows.member (cell r.cur 34).val = (cell r.cur 101).val + 1 := by
        rw [member, ← valAddOne (live.natBound (col := 101) (by decide))]
        intro same
        apply differ
        simp only [total, Fin.ext same]
        grind
      refine ⟨by omega, ?_⟩
      rw [tail, memberHits, memberHits, List.drop_eq_getElem_cons (i := (cell r.cur 34).val)
        (by simpa using le), List.getElem_range, List.filter_cons]
      simp [other]

/-- A unit NpMemScanAll request says that every member from `t` on has exactly one class. -/
theorem npMemScanAll_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true)
    (reads : HeaderReads events d traces b first p w rows slotClass) {t : F}
    (sent : ((350, [b, first, t]), (1 : F)) ∈ events) :
    ∀ i, t.val ≤ i → i < p.original.members.length → memberHits rows i 0 = 1 := by
  induction rank : 2 ^ 28 - t.val using Nat.strong_induction_on generalizing t with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
      (checkedBus checked (bus := 350) (rows := [memscanallNil, memscanallStep]) (by simp [buses]))
      (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
    · have count : p.original.members.length = (cell r.cur 78).val := (reads.counts
        (live.request (bus := 222) (message := header 65 72 75) (by decide))).2.1
      intro i le lt
      omega
    · have small := live.natBound (col := 75) (by decide)
      have next := valAddOne small
      have rest := ih _ (rank ▸ (by simp only [total, next]; omega)) (live.request (bus := 350)
        (message := [c 65, c 72, k 1 +ₑ c 75]) (by decide)) rfl
      have own := (npMemScan_of_request store checked reads (live.request (bus := 347)
        (message := [c 65, c 72, c 75, k 0, k 1]) (by decide))).2
      simp only [total, next] at rest own
      intro i le lt
      rcases Nat.eq_or_lt_of_le le with rfl | after
      · exact own.symm
      · exact rest i after lt

end VLean.K.Nested.Classes
