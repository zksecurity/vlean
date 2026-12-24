import Proof.K.Nested.Classes.Pins

/-! The scan over the classes (`NpClassesStep`, bus 348) and the family's closing row
(`NpClasses`, bus 349), which gives the class fields of the relaxed certificate. -/

set_option autoImplicit false
namespace VLean.K.Nested.Classes
open Swirl Expressions Core Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (on eq need natural)
open Tables (blockNames)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness} {rows : ClassRows}
  {slotClass : Nat → Nat} {before : Context} {groups : List SourceGroup}

/-- The keys of a layout are those of its motive slots, in order. -/
private def slotKey : ConLeche.ClassSlot → Option ConLeche.ClassKey
  | .motive ck => some ck
  | .minor _ _ _ => none

private theorem classes_eq (read : ConLeche.ClassRead) :
    read.classes = read.slots.filterMap slotKey := by
  unfold ConLeche.ClassRead.classes
  congr 1
  funext x
  cases x <;> rfl

private theorem count_keys (slots : List ConLeche.ClassSlot) :
    (slots.filterMap slotKey).length = (slots.filter (fun x => !x.isMinor)).length := by
  induction slots with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | motive ck => exact congrArg (· + 1) ih
    | minor _ _ _ => exact ih

private theorem count_positions (slots : List ConLeche.ClassSlot) (n : Nat) (le : n ≤ slots.length) :
    (motivePositions slots n).length = ((slots.take n).filterMap slotKey).length := by
  induction n with
  | zero => simp [motivePositions]
  | succ n ih =>
    have inside : n < slots.length := le
    have before := ih (Nat.le_of_lt inside)
    rw [motivePositions] at before
    rw [motivePositions, List.range_succ, List.filter_append, List.length_append, before,
      List.take_add_one, List.filterMap_append, List.length_append, List.getElem?_eq_getElem inside]
    congr 1
    cases at_n : slots[n] <;> simp [List.getElem?_eq_getElem inside, at_n, slotKey,
      List.filterMap_cons]

/-- In a layout read by `ReadMeaning`, the motive slot of class `c` holds the key of index `c`. -/
theorem KeyAt.get {sort : ConLeche.Level} {env : ConLeche.Env} {read : ConLeche.ClassRead}
    {cls : Nat} {ck : ConLeche.ClassKey} (layout : ReadMeaning p sort env read slotClass)
    (at_c : KeyAt read.slots slotClass cls ck) : read.classes[cls]? = some ck := by
  obtain ⟨s, slot, rfl⟩ := at_c
  obtain ⟨inside, entry⟩ := List.getElem?_eq_some_iff.mp slot
  have split : read.slots.filterMap slotKey =
      (read.slots.take s).filterMap slotKey ++ (read.slots.drop s).filterMap slotKey := by
    rw [← List.filterMap_append, List.take_append_drop]
  rw [layout.2 s ck slot, ← count_keys, classes_eq, split, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.drop_eq_getElem_cons inside, entry]
  simp [slotKey]

/-- The four checks of one class. -/
structure ClassMeaning (roles : Roles) (src : Sources before groups) (p : PublicBlock)
    (w : RelaxedWitness) (rows : ClassRows) (slotClass : Nat → Nat) (cls : Nat) : Prop where
  scope : KeyMeaning p w slotClass cls
  major : MajorMeaning p w src.environment rows slotClass cls
  pins : PinsAt before.1 (formerBundle roles src p) (ConLeche.mkFEnv src.environment)
    p.original.numParams
    (rows.major p.original.large src.environment (shape p w.sort) w.params cls)
  ctors : CtorsMeaning rows src.environment (shape p w.sort) cls 0

/-- The lookups of the family outside it, at one certificate key. -/
structure Reads (events : List Event) (d : Decoders) (traces : List (Option Trace)) (b first : F)
    (roles : Roles) (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness)
    (rows : ClassRows) (slotClass : Nat → Nat) : Prop where
  header : HeaderReads events (Arrays.withLevels d traces) traces b first p w rows slotClass
  source : SourceReads events (Arrays.withLevels d traces) traces b first src.environment
  infers : Infer.Reads events d traces b first 1 (formerInfer roles src p)
  block : BlockArray (Arrays.withLevels d traces) traces b p

theorem npClassesStep_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (injective : Function.Injective d.slot) (openers : ∀ x ∈ w.params, x ≠ .bvar 0)
    (roles : Roles) (src : Sources before groups)
    (reads : Reads events d traces b first roles src p w rows slotClass) {cls : F}
    (sent : ((348, [b, first, cls]), (1 : F)) ∈ events) :
    ∀ i, cls.val ≤ i → i < rows.count → ClassMeaning roles src p w rows slotClass i := by
  induction rank : 2 ^ 28 - cls.val using Nat.strong_induction_on generalizing cls with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
      (checkedBus checked (bus := 348) (rows := [classesStepNil, classesStepStep]) (by simp [buses]))
      (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
    · have count : rows.count = (cell r.cur 87).val := (reads.header.counts
        (live.request (bus := 222) (message := header 65 72 75) (by decide))).2.2.2.2.2.2.1
      intro i le lt
      omega
    · have small := live.natBound (col := 72) (by decide)
      have next := valAddOne small
      have rest := ih _ (rank ▸ (by simp only [total, next]; omega)) (live.request (bus := 348)
        (message := [c 65, c 75, k 1 +ₑ c 72]) (by decide)) rfl
      have own : ClassMeaning roles src p w rows slotClass (cell r.cur 72).val :=
        ⟨npKeyOk_of_request store checked helpers openers reads.header (live.request (bus := 342)
            (message := [c 65, c 75, c 72]) (by decide)),
          npMajor_of_request store checked helpers injective openers reads.header reads.source
            reads.block (live.request (bus := 343)
              (message := [c 65, c 75, c 72]) (by decide)),
          npPins_of_request store checked helpers roles src reads.header reads.source reads.infers
            (live.request (bus := 345) (message := [c 65, c 75, c 72]) (by decide)),
          npClsCtors_of_request store rfl checked helpers w.sort reads.header reads.source (live.request (bus := 344)
            (message := [c 65, c 75, c 72, k 0]) (by decide))⟩
      simp only [total, next] at rest
      intro i le lt
      rcases Nat.eq_or_lt_of_le le with rfl | after
      · exact own
      · exact rest i after lt

/-- The class fields of the relaxed certificate, over the majors recorded in the entries. -/
structure ClassesMeaning (roles : Roles) (src : Sources before groups) (p : PublicBlock)
    (w : RelaxedWitness) (majors : List ConLeche.TargetMajor) : Prop where
  classRead : ConLeche.classRead (shape p w.sort).nP
    (ConLeche.classNPcOf (shape p w.sort) (ConLeche.mkFEnv src.environment)) (shape p w.sort).recs
      = some w.read
  classScopes : ∀ key ∈ w.read.classes, ((ConLeche.classKeyCanon w.params key).ds.all
    (fun x => x.bvarB == 0 && x.fvarB ≤ (shape p w.sort).nP)) = true
  classCount : w.read.classes.length = majors.length
  classes : ∀ (i : Nat) key M, w.read.classes[i]? = some key → majors[i]? = some M →
    MajorLiteral (ConLeche.mkFEnv src.environment) (shape p w.sort) w.params
      (ConLeche.classKeyCanon w.params key) M ∧
    PinsAt before.1 (formerBundle roles src p) (ConLeche.mkFEnv src.environment)
      (shape p w.sort).nP M
  memberClasses : (List.range (shape p w.sort).k).all
    (fun t => (majors.filter (·.member == some t)).length == 1) = true

/-- The majors recorded by the class entries, in order. -/
def ClassRows.majors (rows : ClassRows) (large : Bool) (env : ConLeche.Env)
    (sh : ConLeche.BlockShape) (params : List ConLeche.Expr) : List ConLeche.TargetMajor :=
  (List.range rows.count).map (rows.major large env sh params)

private theorem memberHits_majors (rows : ClassRows) (large : Bool) (env : ConLeche.Env)
    (sh : ConLeche.BlockShape) (params : List ConLeche.Expr) (t : Nat) :
    ((rows.majors large env sh params).filter (·.member == some t)).length =
      memberHits rows t 0 := by
  rw [ClassRows.majors, List.filter_map, List.length_map, memberHits, List.drop_zero]
  congr 2
  funext i
  simp only [Function.comp, ClassRows.major]
  cases rows.member i <;> simp

theorem npClasses_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (injective : Function.Injective d.slot) (openers : ∀ x ∈ w.params, x ≠ .bvar 0)
    (roles : Roles) (src : Sources before groups)
    (reads : Reads events d traces b first roles src p w rows slotClass)
    (sent : ((349, [b, first]), (1 : F)) ∈ events) :
    ClassesMeaning roles src p w
        (rows.majors p.original.large src.environment (shape p w.sort) w.params) ∧
      ∀ i < rows.count, CtorsMeaning rows src.environment (shape p w.sort) i 0 := by
  obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
    (checkedBus checked (bus := 349) (rows := [classesDone]) (by simp [buses])) (by decide) sent
  obtain rfl := List.mem_singleton.mp among
  change [_, _] = _ at message
  simp only [total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl⟩ := message
  
  have header := reads.header.counts
    (live.request (bus := 222) (message := header 65 72 75) (by decide))
  have slots : w.read.slots.length = (cell r.cur 102).val := header.2.2.2.2.2.1
  have count : rows.count = (cell r.cur 87).val := header.2.2.2.2.2.2.1
  have layout := npCRead_of_request store rfl checked helpers injective w.sort reads.header
    reads.source reads.block
    (live.request (bus := 340) (message := [c 65, c 72]) (by decide))
  have each := npClassesStep_of_request store checked helpers injective openers roles src reads
    (live.request (bus := 348) (message := [c 65, c 72, k 0]) (by decide))
  have motives := npMotPos_of_request store checked reads.header (live.request (bus := 351)
    (message := [c 65, c 72, c 102, c 127]) (by decide))
  have members := npMemScanAll_of_request store checked reads.header (live.request (bus := 350)
    (message := [c 65, c 72, k 0]) (by decide))
  have size := (Occur.array_length store live (start := 127) (by decide)).1
  rw [show cell r.cur 131 = cell r.cur 87 from
    live.column (col := 131) (rhs := c 87) (by decide), ← count] at size
  simp only [total] at each motives members
  rw [← slots] at motives
  have length : w.read.classes.length = rows.count := by
    rw [classes_eq, ← size, ← List.length_map (f := positionCode)]
    change _ = (positions _ _ _).length
    rw [motives, count_positions _ _ (Nat.le_refl _), List.take_length]
  refine ⟨⟨layout.1, ?_, ?_, ?_, ?_⟩, fun i lt => (each i (Nat.zero_le _) lt).ctors⟩
  · intro ck mem
    obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
    have inside := (List.getElem?_eq_some_iff.mp found).1
    obtain ⟨ck', at_i, scope⟩ := (each i (Nat.zero_le _) (length ▸ inside)).scope
    rw [at_i.get layout, Option.some.injEq] at found
    exact found ▸ scope
  · simp [ClassRows.majors, length]
  · intro i ck M found major
    have inside := (List.getElem?_eq_some_iff.mp found).1
    have one := each i (Nat.zero_le _) (length ▸ inside)
    obtain ⟨ck', at_i, literal, _⟩ := one.major
    rw [at_i.get layout, Option.some.injEq] at found
    rw [ClassRows.majors, List.getElem?_map, List.getElem?_range (length ▸ inside),
      Option.map_some, Option.some.injEq] at major
    subst found major
    exact ⟨literal, one.pins⟩
  · rw [List.all_eq_true]
    intro t mem
    rw [memberHits_majors, members t (Nat.zero_le _) (by
      simpa [ConLeche.BlockShape.k, shape] using List.mem_range.mp mem)]
    rfl

end VLean.K.Nested.Classes
