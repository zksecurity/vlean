import Proof.K.Nested.HeaderRest.Levels
import Proof.K.Nested.Tables.External
import Proof.K.Nested.Recursor.Reads
import Proof.K.Nested.Apart.LevelNames

/-! The tables as the header entries read by the other families.

`entriesUnique` gives `Tables.EntriesUnique` at every key without further
premises. The rest relates the tables to a certificate witness. `Represents`
states which fields of the witness the tables determine, and
`Tables.witness` builds a witness with these fields, so the statement has an
instance for every header row. -/

set_option autoImplicit false
noncomputable section
namespace VLean.K.Nested.HeaderRest
open Swirl Expressions Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open CoreSoundness (Names term level)
open Judgment.Application (Store)
open Header (hdr)
open Shift (readTerm readTerms)
open Typing (levelNames)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {j : Nat} {T : Tables} {H : Header.Tables} {p : PublicBlock} {w : RelaxedWitness}

/-! ## Unique entries -/

/-- Each header, projection table and body has one entry at its indices. -/
theorem entriesUnique (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (b first : F) : Tables.EntriesUnique events b first where
  header := by
    intro pre post pre' post' nt nt' len len' sent sent'
    obtain ⟨m, among, j, r, row, msg⟩ := Header.row_of_request batch (base_check checked)
      (members := Header.bus222) (by simp [Header.buses]) (by decide) sent
    simp only [Header.bus222, List.mem_singleton] at among
    subst among
    have at_ : cell r.cur 80 = first := by
      simp only [hdr, Header.member, List.map_cons, total, List.cons_append, List.cons.injEq] at msg
      exact msg.2.1
    have msg' := Header.header_read batch (base_check checked) row sent' at_.symm
    have both : pre ++ nt :: post = pre' ++ nt' :: post' :=
      (List.cons.inj (List.cons.inj (msg.symm.trans msg'.symm)).2).2
    have at11 := congrArg (fun l : List F => l[11]?) both
    simpa [List.getElem?_append_right, len, len'] using at11
  table := by
    intro tb member ctor nf member' ctor' nf' sent sent'
    have left := provides_of_request batch checked (members := bus236) (by simp [buses]) (by decide) sent
    have right := provides_of_request batch checked (members := bus236) (by simp [buses]) (by decide) sent'
    have eq := provides_unique batch checked (tab := 11) (by simp [tableRows]) left right rfl
    simpa only [List.cons.injEq, true_and, and_true] using eq
  body := by
    intro tb i body body' sent sent'
    have left := provides_of_request batch checked (members := bus237) (by simp [buses]) (by decide) sent
    have right := provides_of_request batch checked (members := bus237) (by simp [buses]) (by decide) sent'
    have eq := provides_unique batch checked (tab := 12) (by simp [tableRows]) left right rfl
    simpa only [List.cons.injEq, true_and, and_true] using eq

/-! ## Records -/

/-- The constant denoted by a slot. -/
abbrev name (d : Decoders) (slot : F) : ConLeche.Name := indexNames.constant (d.slot slot)

def readLv (N : Names) (d : Decoders) (us : F) : List ConLeche.Level := (d.readLevels us).map (level N)

/-- The con-leche slot of a slot entry. -/
def SlotData.slot (N : Names) (d : Decoders) (traces : List (Option Trace)) (x : SlotData) : ConLeche.ClassSlot :=
  if x.motive then .motive ⟨name d x.ind, readLv N d x.lvls, readTerms N d traces x.ds⟩
  else .minor x.cls.val (name d x.ctor) (x.ihs.map fun y => (y.field.val, y.cls.val))

/-- The member of the block with this code. Code 0 is a class outside. -/
def memberOf (code : F) : Option Nat := if code = 0 then none else some (code.val - 1)

/-- The field kind of an entry. Code 0 is an ordinary field and code 1 a
recursive one. The header rows do not restrict the code. -/
def KindData.field (x : KindData) : ConLeche.ClassField :=
  if x.code = 0 then .ordinary else .recursive x.target.val x.tele.val

/-- The fields of a class that its entry states. The class also has the
recorded normal forms and the prefix openers, which are not in the table. -/
def majorFields (M : ConLeche.TargetMajor) :
    ConLeche.Name × List ConLeche.Level × List ConLeche.Expr × Nat × Nat × Option Nat × List (ConLeche.Name × Nat) :=
  (M.ind, M.lvls, M.ds, M.nPc, M.nIdx, M.member, M.ctors.map fun q => (q.1.name, q.2))

def ClsData.fields (N : Names) (d : Decoders) (traces : List (Option Trace)) (x : ClsData) :
    ConLeche.Name × List ConLeche.Level × List ConLeche.Expr × Nat × Nat × Option Nat × List (ConLeche.Name × Nat) :=
  (name d x.ind, readLv N d x.lvls, readTerms N d traces x.ds, x.numParams.val, x.numIndices.val,
    memberOf x.member, x.ctors.map fun y => (name d y.slot, y.numFields.val))

def genFields (x : ConLeche.ClassCtor) :
    ConLeche.Name × Nat × List ConLeche.ClassField × ConLeche.Expr × ConLeche.Expr :=
  (x.cv.name, x.nF, x.kinds, x.tyD, x.tyN)

def GenCtorData.fields (N : Names) (d : Decoders) (traces : List (Option Trace)) (x : GenCtorData) :
    ConLeche.Name × Nat × List ConLeche.ClassField × ConLeche.Expr × ConLeche.Expr :=
  (name d x.slot, x.numFields.val, x.kinds.map (·.field), readTerm N d traces x.tyD, readTerm N d traces x.tyN)

/-- The lookups of the table entries, for the projection table family. -/
def Tables.tableRows (T : Tables) (d : Decoders) (traces : List (Option Trace)) : Tables.TableRows where
  count := T.tables.length
  member t := (T.tables[t]?.map (·.member.val)).getD 0
  ctor t := (T.tables[t]?.map fun x => d.slot x.ctor).getD 0
  fields t := (T.tables[t]?.map (·.bodies.length)).getD 0
  body t i := ((T.tables[t]?.bind (·.bodies[i]?)).map (readExpr d traces)).getD (.bvar 0)

/-- The witness has the contents of the header row and of its tables. -/
structure Represents (d : Decoders) (traces : List (Option Trace)) (r : Frame) (H : Header.Tables) (T : Tables)
    (p : PublicBlock) (w : RelaxedWitness) : Prop where
  params : w.params = readTerms (levelNames p.original.large) d traces (cell r.cur 139)
  holes : w.holes = readTerms (levelNames p.original.large) d traces (cell r.cur 83)
  sort : w.sort = level (levelNames p.original.large) (d.readLevel (cell r.cur 195))
  slots : w.read.slots = T.slots.map (·.slot (levelNames p.original.large) d traces)
  recCls : w.read.recCls = H.recs.map (·.cls.val)
  classes : w.classes.map majorFields = T.classes.map (·.fields (levelNames p.original.large) d traces)
  formers : w.gen.formerTys = T.classes.map fun x => readTerm (levelNames p.original.large) d traces x.formerTy
  ctors : w.gen.ctors.map (·.map genFields) =
    T.classes.map fun x => x.gens.map (·.fields (levelNames p.original.large) d traces)
  elim : w.gen.elim = level (levelNames p.original.large) (d.readLevel (cell r.cur 70))
  pre : w.gen.pre = readTerms (levelNames p.original.large) d traces (cell r.cur 153)
  gtys : w.gtys = H.recs.map fun x => encode (recursorFormals p.original) (readExpr d traces x.gty)
  gens : w.gens = H.recs.map fun x => x.rules.map fun y =>
    encode (recursorFormals p.original) (readExpr d traces y.gen)
  tables : w.tables = (T.tableRows d traces).tables p

/-! ## The witness of the tables -/

/-- A class entry as a con-leche class. The level names and the type of a
constructor constant are not in the header tables, so `decl` gives them. -/
def ClsData.major (N : Names) (d : Decoders) (traces : List (Option Trace))
    (decl : Nat → List ConLeche.Name × ConLeche.Expr) (openers : List ConLeche.Expr) (x : ClsData) :
    ConLeche.TargetMajor where
  ind := name d x.ind
  lvls := readLv N d x.lvls
  ds := readTerms N d traces x.ds
  nPc := x.numParams.val
  nIdx := x.numIndices.val
  ctors := x.ctors.map fun y => (⟨name d y.slot, (decl (d.slot y.slot)).1, (decl (d.slot y.slot)).2⟩, y.numFields.val)
  member := memberOf x.member
  pfvs := openers

def GenCtorData.ctor (N : Names) (d : Decoders) (traces : List (Option Trace))
    (decl : Nat → List ConLeche.Name × ConLeche.Expr) (x : GenCtorData) : ConLeche.ClassCtor where
  cv := ⟨name d x.slot, (decl (d.slot x.slot)).1, (decl (d.slot x.slot)).2⟩
  nF := x.numFields.val
  kinds := x.kinds.map (·.field)
  tyD := readTerm N d traces x.tyD
  tyN := readTerm N d traces x.tyN

/-- The witness with the contents of the tables. -/
def Tables.witness (T : Tables) (H : Header.Tables) (d : Decoders) (traces : List (Option Trace)) (r : Frame)
    (p : PublicBlock) (decl : Nat → List ConLeche.Name × ConLeche.Expr) : RelaxedWitness :=
  let N := levelNames p.original.large
  let openers := readTerms N d traces (cell r.cur 139)
  let slots := T.slots.map (·.slot N d traces)
  let classes := T.classes.map (·.major N d traces decl openers)
  { sort := level N (d.readLevel (cell r.cur 195))
    params := openers
    holes := readTerms N d traces (cell r.cur 83)
    read := ⟨slots, H.recs.map (·.cls.val)⟩
    classes
    gen :=
      { nP := (cell r.cur 121).val
        params := openers
        cls := classes
        formerTys := T.classes.map fun x => readTerm N d traces x.formerTy
        slots
        ctors := T.classes.map fun x => x.gens.map (·.ctor N d traces decl)
        elim := level N (d.readLevel (cell r.cur 70))
        pre := readTerms N d traces (cell r.cur 153) }
    tables := (T.tableRows d traces).tables p
    data := T.classes.map fun x => x.gens.map fun y => readTerm N d traces y.tyN
    gtys := H.recs.map fun x => encode (recursorFormals p.original) (readExpr d traces x.gty)
    gens := H.recs.map fun x => x.rules.map fun y => encode (recursorFormals p.original) (readExpr d traces y.gen) }

theorem witness_represents (d : Decoders) (traces : List (Option Trace)) (r : Frame) (H : Header.Tables)
    (T : Tables) (p : PublicBlock) (decl : Nat → List ConLeche.Name × ConLeche.Expr) :
    Represents d traces r H T p (T.witness H d traces r p decl) where
  params := rfl
  holes := rfl
  sort := rfl
  slots := rfl
  recCls := rfl
  classes := by
    simp [Tables.witness, majorFields, ClsData.fields, ClsData.major, Function.comp_def]
  formers := rfl
  ctors := by
    simp [Tables.witness, genFields, GenCtorData.fields, GenCtorData.ctor, Function.comp_def]
  elim := rfl
  pre := rfl
  gtys := rfl
  gens := rfl
  tables := rfl

private theorem map_at {α β γ : Type} {f : α → γ} {g : β → γ} {xs : List α} {ys : List β}
    (same : xs.map f = ys.map g) {i : Nat} {y : β} (at_ : ys[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ f x = g y := by
  have h := congrArg (fun l => l[i]?) same
  simp only [List.getElem?_map, at_, Option.map_some, Option.map_eq_some_iff] at h
  exact h

/-! ## The class entries -/

theorem memberCode_memberOf (code : F) : Recursor.memberCode (memberOf code) = code.val := by
  unfold memberOf
  split
  · next zero => rw [zero]; rfl
  · next nonzero =>
    have : code.val ≠ 0 := fun h => nonzero (Fin.ext h)
    simp only [Recursor.memberCode]
    omega

/-- A unit read of a class opens the class of the witness at its index. -/
theorem Represents.class_read (rep : Represents d traces r H T p w)
    (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {i ind lvls ds nPc nIdx member nCtors formerTy : F}
    (sent : ((232, [cell r.cur 56, cell r.cur 80, i, ind, lvls, ds, nPc, nIdx, member, nCtors, formerTy]),
      (1 : F)) ∈ events) :
    ∃ M, w.classes[i.val]? = some M ∧ M.ind = name d ind ∧
      M.lvls = readLv (levelNames p.original.large) d lvls ∧
      M.ds = readTerms (levelNames p.original.large) d traces ds ∧ M.nPc = nPc.val ∧ M.nIdx = nIdx.val ∧
      M.member = memberOf member ∧ M.ctors.length = nCtors.val ∧
      w.gen.formerTys[i.val]? = some (readTerm (levelNames p.original.large) d traces formerTy) := by
  obtain ⟨x, at_, rfl, rfl, rfl, rfl, rfl, rfl, count, rfl⟩ := tables.cls_read batch checked h sent
  obtain ⟨M, found, same⟩ := map_at rep.classes at_
  simp only [majorFields, ClsData.fields, Prod.mk.injEq] at same
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := same
  refine ⟨M, found, h1, h2, h3, h4, h5, h6, ?_, ?_⟩
  · simpa [count] using congrArg List.length h7
  · rw [rep.formers, List.getElem?_map, at_]
    rfl

/-- A unit read of a class constructor opens the constructor of the witness. -/
theorem Represents.classCtor_read (rep : Represents d traces r H T p w)
    (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {i n slot nF : F}
    (sent : ((233, [cell r.cur 56, cell r.cur 80, i, n, slot, nF]), (1 : F)) ∈ events) :
    ∃ M q, w.classes[i.val]? = some M ∧ M.ctors[n.val]? = some q ∧ q.1.name = name d slot ∧ q.2 = nF.val := by
  obtain ⟨x, y, at_, ctorAt, rfl, rfl⟩ := tables.clsCtor_read batch checked h sent
  obtain ⟨M, found, same⟩ := map_at rep.classes at_
  simp only [majorFields, ClsData.fields, Prod.mk.injEq] at same
  obtain ⟨q, at', eq⟩ := map_at same.2.2.2.2.2.2 ctorAt
  simp only [Prod.mk.injEq] at eq
  exact ⟨M, q, found, at', eq⟩

private theorem gens_at (rep : Represents d traces r H T p w) {i n : Nat} {x : ClsData} {y : GenCtorData}
    (at_ : T.classes[i]? = some x) (genAt : x.gens[n]? = some y) :
    ∃ z, (w.gen.ctors.getD i [])[n]? = some z ∧
      genFields z = y.fields (levelNames p.original.large) d traces := by
  obtain ⟨zs, found, same⟩ := map_at rep.ctors at_
  obtain ⟨z, at', eq⟩ := map_at same genAt
  exact ⟨z, by rw [List.getD_eq_getElem?_getD, found]; exact at', eq⟩

/-- A unit read of a generated constructor opens the generator's
constructor, and one of its field kinds the kind at that index. -/
theorem Represents.genCtor_read (rep : Represents d traces r H T p w)
    (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {i n slot nF tyD tyN s : F}
    (sent : ((234, [cell r.cur 56, cell r.cur 80, i, n, slot, nF, tyD, tyN, s]), (1 : F)) ∈ events) :
    ∃ z, (w.gen.ctors.getD i.val [])[n.val]? = some z ∧ z.cv.name = name d slot ∧ z.nF = nF.val ∧
      z.tyD = readTerm (levelNames p.original.large) d traces tyD ∧
      z.tyN = readTerm (levelNames p.original.large) d traces tyN ∧ z.kinds.length = z.nF := by
  obtain ⟨x, y, at_, genAt, rfl, rfl, rfl, rfl, rfl⟩ := tables.genCtor_read batch checked h sent
  obtain ⟨z, found, same⟩ := gens_at rep at_ genAt
  simp only [genFields, GenCtorData.fields, Prod.mk.injEq] at same
  obtain ⟨h1, h2, h3, h4, h5⟩ := same
  refine ⟨z, found, h1, h2, h4, h5, ?_⟩
  rw [h2, h3, List.length_map]
  exact (cls_facts batch checked h tables at_).kinds y (List.mem_of_getElem? genAt)

theorem Represents.kind_read (rep : Represents d traces r H T p w)
    (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {i n f code target tele : F}
    (sent : ((235, [cell r.cur 56, cell r.cur 80, i, n, f, code, target, tele]), (1 : F)) ∈ events) :
    ∃ z, (w.gen.ctors.getD i.val [])[n.val]? = some z ∧ z.kinds[f.val]? =
      some (if code = 0 then .ordinary else .recursive target.val tele.val) := by
  obtain ⟨x, y, q, at_, genAt, kindAt, rfl, rfl, rfl⟩ := tables.kind_read batch checked h sent
  obtain ⟨z, found, same⟩ := gens_at rep at_ genAt
  simp only [genFields, GenCtorData.fields, Prod.mk.injEq] at same
  refine ⟨z, found, ?_⟩
  rw [same.2.2.1, List.getElem?_map, kindAt]
  rfl

/-- A unit read of a slot opens the slot of the witness at its index. The
hypotheses of a minor premise are the entries of bus 231, by `ih_read`. -/
theorem Represents.slot_read (rep : Represents d traces r H T p w)
    (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {s motive ind lvls ds cls ctor nIhs : F}
    (sent : ((230, [cell r.cur 56, cell r.cur 80, s, motive, ind, lvls, ds, cls, ctor, nIhs]), (1 : F)) ∈ events) :
    (motive = 1 ∧ w.read.slots[s.val]? = some (.motive ⟨name d ind, readLv (levelNames p.original.large) d lvls,
      readTerms (levelNames p.original.large) d traces ds⟩)) ∨
    (motive = 0 ∧ ∃ ihs : List (Nat × Nat), ihs.length = nIhs.val ∧
      w.read.slots[s.val]? = some (.minor cls.val (name d ctor) ihs)) := by
  obtain ⟨x, at_, rfl, rfl, rfl, rfl, rfl, rfl, count⟩ := tables.slot_read batch checked h sent
  rw [rep.slots, List.getElem?_map, at_]
  cases kind : x.motive with
  | true => exact .inl ⟨by simp [SlotData.code, kind], by simp [SlotData.slot, kind]⟩
  | false =>
    exact .inr ⟨by simp [SlotData.code, kind], x.ihs.map fun y => (y.field.val, y.cls.val), by simpa using count,
      by simp only [Option.map_some, SlotData.slot, kind, Bool.false_eq_true, ite_false]⟩

theorem Represents.ih_read (rep : Represents d traces r H T p w)
    (tables : Recovers key params pvs traces events r T)
    (store : Store key params pvs heights traces events d) (checked : checkInventory key = true)
    (get : Arrays.checkGet key = true) (levels : Levels.checkAir key = true)
    (reader : d.readLevel = Levels.read traces)
    (h : Header.Row key params pvs traces events hdr j r) {s l field cls : F}
    (sent : ((231, [cell r.cur 56, cell r.cur 80, s, l, field, cls]), (1 : F)) ∈ events) :
    ∃ c C ihs, w.read.slots[s.val]? = some (.minor c C ihs) ∧ ihs[l.val]? = some (field.val, cls.val) := by
  obtain ⟨x, y, at_, ihAt, rfl, rfl⟩ := tables.ih_read store.batch checked h sent
  have facts := slot_facts store checked get levels reader h tables at_
  have minor : x.motive = false := by
    by_contra yes
    rw [Bool.not_eq_false] at yes
    rw [(facts.motive yes).2.2.2] at ihAt
    exact absurd ihAt (by simp)
  refine ⟨x.cls.val, name d x.ctor, x.ihs.map fun y => (y.field.val, y.cls.val), ?_, ?_⟩
  · rw [rep.slots, List.getElem?_map, at_]
    simp only [Option.map_some, SlotData.slot, minor, Bool.false_eq_true, ite_false]
  · simp [ihAt]

/-! ## The projection tables -/

/-- The projection table lookups of `Tables.TableReads`. The one premise says
that a constructor type of the block mentions only the universes of the
block: the header rows do not check it. -/
theorem tableReads (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checked : checkInventory key = true) (take : ArrayOps.checkTake key = true)
    (concat : Judgment.Stuck.checkConcat key = true) (get : Arrays.checkGet key = true)
    (level : Levels.checkAir key = true) (inventory : checkLevelParams key = true)
    (levelConcat : Nested.Levels.checkLConcat key = true) (subst : Substitution.checkSubst key = true)
    (substArray : Substitution.checkSubstArray key = true) (substExpr : Substitution.checkExpr key = true)
    (h : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (tables : Recovers key params pvs traces events r T)
    (rep : Header.Represents (Arrays.withLevels d traces) traces r H p w)
    (small : ∀ m ∈ p.original.members, ∀ x ∈ m.ctors, Core.exprLpb x.type ≤ p.original.numUniverses) :
    Tables.TableReads events (Arrays.withLevels d traces) traces (cell r.cur 56) (cell r.cur 80) p
      (T.tableRows (Arrays.withLevels d traces) traces) where
  counts := by
    intro q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec sent
    have read := Header.header_read store.batch (base_check checked) h sent rfl
    simp only [hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at read
    obtain ⟨_, _, _, _, _, _, size, _, _, _, _, _, _, count, _⟩ := read
    constructor
    · rw [size, ← base.members_length]
      simpa using congrArg List.length rep.members
    · rw [count]
      exact tables.tables_length
  constructorType := by
    intro i n slot nf ty typer m x sent memAt ctorAt
    obtain ⟨m', y, at_, ctorAt', _, _, _, typerEq⟩ := base.ctor_read store.batch (base_check checked) h sent
    obtain ⟨m₂, found, same⟩ := map_at rep.members at_
    rw [memAt] at found
    cases found
    simp only [Header.memberFields, Header.MemData.fields, Prod.mk.injEq] at same
    obtain ⟨x₂, found, fields⟩ := map_at same.2.2.2 ctorAt'
    rw [ctorAt] at found
    cases found
    simp only [Header.ctorFields, Header.CtorData.fields, Prod.mk.injEq] at fields
    have inst := (Header.ctor_facts store.batch (base_check checked) h base at_ ctorAt').instantiated
    have read := Substitution.npLInst_of_request store level get levelConcat subst substArray substExpr inst
    have shifted := (header_levels store checked take concat level inventory h).shifted
    rw [← typerEq]
    change term (levelNames p.original.large) id (readExpr (Arrays.withLevels d traces) traces y.typeR) = _
    refine (congrArg (term (levelNames p.original.large) id) read).trans ?_
    change term _ id (Substitution.substExpr _ (readExpr (Arrays.withLevels d traces) traces y.type)) = _
    rw [← fields.2.2]
    refine Typing.term_shifted ?_ (small m (List.mem_of_getElem? memAt) x (List.mem_of_getElem? ctorAt))
    rw [shifted, levelRange, rep.numUniverses, rep.large]
  entries := by
    intro tb member ctor nf sent
    obtain ⟨x, at_, rfl, rfl, count⟩ := tables.tbl_read store.batch checked h sent
    simp only [Tables.tableRows, at_, Option.map_some, Option.getD_some, count, and_self]
  bodies := by
    intro tb i body sent
    obtain ⟨x, at_, bodyAt⟩ := tables.body_read store.batch checked h sent
    simp only [Tables.tableRows, at_, Option.bind_some, bodyAt, Option.map_some, Option.getD_some]

/-! ## The recursor family -/

theorem levelNames_injective (large : Bool) : Function.Injective (levelNames large).levelParam := by
  intro i j same
  simp only [levelNames, indexNames, motiveName] at same
  cases large with
  | false => simpa using same
  | true =>
    simp only [Bool.true_and, beq_iff_eq, Bool.toNat_true] at same
    split at same <;> split at same <;> simp at same <;> omega

private theorem recursorFormals_param {n : Nat} (b : Block) (size : n = b.numUniverses + b.large.toNat) :
    (levelRange 0 n).map (level (levelNames b.large)) = (recursorFormals b).map .param := by
  subst size
  unfold recursorFormals formals levelRange
  cases b.large
  · simp [levelNames, indexNames, level, Function.comp_def]
  · simp [levelNames, indexNames, level, List.range_succ_eq_map, Function.comp_def]

/-- The header entries read by the recursor family, at the public block of
the tables and at any witness with the contents of the tables. -/
theorem entryReads (names : Nat → ConLeche.Name) (isK : Nat → Bool)
    (store : Store key params pvs heights traces events d) (checked : checkInventory key = true)
    (take : ArrayOps.checkTake key = true) (concat : Judgment.Stuck.checkConcat key = true)
    (get : Arrays.checkGet key = true) (checks : LevelChecks key) (inventory : checkLevelParams key = true)
    (reader : d.readLevels = Arrays.readLevels traces) (reader' : d.readLevel = Levels.read traces)
    (h : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (tables : Recovers key params pvs traces events r T)
    (rep : Represents d traces r H T (H.publicBlock d traces r names isK) w) :
    Recursor.EntryReads events d traces (cell r.cur 56) (cell r.cur 80) (H.publicBlock d traces r names isK) w := by
  have base' := base_check checked
  have block := Header.publicBlock_represents names isK store base' get reader h base rep.gtys
  have recs := Header.publicBlock_recursors names isK store base' get reader h base
  have members : (H.publicBlock d traces r names isK).original.members.length = (cell r.cur 99).val := by
    rw [← base.members_length]
    simpa using congrArg List.length block.members
  have classes : w.classes.length = T.classes.length := by simpa using congrArg List.length rep.classes
  exact {
    header := by
      intro q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec sent
      have read := Header.header_read store.batch base' h sent rfl
      simp only [hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at read
      obtain ⟨_, _, _, _, _, _, rfl, rfl, _, rfl, rfl, _, _, _, rfl, _, rfl, _⟩ := read
      refine ⟨members, by rw [recs, List.length_map, base.recs_length],
        by rw [rep.gtys, List.length_map, base.recs_length], by rw [rep.slots, List.length_map, tables.slots_length],
        classes.trans tables.classes_length, Header.publicBlock_recPrefix names isK store base' get reader h base, ?_⟩
      rw [isProp_iff store.batch checked checks h]
      change (ConLeche.Level.isEquiv w.sort .zero == some true) = true ↔ _
      rw [beq_iff_eq, rep.sort, reader']
      exact iff_of_eq (congrArg (· = some true)
        (Apart.isEquiv_names (levelNames_injective (H.publicBlock d traces r names isK).original.large) _ .zero).symm)
    recursors := by
      intro i id ni tgt nr ty cls gty sent
      obtain ⟨x, at_, _, rfl, target, count, rfl, rfl, _⟩ := base.rec_read store.batch base' h sent
      have facts := Header.rec_facts store base' get reader h base at_
      refine ⟨x.record d traces names, x.rules.map fun y =>
        encode (recursorFormals (H.publicBlock d traces r names isK).original) (readExpr d traces y.gen),
        by rw [recs, List.getElem?_map, at_]; rfl, rfl, rfl, by simp [Header.RecData.record, count], ?_,
        by rw [rep.recCls, List.getElem?_map, at_]; rfl, by rw [rep.gens, List.getElem?_map, at_]; rfl,
        by simp [count]⟩
      rw [members, ← target, facts.target]
    rules := by
      intro i n id nf rhs gen sent
      obtain ⟨x, y, at_, ruleAt, rfl, rfl, rfl, rfl⟩ := base.rule_read store.batch base' h sent
      exact ⟨x.record d traces names, y.record d traces, _, by rw [recs, List.getElem?_map, at_]; rfl,
        by simp only [Header.RecData.record, List.getElem?_map, ruleAt, Option.map_some], rfl, rfl, rfl,
        by rw [rep.gens, List.getElem?_map, at_]; rfl, by simp only [List.getElem?_map, ruleAt, Option.map_some]⟩
    classes := by
      intro i ind lvls ds npc ni member nc ty sent
      obtain ⟨M, found, _, h2, h3, _, h5, h6, h7, _⟩ := rep.class_read tables store.batch checked h sent
      exact ⟨M, found, h2, h3, h5, by rw [h6, memberCode_memberOf], h7⟩
    classCtors := rep.classCtor_read tables store.batch checked h
    genCtors := by
      intro i n id nf tyD tyN s sent
      obtain ⟨z, found, _, count, _⟩ := rep.genCtor_read tables store.batch checked h sent
      exact ⟨z, found, count⟩
    recLevels := by
      intro ps holes tHoles phs chs idLv shLv recLv elim names' recs' apps sent
      have read := Header.header_arrays_read store.batch base' h sent rfl
      simp only [Header.hdrArrays, List.map_cons, List.map_nil, total, List.cons.injEq] at read
      obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ := read
      rw [reader, (header_levels store checked take concat checks.levels inventory h).recursor]
      exact recursorFormals_param _ (by rw [block.numUniverses, block.large]) }

end VLean.K.Nested.HeaderRest
