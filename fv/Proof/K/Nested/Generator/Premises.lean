import Proof.K.Nested.Generator.Helpers

/-! The tables of one certificate and the meaning of the entries the generator
rules read. `Cert` collects the con-leche data which the header family's rows
encode at a key `(block, first)`: the source view, the block, the class
reading, the classes, their former types, their constructors, the prefix
binders and the generated recursor constants. `Cert.gen` is the generator input
assembled from them. The equations of `prefixBinders`, `classGenRecTy`,
`classGenRule` and `pubGenWithData` are not part of these data.

`Reads` states what a unit lookup on each bus outside the family says about the
tables: `BlockReads` for the block's entries, which the header rows determine
(`Generator.Block`), and `ClassReads` for the class tables and the source view. None
of their fields mentions one of the generator buses 352 to 373. -/

set_option autoImplicit false
namespace VLean.K.Nested.Generator
open Swirl Expressions Core
open Core.Families.Nested.PublicCheck
open CoreSoundness
open Judgment.Application (Store)
open Judgment.Normal (Active)
open LevelNorm (Member Split on eq need natural)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

structure Cert where
  view : ConLeche.Env
  shape : ConLeche.BlockShape
  read : ConLeche.ClassRead
  params : List ConLeche.Expr
  classes : List ConLeche.TargetMajor
  formerTys : List ConLeche.Expr
  ctors : List (List ConLeche.ClassCtor)
  pre : List ConLeche.Expr
  recs : List ConLeche.ConstantVal

/-- The generator input which the tables record. -/
def Cert.gen (C : Cert) : ConLeche.ClassGen :=
  ⟨C.shape.nP, C.params, C.classes, C.formerTys, C.read.slots, C.ctors,
    ConLeche.structElimLevel C.shape.elim C.shape.large, C.pre⟩

/-- The names of the certificate's common level representation. -/
def Cert.names (C : Cert) : Names := Tables.blockNames C.shape.large

noncomputable abbrev readE (C : Cert) (d : Decoders) (traces : List (Option Trace)) :=
  readTerm C.names (Arrays.withLevels d traces) traces

noncomputable abbrev readA (C : Cert) (d : Decoders) (traces : List (Option Trace)) :=
  readTerms C.names (Arrays.withLevels d traces) traces

noncomputable abbrev readU (C : Cert) (traces : List (Option Trace)) (us : F) : List ConLeche.Level :=
  (Arrays.readLevels traces us).map (level C.names)

/-- The name of a slot. -/
def nameOf (d : Decoders) (slot : F) : ConLeche.Name := indexNames.constant (d.slot slot)

def isMotive : ConLeche.ClassSlot → Bool
  | .motive _ => true
  | .minor .. => false

/-- The positions below `s` of the motives. -/
def motives (slots : List ConLeche.ClassSlot) (s : Nat) : List Nat :=
  (List.range s).filter fun i => (slots[i]?.map isMotive).getD false

/-- A field kind and its three codes. -/
def KindCode (x : ConLeche.ClassField) (code t tele : F) : Prop :=
  (code = 0 → x = .ordinary) ∧ (code = 1 → x = .recursive t.val tele.val)

/-- The constructor `j` of class `i` in the tables. -/
def Cert.ctor (C : Cert) (i j : Nat) : Option ConLeche.ClassCtor :=
  (C.ctors[i]?).bind (·[j]?)

/-- The entries of the block: its names, sizes, members, constructors and recursors. -/
structure BlockReads (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (C : Cert) : Prop where
  /-- The key array lists the members. -/
  members : Occur.readNames C.names (Arrays.withLevels d traces) traces block = C.shape.memberNames
  /-- `NpHdr`, bus 222: the parameter and member counts. -/
  blockHeader : ∀ {q nu nP large m nRecs nAux nSlots nCls nMinors nRules nTbls recPrefix sort isProp
      recursive : F},
    Unit events 222 [block, first, q, nu, nP, large, m, nRecs, nAux, nSlots, nCls, nMinors, nRules,
      nTbls, recPrefix, sort, isProp, recursive] →
    nP.val = C.shape.nP ∧ m.val = C.shape.k
  /-- `NpMem`, bus 226. -/
  member : ∀ {t slot nIdx nCtors type typeR : F},
    Unit events 226 [block, first, t, slot, nIdx, nCtors, type, typeR] →
    ∃ m, C.shape.members[t.val]? = some m ∧ m.cvT.type = readE C d traces typeR
  /-- `NpCtorE`, bus 227. -/
  memberCtor : ∀ {t j slot nF type typeR : F},
    Unit events 227 [block, first, t, j, slot, nF, type, typeR] →
    ∃ m cv, C.shape.members[t.val]? = some m ∧ m.ctors[j.val]? = some (cv, nF.val) ∧
      cv.type = readE C d traces typeR
  /-- `NpRecE`, bus 228. -/
  recursor : ∀ {r slot nIdx tgt nRules type cls gty : F},
    Unit events 228 [block, first, r, slot, nIdx, tgt, nRules, type, cls, gty] →
    ∃ cv, C.recs[r.val]? = some cv ∧ cv.name = nameOf d slot ∧ C.read.recCls[r.val]? = some cls.val

/-- The entries of the class reading and of the generator's own tables, and the source
view. -/
structure ClassReads (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (C : Cert) : Prop where
  /-- `NpHdr`, bus 222: the slot and class counts. -/
  classHeader : ∀ {q nu nP large m nRecs nAux nSlots nCls nMinors nRules nTbls recPrefix sort isProp
      recursive : F},
    Unit events 222 [block, first, q, nu, nP, large, m, nRecs, nAux, nSlots, nCls, nMinors, nRules,
      nTbls, recPrefix, sort, isProp, recursive] →
    nSlots.val = C.read.slots.length ∧ nCls.val = C.classes.length ∧
      C.formerTys.length = C.classes.length ∧ C.ctors.length = C.classes.length
  /-- `NpHdrA`, bus 223. -/
  arrays : ∀ {ps holes tHoles phs chs idLv shLv recLv elim names recs apps : F},
    Unit events 223 [block, first, ps, holes, tHoles, phs, chs, idLv, shLv, recLv, elim, names,
      recs, apps] →
    readA C d traces ps = C.params ∧
      level C.names (Levels.read traces elim) = C.gen.elim
  /-- `NpGenHdr`, bus 224: the prefix binders and the opened prefix variables. -/
  prefix_ : ∀ {pre pvars : F}, Unit events 224 [block, first, pre, pvars] →
    readA C d traces pre = C.pre ∧ C.pre.length = C.shape.nP + C.read.slots.length ∧
      C.params.length = C.shape.nP ∧
      readA C d traces pvars = C.params ++ (List.range C.read.slots.length).map C.gen.slotVar
  /-- `NpSlot`, bus 230, at a motive. -/
  motive : ∀ {s ind lvls ds cls ctor nIhs : F},
    Unit events 230 [block, first, s, 1, ind, lvls, ds, cls, ctor, nIhs] →
    ∃ key, C.read.slots[s.val]? = some (.motive key)
  /-- `NpSlot`, bus 230, at a minor premise. -/
  minor : ∀ {s ind lvls ds cls ctor nIhs : F},
    Unit events 230 [block, first, s, 0, ind, lvls, ds, cls, ctor, nIhs] →
    ∃ ihs, C.read.slots[s.val]? = some (.minor cls.val (nameOf d ctor) ihs) ∧ ihs.length = nIhs.val
  /-- `NpIh`, bus 231. -/
  hypothesis : ∀ {s l field cls : F}, Unit events 231 [block, first, s, l, field, cls] →
    ∃ i ctor ihs, C.read.slots[s.val]? = some (.minor i ctor ihs) ∧
      ihs[l.val]? = some (field.val, cls.val)
  /-- `NpCls`, bus 232. The member code is zero at an outside class. -/
  cls : ∀ {i ind lvls ds nPc nIdx mem nCtors formerTy : F},
    Unit events 232 [block, first, i, ind, lvls, ds, nPc, nIdx, mem, nCtors, formerTy] →
    ∃ M xs, C.classes[i.val]? = some M ∧ M.ind = nameOf d ind ∧ M.lvls = readU C traces lvls ∧
      M.ds = readA C d traces ds ∧ M.nPc = nPc.val ∧ M.nIdx = nIdx.val ∧
      M.ctors.length = nCtors.val ∧ (mem = 0 → M.member = none) ∧
      (∀ t : F, t.val < 2 ^ 28 → mem = 1 + t → M.member = some t.val) ∧
      C.formerTys[i.val]? = some (readE C d traces formerTy) ∧
      C.ctors[i.val]? = some xs ∧ xs.length = nCtors.val
  /-- `NpGenCtor`, bus 234. -/
  genCtor : ∀ {i j slot nF tyD tyN s : F},
    Unit events 234 [block, first, i, j, slot, nF, tyD, tyN, s] →
    ∃ M x, C.classes[i.val]? = some M ∧ C.ctor i.val j.val = some x ∧
      M.ctors[j.val]? = some (x.cv, x.nF) ∧ x.cv.name = nameOf d slot ∧ x.nF = nF.val ∧
      x.kinds.length = nF.val ∧ x.tyD = readE C d traces tyD ∧ x.tyN = readE C d traces tyN
  /-- `NpKind`, bus 235. -/
  kind : ∀ {i j l code t tele : F}, Unit events 235 [block, first, i, j, l, code, t, tele] →
    ∃ x y, C.ctor i.val j.val = some x ∧ x.kinds[l.val]? = some y ∧ KindCode y code t tele
  /-- `NpViewInd` at the source view, bus 241. -/
  viewInd : ∀ {slot arity type np nIdx all ctors : F},
    Unit events 241 [block, first, 0, slot, arity, type, np, nIdx, all, ctors] →
    ∃ cv caps, C.view.find? (nameOf d slot) = some (.indInfo cv caps) ∧
      cv.levelParams = formals arity.val ∧
      cv.type = encode (formals arity.val) (Substitution.readTerm d traces type) ∧
      exprLpb (Substitution.readTerm d traces type) ≤ arity.val
  /-- `NpViewCtor` at the source view, bus 242. -/
  viewCtor : ∀ {slot arity type np nF parent : F},
    Unit events 242 [block, first, 0, slot, arity, type, np, nF, parent] →
    ∃ cv, C.view.find? (nameOf d slot) = some (.ctorInfo cv np.val nF.val (nameOf d parent)) ∧
      cv.levelParams = formals arity.val ∧
      cv.type = encode (formals arity.val) (Substitution.readTerm d traces type) ∧
      exprLpb (Substitution.readTerm d traces type) ≤ arity.val
  /-- `NpClasses`, bus 349: the classes are the majors of the class reading. -/
  classes : Unit events 349 [block, first] →
    pubMajors (ConLeche.mkFEnv C.view) C.shape C.params C.read = some C.classes
  /-- `NpMotPos`, bus 351. -/
  motivePositions : ∀ {s mp : F}, Unit events 351 [block, first, s, mp] →
    readA C d traces mp = (motives C.read.slots s.val).map .bvar

structure Reads (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (C : Cert) : Prop extends BlockReads events d traces block first C,
    ClassReads events d traces block first C

/-- The counts of `NpHdr`, bus 222. -/
theorem Reads.header {events : List Event} {d : Decoders} {traces : List (Option Trace)}
    {block first : F} {C : Cert} (R : Reads events d traces block first C)
    {q nu nP large m nRecs nAux nSlots nCls nMinors nRules nTbls recPrefix sort isProp recursive : F}
    (sent : Unit events 222 [block, first, q, nu, nP, large, m, nRecs, nAux, nSlots, nCls, nMinors,
      nRules, nTbls, recPrefix, sort, isProp, recursive]) :
    nP.val = C.shape.nP ∧ m.val = C.shape.k ∧ nSlots.val = C.read.slots.length ∧
      nCls.val = C.classes.length ∧ C.formerTys.length = C.classes.length ∧
      C.ctors.length = C.classes.length :=
  ⟨(R.blockHeader sent).1, (R.blockHeader sent).2, R.classHeader sent⟩

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {block first : F} {C : Cert} {m : Member} {r : Frame}

local notation "v" => cell r.cur

/-! ## Arithmetic of the checked naturals -/

theorem val_succ {i : F} (small : i.val < 2 ^ 28) : (1 + i).val = i.val + 1 := by
  rw [Fin.val_add]
  change (1 + i.val) % 2013265921 = _
  omega

theorem val_add {x y : F} (hx : x.val < 2 ^ 28) (hy : y.val < 2 ^ 28) : (x + y).val = x.val + y.val := by
  rw [Fin.val_add]
  omega

theorem val_add₃ {x y z : F} (hx : x.val < 2 ^ 28) (hy : y.val < 2 ^ 28) (hz : z.val < 2 ^ 28) :
    (x + y + z).val = x.val + y.val + z.val := by
  rw [Fin.val_add, val_add hx hy]
  omega

/-- A checked difference `y - x`. -/
theorem le_of_split (h : Active params events m r) {value : Swirl.Expr} {lo : Nat} {x y : F}
    (small : x.val < 2 ^ 28) (split : (⟨c m.selector, value, lo, lo + 1⟩ : Split) ∈ m.splits)
    (same : total params r value = y - x) : x.val ≤ y.val :=
  le28 small (h.bound split h.live) same

/-- The two polynomials of `is_zero` and a zero indicator exclude zero. -/
theorem nonzero (h : Active params events m r) {value : Swirl.Expr} {bit : Nat}
    (test : on m.selector (.sub (.mul value (c (bit+1))) (.add (k 1) (.mul (c bit) (k (-1))))) ∈ m.zeros)
    (off : on m.selector (c bit) ∈ m.zeros) : total params r value ≠ 0 := by
  intro same
  have p := h.poly test
  have q := h.poly off
  simp only [total] at p q
  rw [same, q] at p
  grind

/-! ## Records -/

theorem array_nil (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (h : Active params events m r) {start : Nat} (record : Apps.arrayRecord m.selector start ∈ m.reads)
    (tag : on m.selector (c (start+1)) ∈ m.zeros) : readA C d traces (v start) = [] := by
  rw [readA, readTerms, View.array_nil store h record tag, List.map_nil]

theorem array_snoc (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (h : Active params events m r) {start prior entry : Nat}
    (record : Apps.arrayRecord m.selector start ∈ m.reads)
    (tag : eq m.selector (start+1) (k 1) ∈ m.zeros) (pre : eq m.selector (start+2) (c prior) ∈ m.zeros)
    (last : eq m.selector (start+3) (c entry) ∈ m.zeros) :
    readA C d traces (v start) = readA C d traces (v prior) ++ [readE C d traces (v entry)] := by
  rw [readA, readTerms, View.array_snoc store h record tag pre last, List.map_append]
  rfl

theorem array_length (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (h : Active params events m r) {start : Nat} (record : Apps.arrayRecord m.selector start ∈ m.reads) :
    (readA C d traces (v start)).length = (v (start+4)).val ∧ (v (start+4)).val < 2 ^ 28 := by
  have len := Occur.array_length store h record
  exact ⟨by simpa only [readA, readTerms, List.length_map] using len.1, len.2⟩

theorem levels_length (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (h : Active params events m r) {start : Nat} (record : LevelNorm.array m.selector start ∈ m.reads) :
    (Arrays.readLevels traces (v start)).length = (v (start+4)).val := by
  have view := Infer.levelView store h record
  rw [Arrays.readLevels, List.length_map, view.length]

theorem const_at (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (h : Active params events m r) {start slot us : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads) (tag : eq m.selector (start+1) (k 3) ∈ m.zeros)
    (name : eq m.selector (start+2) (c slot) ∈ m.zeros) (levels : eq m.selector (start+3) (c us) ∈ m.zeros) :
    readE C d traces (v start) = .const (nameOf d (v slot)) (readU C traces (v us)) := by
  obtain ⟨row, decoded, ht, hx, hy, _⟩ := Apps.expr_at store h record
  simp only [readE, readTerm, decoded, construct, ht, hx, hy, h.column tag, h.column name,
    h.column levels, total]
  rfl

theorem bvar_at (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (h : Active params events m r) {start index : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads) (tag : on m.selector (c (start+1)) ∈ m.zeros)
    (idx : eq m.selector (start+2) (c index) ∈ m.zeros) :
    readE C d traces (v start) = .bvar (v index).val := by
  obtain ⟨row, decoded, ht, hx, _, _⟩ := Apps.expr_at store h record
  have zero := h.poly tag
  simp only [total] at zero
  simp only [readE, readTerm, decoded, construct, ht, hx, zero, h.column idx, total]
  rfl

/-- The rule data of a prefix variable: `v`, its sort `s` and the level zero. -/
theorem slotVar_at (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (h : Active params events m r) {var sort lv nP s : Nat}
    (record : Apps.exprRecord m.selector var ∈ m.reads) (tag : eq m.selector (var+1) (k 1) ∈ m.zeros)
    (idx : eq m.selector (var+2) (.add (c nP) (c s)) ∈ m.zeros) (ty : eq m.selector (var+3) (c sort) ∈ m.zeros)
    (sortRecord : Apps.exprRecord m.selector sort ∈ m.reads) (sortTag : eq m.selector (sort+1) (k 2) ∈ m.zeros)
    (sortLevel : eq m.selector (sort+2) (c lv) ∈ m.zeros)
    (levelRecord : LevelNorm.level m.selector lv ∈ m.reads) (zero : on m.selector (c (lv+1)) ∈ m.zeros)
    (small : (v nP).val < 2 ^ 28) (small' : (v s).val < 2 ^ 28) (count : (v nP).val = C.shape.nP)
    (levels : Levels.checkAir key = true) :
    readE C d traces (v var) = C.gen.slotVar (v s).val := by
  have opened := Tele.fvar_at C.names store h record tag idx ty
  have sorted := Infer.sort_at (d := d) C.names store h sortRecord sortTag
  have code : v (lv+1) = 0 := h.poly zero
  have sent := h.request levelRecord
  simp only [List.range'_succ, List.map_cons, total, code] at sent
  have level_ : Levels.read traces (v lv) = .zero :=
    Judgment.Stuck.readLevelZero store levels rfl sent
  rw [h.column sortLevel, total, level_] at sorted
  rw [readE, opened, sorted, total, total, total, val_add small small', count]
  rfl

/-! ## The setting of one batch and certificate key -/

/-- The scan compares constructor slots supplied by the minor-premise
and generated-constructor tables. No other indices are compared. -/
inductive Scanned (events : List Event) : F → Prop
  | minor {b f s ind us ds cls ctor n : F}
      (sent : Unit events 230 [b, f, s, 0, ind, us, ds, cls, ctor, n]) : Scanned events ctor
  | generated {b f i j ctor n x y s : F}
      (sent : Unit events 234 [b, f, i, j, ctor, n, x, y, s]) : Scanned events ctor

def ScanTests (events : List Event) (d : Decoders) : Prop :=
  ∀ {i j : F}, Scanned events i → d.slot i = d.slot j → i = j

structure Setting (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (traces : List (Option Trace)) (events : List Event)
    (d : Decoders) (block first : F) (C : Cert) : Prop where
  store : Store key params pvs heights traces events (Arrays.withLevels d traces)
  checked : checkInventory key = true
  levels : Levels.checkAir key = true
  slots : ScanTests events d
  helpers : Helpers events d traces C.names (readE C d traces) (readA C d traces)
    (Occur.readNames C.names (Arrays.withLevels d traces) traces)
  reads : Reads events d traces block first C

theorem Setting.name_ne (S : Setting key params pvs heights traces events d block first C) {x y : F}
    (scanned : Scanned events x) (ne : x ≠ y) : nameOf d x ≠ nameOf d y := fun same =>
  ne (S.slots scanned (by simpa [nameOf, indexNames] using same))

/-- A unit event on a generator bus is supplied by a selected row of one of
the bus's checked members. -/
theorem Setting.provider (S : Setting key params pvs heights traces events d block first C)
    {bus : Nat} {rows : List Member} {msg : List F} (sent : Unit events bus msg)
    (listed : (bus, rows) ∈ buses) (internal : bus ≠ 2) :
    ∃ m ∈ rows, ∃ r, Active params events m r ∧ m.message.map (total params r) = msg :=
  Judgment.Normal.provider_of_request S.store.batch (bus_checked S.checked listed) internal sent

end VLean.K.Nested.Generator
