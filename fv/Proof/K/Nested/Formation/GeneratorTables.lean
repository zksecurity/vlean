import Proof.K.Nested.Formation.Generation

/-! The class tables which the generator reads at the certificate of a header row.

`Generator.ClassReads` has thirteen fields. The nine fields of `GeneratorTables`
speak only of the header and of its ordered tables (buses 222 to 224, 230 to 232,
234 and 235), and `generatorTables` proves them at the witness of the tables.
The other four, the source view (buses 241 and 242), the class majors (bus 349)
and the motive positions (bus 351), come from other families, so
`GeneratorTables.classReads` takes them as premises.

The universes and types of the constructors (`decl`) are arbitrary: the
header tables do not determine them, and no field here depends on them. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open CoreSoundness (level)
open Judgment.Application (Store)
open Typing (levelNames)
open Shift (readTerms)
open Generator (Cert Unit readA readE readU nameOf KindCode)

/-- The fields of `Generator.ClassReads` which the header tables determine, word for word. -/
structure GeneratorTables (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (C : Cert) : Prop where
  classHeader : ∀ {q nu nP large m nRecs nAux nSlots nCls nMinors nRules nTbls recPrefix sort isProp
      recursive : F},
    Unit events 222 [block, first, q, nu, nP, large, m, nRecs, nAux, nSlots, nCls, nMinors, nRules,
      nTbls, recPrefix, sort, isProp, recursive] →
    nSlots.val = C.read.slots.length ∧ nCls.val = C.classes.length ∧
      C.formerTys.length = C.classes.length ∧ C.ctors.length = C.classes.length
  arrays : ∀ {ps holes tHoles phs chs idLv shLv recLv elim names recs apps : F},
    Unit events 223 [block, first, ps, holes, tHoles, phs, chs, idLv, shLv, recLv, elim, names,
      recs, apps] →
    readA C d traces ps = C.params ∧
      level C.names (K.Levels.read traces elim) = C.gen.elim
  prefix_ : ∀ {pre pvars : F}, Unit events 224 [block, first, pre, pvars] →
    readA C d traces pre = C.pre ∧ C.pre.length = C.shape.nP + C.read.slots.length ∧
      C.params.length = C.shape.nP ∧
      readA C d traces pvars = C.params ++ (List.range C.read.slots.length).map C.gen.slotVar
  motive : ∀ {s ind lvls ds cls ctor nIhs : F},
    Unit events 230 [block, first, s, 1, ind, lvls, ds, cls, ctor, nIhs] →
    ∃ key, C.read.slots[s.val]? = some (.motive key)
  minor : ∀ {s ind lvls ds cls ctor nIhs : F},
    Unit events 230 [block, first, s, 0, ind, lvls, ds, cls, ctor, nIhs] →
    ∃ ihs, C.read.slots[s.val]? = some (.minor cls.val (nameOf d ctor) ihs) ∧ ihs.length = nIhs.val
  hypothesis : ∀ {s l field cls : F}, Unit events 231 [block, first, s, l, field, cls] →
    ∃ i ctor ihs, C.read.slots[s.val]? = some (.minor i ctor ihs) ∧
      ihs[l.val]? = some (field.val, cls.val)
  cls : ∀ {i ind lvls ds nPc nIdx mem nCtors formerTy : F},
    Unit events 232 [block, first, i, ind, lvls, ds, nPc, nIdx, mem, nCtors, formerTy] →
    ∃ M xs, C.classes[i.val]? = some M ∧ M.ind = nameOf d ind ∧ M.lvls = readU C traces lvls ∧
      M.ds = readA C d traces ds ∧ M.nPc = nPc.val ∧ M.nIdx = nIdx.val ∧
      M.ctors.length = nCtors.val ∧ (mem = 0 → M.member = none) ∧
      (∀ t : F, t.val < 2 ^ 28 → mem = 1 + t → M.member = some t.val) ∧
      C.formerTys[i.val]? = some (readE C d traces formerTy) ∧
      C.ctors[i.val]? = some xs ∧ xs.length = nCtors.val
  genCtor : ∀ {i j slot nF tyD tyN s : F},
    Unit events 234 [block, first, i, j, slot, nF, tyD, tyN, s] →
    ∃ M x, C.classes[i.val]? = some M ∧ C.ctor i.val j.val = some x ∧
      M.ctors[j.val]? = some (x.cv, x.nF) ∧ x.cv.name = nameOf d slot ∧ x.nF = nF.val ∧
      x.kinds.length = nF.val ∧ x.tyD = readE C d traces tyD ∧ x.tyN = readE C d traces tyN
  kind : ∀ {i j l code t tele : F}, Unit events 235 [block, first, i, j, l, code, t, tele] →
    ∃ x y, C.ctor i.val j.val = some x ∧ x.kinds[l.val]? = some y ∧ KindCode y code t tele

/-- The generator's reads, from the header tables and the four reads of other families. -/
theorem GeneratorTables.classReads {events : List Event} {d : Decoders}
    {traces : List (Option Trace)} {block first : F} {C : Cert}
    (tables : GeneratorTables events d traces block first C)
    (viewInd : ∀ {slot arity type np nIdx all ctors : F},
      Unit events 241 [block, first, 0, slot, arity, type, np, nIdx, all, ctors] →
      ∃ cv caps, C.view.find? (nameOf d slot) = some (.indInfo cv caps) ∧
        cv.levelParams = formals arity.val ∧
        cv.type = encode (formals arity.val) (Substitution.readTerm d traces type) ∧
        exprLpb (Substitution.readTerm d traces type) ≤ arity.val)
    (viewCtor : ∀ {slot arity type np nF parent : F},
      Unit events 242 [block, first, 0, slot, arity, type, np, nF, parent] →
      ∃ cv, C.view.find? (nameOf d slot) = some (.ctorInfo cv np.val nF.val (nameOf d parent)) ∧
        cv.levelParams = formals arity.val ∧
        cv.type = encode (formals arity.val) (Substitution.readTerm d traces type) ∧
        exprLpb (Substitution.readTerm d traces type) ≤ arity.val)
    (classes : Unit events 349 [block, first] →
      pubMajors (ConLeche.mkFEnv C.view) C.shape C.params C.read = some C.classes)
    (motivePositions : ∀ {s mp : F}, Unit events 351 [block, first, s, mp] →
      readA C d traces mp = (Generator.motives C.read.slots s.val).map .bvar) :
    Generator.ClassReads events d traces block first C :=
  { tables with viewInd, viewCtor, classes, motivePositions }

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {before : Context} {groups : List SourceGroup}
  {src : Sources before groups} {p : PublicBlock} {r : Frame} {j : Nat}
  {H : Header.Tables} {T : HeaderRest.Tables}

/-- The nine table fields, at the header row `r` and the witness of its tables. -/
theorem generatorTables (src : Sources before groups)
    (store : Store key params pvs heights traces events d)
    (checked : HeaderRest.checkInventory key = true) (take : ArrayOps.checkTake key = true)
    (concat : Judgment.Stuck.checkConcat key = true) (get : Arrays.checkGet key = true)
    (levelAir : K.Levels.checkAir key = true)
    (readLevel : d.readLevel = K.Levels.read traces)
    (readLevels : d.readLevels = Arrays.readLevels traces)
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (tables : HeaderRest.Recovers key params pvs traces events r T)
    (decl : Nat → List ConLeche.Name × ConLeche.Expr)
    (data : Header.Represents d traces r H p (T.witness H d traces r p decl)) :
    GeneratorTables events d traces (cell r.cur 56) (cell r.cur 80)
      (input src p (T.witness H d traces r p decl)) := by
  have batch := store.batch
  have base := HeaderRest.base_check checked
  have same := Typing.withLevels_eq readLevel readLevels
  have rep := HeaderRest.witness_represents d traces r H T p decl
  have facts := HeaderRest.genHdr_facts store checked take concat row
  have size : (input src p (T.witness H d traces r p decl)).shape.nP = (cell r.cur 121).val :=
    data.numParams
  have slots : (input src p (T.witness H d traces r p decl)).read.slots.length = (cell r.cur 130).val := by
    rw [← tables.slots_length]
    exact List.length_map _
  constructor
  case classHeader =>
    intro q nu nP large m nRecs nAux nSlots nCls nMinors nRules nTbls recPrefix sort isProp recursive sent
    have read := Header.header_read batch base row sent rfl
    simp only [Header.hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at read
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, _⟩ := read
    refine ⟨slots.symm, ?_, ?_, ?_⟩
    · rw [← tables.classes_length]
      exact (List.length_map _).symm
    all_goals simp [input, HeaderRest.Tables.witness]
  case arrays =>
    intro ps holes tHoles phs chs idLv shLv recLv elim names recs apps sent
    have read := Header.header_arrays_read batch base row sent rfl
    simp only [Header.hdrArrays, List.map_cons, List.map_nil, total, List.cons.injEq] at read
    obtain ⟨_, _, rfl, _, _, _, _, _, _, _, rfl, _⟩ := read
    refine ⟨?_, elimination batch levelAir checked row data.large⟩
    rw [readA, same]
    rfl
  case prefix_ =>
    intro pre pvars sent
    obtain ⟨_, rfl, rfl⟩ := HeaderRest.genHdr_read batch checked row sent rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [readA, same]
      rfl
    · rw [size, slots, ← facts.pre_length]
      exact List.length_map _
    · rw [size, ← facts.params_length]
      exact List.length_map _
    · rw [readA, same, readTerms,
        HeaderRest.slot_variables store checked get levelAir take concat readLevel row,
        List.map_append, List.map_map, slots]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      rw [← size]
      rfl
  case motive =>
    intro s ind lvls ds cls ctor nIhs sent
    rcases rep.slot_read tables batch checked row sent with ⟨_, at_⟩ | ⟨no, _⟩
    · exact ⟨_, at_⟩
    · exact absurd no (by decide)
  case minor =>
    intro s ind lvls ds cls ctor nIhs sent
    rcases rep.slot_read tables batch checked row sent with ⟨no, _⟩ | ⟨_, ihs, len, at_⟩
    · exact absurd no (by decide)
    · exact ⟨ihs, at_, len⟩
  case hypothesis =>
    intro s l field cls sent
    exact rep.ih_read tables store checked get levelAir readLevel row sent
  case cls =>
    intro i ind lvls ds nPc nIdx mem nCtors formerTy sent
    obtain ⟨x, at_, rfl, rfl, rfl, rfl, rfl, rfl, count, rfl⟩ := tables.cls_read batch checked row sent
    refine ⟨x.major (levelNames p.original.large) d traces decl
        (readTerms (levelNames p.original.large) d traces (cell r.cur 139)),
      x.gens.map (·.ctor (levelNames p.original.large) d traces decl), ?_, rfl, ?_, ?_, rfl, rfl, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · simp [input, HeaderRest.Tables.witness, at_]
    · rw [readU, ← readLevels]
      rfl
    · rw [readA, same]
      rfl
    · simpa [HeaderRest.ClsData.major] using count
    · intro zero
      simp [HeaderRest.ClsData.major, HeaderRest.memberOf, zero]
    · intro t small code
      have val := Generator.val_succ small
      have nonzero : (1 : F) + t ≠ 0 := by
        intro zero
        rw [zero] at val
        exact absurd val (by simp)
      simp [HeaderRest.ClsData.major, HeaderRest.memberOf, code, nonzero, val]
    · rw [readE, same]
      simp only [input, HeaderRest.Tables.witness, List.getElem?_map, at_, Option.map_some]
      rfl
    · simp [input, HeaderRest.Tables.witness, at_]
    · rw [List.length_map, (tables.classes at_).gens_length, count]
  case genCtor =>
    intro i n slot nF tyD tyN s sent
    obtain ⟨x, y, at_, genAt, rfl, rfl, rfl, rfl, rfl⟩ := tables.genCtor_read batch checked row sent
    have cf := HeaderRest.cls_facts batch checked row tables at_
    have listed := congrArg (fun l => l[n.val]?) cf.constructors
    simp only [List.getElem?_map, genAt, Option.map_some] at listed
    obtain ⟨z, ctorAt, eq⟩ := Option.map_eq_some_iff.mp listed.symm
    obtain ⟨slotEq, countEq⟩ := Prod.mk.inj eq
    refine ⟨x.major (levelNames p.original.large) d traces decl
        (readTerms (levelNames p.original.large) d traces (cell r.cur 139)),
      y.ctor (levelNames p.original.large) d traces decl, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
    · simp [input, HeaderRest.Tables.witness, at_]
    · simp [Cert.ctor, input, HeaderRest.Tables.witness, at_, genAt]
    · simp [HeaderRest.ClsData.major, HeaderRest.GenCtorData.ctor, ctorAt, slotEq, countEq]
    · exact (List.length_map _).trans (cf.kinds y (List.mem_of_getElem? genAt))
    · rw [readE, same]
      rfl
    · rw [readE, same]
      rfl
  case kind =>
    intro i n l code t tele sent
    obtain ⟨x, y, z, at_, genAt, kindAt, rfl, rfl, rfl⟩ := tables.kind_read batch checked row sent
    refine ⟨y.ctor (levelNames p.original.large) d traces decl, z.field, ?_, ?_, ?_, ?_⟩
    · simp [Cert.ctor, input, HeaderRest.Tables.witness, at_, genAt]
    · simp [HeaderRest.GenCtorData.ctor, kindAt]
    · intro zero
      simp [HeaderRest.KindData.field, zero]
    · intro one
      simp [HeaderRest.KindData.field, one]

/-- Every header read has a row, tables and a public block at which the nine fields hold,
so the premises on `row`, `tables` and `data` above have an instance. -/
theorem generatorTables_of_read (src : Sources before groups)
    (store : Store key params pvs heights traces events d)
    (checked : HeaderRest.checkInventory key = true) (take : ArrayOps.checkTake key = true)
    (concat : Judgment.Stuck.checkConcat key = true) (get : Arrays.checkGet key = true)
    (levelAir : K.Levels.checkAir key = true)
    (readLevel : d.readLevel = K.Levels.read traces)
    (readLevels : d.readLevels = Arrays.readLevels traces)
    {block first : F} {rest : List F} (sent : Unit events 222 (block :: first :: rest)) :
    ∃ j r H T, Header.Row key params pvs traces events Header.hdr j r ∧
      cell r.cur 56 = block ∧ cell r.cur 80 = first ∧
      Header.Recovers key params pvs traces events r H ∧
      HeaderRest.Recovers key params pvs traces events r T ∧
      ∀ (names : Nat → ConLeche.Name) (isK : Nat → Bool)
        (decl : Nat → List ConLeche.Name × ConLeche.Expr),
        let p := H.publicBlock d traces r names isK
        Header.Represents d traces r H p (T.witness H d traces r p decl) ∧
          GeneratorTables events d traces block first (input src p (T.witness H d traces r p decl)) := by
  obtain ⟨j, r, H, T, row, rfl, rfl, base, tables, _⟩ :=
    HeaderRest.tables_of_read store.batch checked sent
  refine ⟨j, r, H, T, row, rfl, rfl, base, tables, fun names isK decl => ?_⟩
  have data := Header.publicBlock_represents names isK store (HeaderRest.base_check checked) get
    readLevels row base (HeaderRest.witness_represents d traces r H T _ decl).gtys
  exact ⟨data, generatorTables src store checked take concat get levelAir readLevel readLevels row
    tables decl data⟩

end VLean.K.Nested.Formation
