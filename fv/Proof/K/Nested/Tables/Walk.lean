import Proof.K.Nested.Tables.Bodies

set_option autoImplicit false
namespace VLean.K.Nested.Tables
open Swirl Expressions Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (provider_of_request Active)
open CoreSoundness (Names term)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {p : PublicBlock} {rows : TableRows} {b first : F}

/-- The member of the encoded block at an index of the original block. -/
def memberShape (p : PublicBlock) (m : Member) : ConLeche.MemberShape :=
  { cvT := encodeConstant (formals p.original.numUniverses) m.former
    declared := encodeConstant (formals p.original.numUniverses) m.former
    nIdx := m.numIndices
    ctors := m.ctors.map fun x =>
      (encodeConstant (formals p.original.numUniverses) x.toConstant, x.numFields) }

theorem shape_members (p : PublicBlock) (s : ConLeche.Level) :
    (shape p s).members = p.original.members.map (memberShape p) := rfl

theorem shape_lps {s : ConLeche.Level} {t : Nat} {m : Member}
    (hit : p.original.members[t]? = some m) : (shape p s).lps = formals p.original.numUniverses := by
  cases members : p.original.members with
  | nil => simp [members] at hit
  | cons x xs => simp [ConLeche.BlockShape.lps, shape, members, encodeConstant]

theorem members_drop {s : ConLeche.Level} {t : Nat} {m : Member}
    (hit : p.original.members[t]? = some m) :
    (shape p s).members.drop t = memberShape p m :: (shape p s).members.drop (t + 1) := by
  obtain ⟨inside, entry⟩ := List.getElem?_eq_some_iff.mp hit
  rw [shape_members, List.drop_eq_getElem_cons (by simpa using inside), List.getElem_map, entry]

theorem tables_drop {i : Nat} (inside : i < rows.count) :
    (rows.tables p).drop i = rows.table p i :: (rows.tables p).drop (i + 1) := by
  unfold TableRows.tables
  rw [← List.map_drop, range_drop inside, List.map_cons, List.map_drop]

/-- What a unit NpTables request says at member `t` and table `i`: the
members from `t` on have exactly the tables from `i` on. -/
def TablesFrom (p : PublicBlock) (rows : TableRows) (sort : ConLeche.Level) (t i : Nat) : Prop :=
  t ≤ p.original.members.length ∧ i ≤ rows.count ∧
    ConLeche.blockTables (shape p sort) ((shape p sort).members.drop t) =
      some ((rows.tables p).drop i)

private theorem skip_member {sort : ConLeche.Level} {t i : Nat} {m : Member}
    (hit : p.original.members[t]? = some m) (none : (memberShape p m).structCtor? = none)
    (rest : TablesFrom p rows sort (t + 1) i) : TablesFrom p rows sort t i := by
  refine ⟨by have := rest.1; omega, rest.2.1, ?_⟩
  rw [members_drop hit, ConLeche.blockTables, none]
  exact rest.2.2

/-- The struct row at its member, constructor and table entries. -/
theorem tablesStruct_of_live (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    {w : RelaxedWitness} {r : Frame} (live : Active params events tablesStruct r)
    (block : View.BlockTables events d traces (cell r.cur 45) (cell r.cur 97) p w)
    (reads : TableReads events d traces (cell r.cur 45) (cell r.cur 97) p rows)
    {sort : ConLeche.Level}
    (rest : TablesFrom p rows sort ((cell r.cur 226).val + 1) ((cell r.cur 152).val + 1)) :
    TablesFrom p rows sort (cell r.cur 226).val (cell r.cur 152).val := by
  have header := block.header (live.request (bus := 222)
    (message := [c 45, c 97, c 136, c 133, c 118, c 106, c 103, c 121, c 109, c 127, c 112,
      c 115, c 124, c 130, c 139, c 145, c 100, c 142]) (by decide))
  obtain ⟨m, atMember, slot, indices, ctors, _⟩ := block.members (live.request (bus := 226)
    (message := [c 45, c 97, c 226, c 161, c 158, c 155, c 185, c 194]) (by decide))
  have ctorRead := live.request (bus := 227)
    (message := [c 45, c 97, c 226, k 0, c 55, c 52, c 79, c 88]) (by decide)
  obtain ⟨m', ctor, atMember', atCtor, ctorSlot, ctorFields, _⟩ := block.constructors ctorRead
  obtain ⟨member, ctorEntry, fields⟩ := reads.entries (live.request (bus := 236)
    (message := [c 45, c 97, c 152, c 226, c 55, c 52]) (by decide))
  simp only [total] at header atMember slot indices ctors atMember' atCtor ctorSlot ctorFields
  simp only [total] at member ctorEntry fields
  have same : m' = m := Option.some.inj (atMember'.symm.trans atMember)
  subst m'
  have type := reads.constructorType ctorRead atMember atCtor
  simp only [total] at type
  rw [show cell r.cur 158 = 0 from live.poly (e := c 158) (by decide)] at indices
  rw [show cell r.cur 155 = 1 from live.column (col := 155) (rhs := k 1) (by decide)] at ctors
  have single : m.ctors = [ctor] := by
    obtain ⟨x, only⟩ := List.length_eq_one_iff.mp ctors
    rw [only] at atCtor ⊢
    exact congrArg (· :: []) (Option.some.inj atCtor)
  have strip := Tele.npStrip_of_request store helpers.strip helpers.concat
    (blockNames p.original.large)
    (live.request (bus := 199) (message := [c 88, c 118, c 203, c 217]) (by decide))
  simp only [total] at strip
  rw [type, ← header.2.1] at strip
  have bvars := (Tele.npBvarSeq_of_request store helpers.bvarSeq (blockNames p.original.large)
    (live.request (bus := 205) (message := [c 210, k 1 +ₑ c 118]) (by decide))).2
  have length := (Occur.array_length store live (start := 210) (by decide)).1
  rw [show cell r.cur (210 + 4) = cell r.cur 118 from
    live.column (col := 214) (rhs := c 118) (by decide)] at length
  simp only [total] at bvars
  rw [valAddOne (live.natBound (col := 118) (by decide)), List.length_map, length, ← header.2.1] at bvars
  have parameters : readTerms (blockNames p.original.large) d traces (cell r.cur 210) =
      ConLeche.structProjPs p.original.numParams := by
    rw [bvars]
    unfold ConLeche.structProjPs
    exact List.map_congr_left fun i _ => by rw [Nat.add_sub_cancel]
  have reversed := ArrayOps.reverseReads store helpers.reverse helpers.concat
    (live.request (bus := 108) (message := [c 210, c 229]) (by decide))
  simp only [total] at reversed
  have arguments : readTerms (blockNames p.original.large) d traces (cell r.cur 229) =
      (ConLeche.structProjPs p.original.numParams).reverse := by
    rw [← parameters]
    simp only [readTerms, reversed, List.map_reverse]
  obtain ⟨_, bodies⟩ := npProjBodies_of_request store checked helpers reads (live.request (bus := 396)
    (message := [c 45, c 97, c 161, c 229, c 52, k 0, c 217, c 152]) (by decide))
  simp only [total] at bodies
  rw [arguments, show (0 : F).val = 0 from rfl, List.drop_zero, ← slot] at bodies
  refine ⟨by have := rest.1; omega, by have := rest.2.1; omega, ?_⟩
  rw [members_drop atMember, tables_drop (by have := rest.2.1; omega), ConLeche.blockTables]
  have recognized : (memberShape p m).structCtor? =
      some (encodeConstant (formals p.original.numUniverses) ctor.toConstant, ctor.numFields) := by
    simp [ConLeche.MemberShape.structCtor?, memberShape, single, indices]
  rw [recognized]
  simp only [ConLeche.structProjBodies]
  rw [show (encodeConstant (formals p.original.numUniverses) ctor.toConstant).type.stripPis
      (shape p sort).nP = _ from strip]
  simp only [ctorFields]
  rw [show ConLeche.structProjBodiesGo (memberShape p m).declared.name
      (ConLeche.structProjPs (shape p sort).nP).reverse (cell r.cur 52).val 0 _ = _ from bodies]
  simp only [Option.map_some, Option.bind_some, rest.2.2, shape_lps atMember]
  simp only [TableRows.table, member, atMember, ctorEntry, fields, Option.map_some, Option.getD_some,
    memberShape, encodeConstant, ← ctorSlot]
  rfl

/-- A unit NpTables request computes con-leche's `blockTables` on the
remaining members, giving the remaining recorded tables. -/
theorem npTables_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    {w : RelaxedWitness} (block : View.BlockTables events d traces b first p w)
    (reads : TableReads events d traces b first p rows) (sort : ConLeche.Level)
    {t i : F} (sent : ((395, [b, first, t, i]), (1 : F)) ∈ events) :
    TablesFrom p rows sort t.val i.val := by
  induction size : p.original.members.length - t.val using Nat.strong_induction_on
      generalizing t i with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch (checkedBus checked (bus := 395) (rows := tablesMembers)
        (by simp [buses])) (by decide) sent
    simp only [tablesMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl
    all_goals
      change [_, _, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      subst size
    · have counts := reads.counts (live.request (bus := 222)
        (message := [c 45, c 52, c 91, c 88, c 73, c 61, c 58, c 76, c 64, c 82, c 67, c 70, c 79,
          c 85, c 94, c 100, c 55, c 97]) (by decide))
      simp only [total] at counts
      refine ⟨by omega, by omega, ?_⟩
      rw [← counts.1, ← counts.2, List.drop_eq_nil_of_le (by simp [shape_members]),
        List.drop_eq_nil_of_le (by simp [TableRows.tables])]
      rfl
    · obtain ⟨m, atMember, _⟩ := block.members (live.request (bus := 226)
        (message := [c 45, c 97, c 226, c 161, c 158, c 155, c 185, c 194]) (by decide))
      have inside := (List.getElem?_eq_some_iff.mp atMember).1
      have nextMember := valAddOne (live.natBound (col := 226) (by decide))
      have nextTable := valAddOne (live.natBound (col := 152) (by decide))
      simp only [total] at inside
      have rest := ih _ (by simp only [total]; rw [nextMember]; omega) (live.request (bus := 395)
        (message := [c 45, c 97, k 1 +ₑ c 226, k 1 +ₑ c 152]) (by decide)) rfl
      simp only [total, nextMember, nextTable] at rest
      exact tablesStruct_of_live store checked helpers live block reads rest
    · obtain ⟨m, atMember, _, indices, ctors, _⟩ := block.members (live.request (bus := 226)
        (message := [c 45, c 52, c 106, c 64, c 61, c 58, c 88, c 97]) (by decide))
      have inside := (List.getElem?_eq_some_iff.mp atMember).1
      have nextMember := valAddOne (live.natBound (col := 106) (by decide))
      simp only [total] at inside atMember indices ctors
      have rest := ih _ (by simp only [total]; rw [nextMember]; omega) (live.request (bus := 395)
        (message := [c 45, c 52, k 1 +ₑ c 106, c 55]) (by decide)) rfl
      simp only [total, nextMember] at rest
      have test := live.test (value := c 61) (bit := 109) (inverse := 110) (by decide)
      rw [show cell r.cur 109 = 0 from live.poly (e := c 109) (by decide)] at test
      have nonzero : cell r.cur 61 ≠ 0 := by
        intro zero
        simp [total, zero] at test
      refine skip_member atMember ?_ rest
      rw [show cell r.cur 58 = 1 from live.column (col := 58) (rhs := k 1) (by decide)] at ctors
      obtain ⟨x, only⟩ := List.length_eq_one_iff.mp ctors
      have indexed : m.numIndices ≠ 0 := fun zero => nonzero (Fin.ext (indices.symm.trans zero))
      simp [ConLeche.MemberShape.structCtor?, memberShape, only, indexed]
    · obtain ⟨m, atMember, _, _, ctors, _⟩ := block.members (live.request (bus := 226)
        (message := [c 45, c 52, c 106, c 64, c 61, c 58, c 88, c 97]) (by decide))
      have inside := (List.getElem?_eq_some_iff.mp atMember).1
      have nextMember := valAddOne (live.natBound (col := 106) (by decide))
      simp only [total] at inside atMember ctors
      have rest := ih _ (by simp only [total]; rw [nextMember]; omega) (live.request (bus := 395)
        (message := [c 45, c 52, k 1 +ₑ c 106, c 55]) (by decide)) rfl
      simp only [total, nextMember] at rest
      have test := live.test (value := k (-1) +ₑ c 58) (bit := 109) (inverse := 110) (by decide)
      rw [show cell r.cur 109 = 0 from live.poly (e := c 109) (by decide)] at test
      have several : m.ctors.length ≠ 1 := by
        intro one
        have same : cell r.cur 58 = 1 := Fin.ext (ctors.symm.trans one)
        simp [total, same] at test
      refine skip_member atMember ?_ rest
      match list : m.ctors with
      | [] => simp [ConLeche.MemberShape.structCtor?, memberShape, list]
      | [x] => simp [list] at several
      | x :: y :: rest => simp [ConLeche.MemberShape.structCtor?, memberShape, list]

/-- A unit NpTablesDone request establishes both table clauses of the
relaxed certificate, at the tables recorded by the header entries. -/
theorem npTablesDone_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (levels : Occur.LevelRangeReads d traces events)
    {w : RelaxedWitness} (block : View.BlockTables events d traces b first p w)
    (reads : TableReads events d traces b first p rows)
    {source : Core.Environment} {view : ConLeche.Env}
    (resolve : ResolveReads events d b first source view 2) (sort : ConLeche.Level)
    (sent : ((400, [b, first]), (1 : F)) ∈ events) :
    ConLeche.blockTables (shape p sort) (shape p sort).members = some (rows.tables p) ∧
      ∀ t ∈ rows.tables p, ProjectionAt source view t := by
  obtain ⟨m, among, r, live, message⟩ :=
    provider_of_request store.batch (checkedBus checked (bus := 400) (rows := doneMembers)
      (by simp [buses])) (by decide) sent
  have same : m = done := List.mem_singleton.mp among
  subst m
  change [_, _] = _ at message
  simp only [total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl⟩ := message
  have counts := reads.counts (live.request (bus := 222)
    (message := [c 45, c 52, c 91, c 88, c 73, c 61, c 58, c 76, c 64, c 82, c 67, c 70, c 79,
      c 85, c 94, c 100, c 55, c 97]) (by decide))
  have tables := (npTables_of_request store checked helpers block reads sort
    (live.request (bus := 395) (message := [c 45, c 52, k 0, k 0]) (by decide))).2.2
  have projections := npProjAll_of_request store checked helpers levels block reads resolve
    (live.request (bus := 401) (message := [c 45, c 52, c 85]) (by decide))
  simp only [total] at counts tables projections
  refine ⟨by simpa using tables, ?_⟩
  intro table mem
  obtain ⟨t, inside, rfl⟩ := List.mem_map.mp mem
  exact projections t (counts.2 ▸ List.mem_range.mp inside)

end VLean.K.Nested.Tables
