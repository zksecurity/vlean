import Proof.K.Nested.Generator.Premises
import Proof.K.Nested.Header

/-! The block entries of the generator's reads, from the header rows.

The header row at a certificate key determines ordered member, constructor and
recursor tables (`Header.tables_of_read`). When the certificate's shape is that
of the recovered public block, every unit read of the header, the members, the
constructors and the recursors is the entry `BlockReads` asks for. The type of
an entry is the stored type instantiated at the shifted levels, which reads as
the encoded type of the shape. -/

set_option autoImplicit false
namespace VLean.K.Nested.Generator
open Swirl Expressions Core Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open CoreSoundness
open Judgment.Application (Store)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {C : Cert} {r : Frame} {j : Nat} {T : Header.Tables}

/-- The certificate's block data are those of the recovered tables. The last
two clauses are the contents of the header's shifted level array and the
declared universe bounds of the stored types. -/
structure Matches (d : Decoders) (traces : List (Option Trace)) (r : Frame) (T : Header.Tables)
    (names : Nat → ConLeche.Name) (isK : Nat → Bool) (sort : ConLeche.Level) (C : Cert) : Prop where
  shape : C.shape = PublicCheck.shape (T.publicBlock (Arrays.withLevels d traces) traces r names isK) sort
  recs : C.recs.map (·.name) = C.shape.recs.map (·.cvR.name)
  classes : C.read.recCls = T.recs.map (·.cls.val)
  shift : Arrays.readLevels traces (cell r.cur 189) =
    (List.range (cell r.cur 136).val).map fun i => .param (i + C.shape.large.toNat)
  bounded : ∀ x ∈ T.members,
    exprLpb (readExpr (Arrays.withLevels d traces) traces x.type) ≤ (cell r.cur 136).val ∧
    ∀ y ∈ x.ctors, exprLpb (readExpr (Arrays.withLevels d traces) traces y.type) ≤ (cell r.cur 136).val

private theorem map_at {α β γ : Type} {f : α → γ} {g : β → γ} {xs : List α} {ys : List β}
    (same : xs.map f = ys.map g) {i : Nat} {y : β} (at_ : ys[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ f x = g y := by
  have h := congrArg (fun l => l[i]?) same
  simp only [List.getElem?_map, at_, Option.map_some, Option.map_eq_some_iff] at h
  exact h

/-- A stored type at the shifted levels reads as its encoding. -/
private theorem shifted_type {members : F → List ConLeche.Name}
    (helpers : Helpers events d traces C.names (readE C d traces) (readA C d traces) members)
    {n : Nat} {e us out : F} (shift : Arrays.readLevels traces us =
      (List.range n).map fun i => .param (i + C.shape.large.toNat))
    (bound : exprLpb (readExpr (Arrays.withLevels d traces) traces e) ≤ n)
    (sent : Unit events 174 [e, us, out]) :
    readE C d traces out = encode (formals n) (readExpr (Arrays.withLevels d traces) traces e) := by
  have inst := helpers.instantiate sent bound (by simp [shift])
  have own : (Arrays.readLevels traces us).map (level C.names) = (formals n).map .param := by
    rw [shift, formals, List.map_map, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    cases h : C.shape.large <;> simp [level, Cert.names, Tables.blockNames, h, indexNames]
  rw [inst, own, ConLeche.Expr.instantiateLevelParams_self]

private theorem constantSlots_of_entries {xs : List VLean.Expr} {ys : List Nat}
    (length : xs.length = ys.length)
    (each : ∀ (i : Nat) y, ys[i]? = some y → xs[i]? = some (.const y [])) : Occur.constantSlots xs = ys := by
  have same : xs = ys.map (.const · []) := by
    refine List.ext_getElem? fun i => ?_
    cases at_ : ys[i]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp at_
      simp [length, this]
    | some y => simp [each i y at_, at_]
  rw [same, Occur.constantSlots, List.filterMap_map]
  exact List.filterMap_some

/-- The block entries at the key of a header row. -/
theorem blockReads_of_header (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checked : Header.checkInventory key = true) (get : Arrays.checkGet key = true)
    {members : F → List ConLeche.Name}
    (helpers : Helpers events d traces C.names (readE C d traces) (readA C d traces) members)
    (h : Header.Row key params pvs traces events Header.hdr j r)
    (tables : Header.Recovers key params pvs traces events r T)
    {names : Nat → ConLeche.Name} {isK : Nat → Bool} {sort : ConLeche.Level}
    (same : Matches d traces r T names isK sort C) :
    BlockReads events d traces (cell r.cur 56) (cell r.cur 80) C := by
  let D := Arrays.withLevels d traces
  let p := T.publicBlock D traces r names isK
  let w : RelaxedWitness :=
    { sort := sort, params := [], holes := [], read := default, classes := []
      gen := ⟨0, [], [], [], [], [], .zero, []⟩, tables := [], data := [], gens := []
      gtys := T.recs.map fun x => encode (recursorFormals p.original) (readExpr D traces x.gty) }
  have rep : Header.Represents D traces r T p w :=
    Header.publicBlock_represents names isK store checked get rfl h tables rfl
  have counts := Header.header_facts store h
  have memberAt {t : Nat} {x : Header.MemData} (at_ : T.members[t]? = some x) :
      ∃ m, p.original.members[t]? = some m ∧ Header.memberFields m = x.fields D traces :=
    map_at rep.members at_
  constructor
  · -- names
    have slots : Occur.readSlots D traces (cell r.cur 56) = T.members.map fun x => D.slot x.slot := by
      refine constantSlots_of_entries (by
        simpa [tables.members_length] using counts.block_length) fun i y at_ => ?_
      rw [List.getElem?_map, Option.map_eq_some_iff] at at_
      obtain ⟨x, at_, rfl⟩ := at_
      exact (Header.member_facts store checked get rfl h tables at_).former
    have indices : p.original.members.map (·.former.index) = T.members.map fun x => D.slot x.slot := by
      have := congrArg (List.map Prod.fst) rep.members
      simpa [Header.memberFields, Header.MemData.fields, Function.comp_def] using this
    rw [Occur.readNames, slots, ← indices, same.shape]
    simp [ConLeche.BlockShape.memberNames, PublicCheck.shape, encodeConstant, Cert.names,
      Tables.blockNames, Function.comp_def, p, D]
  · -- counts
    intro q nu nP large m nRecs nAux nSlots nCls nMinors nRules nTbls recPrefix sort' isProp recursive sent
    have read := Header.header_read store.batch checked h sent rfl
    simp only [Header.hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at read
    obtain ⟨_, _, _, _, rfl, _, rfl, _⟩ := read
    refine ⟨by rw [same.shape]; rfl, ?_⟩
    have length := congrArg List.length rep.members
    rw [List.length_map, List.length_map, tables.members_length] at length
    rw [same.shape, ← length]
    simp [ConLeche.BlockShape.k, PublicCheck.shape, p, D]
  · -- members
    intro t slot nIdx nCtors type typeR sent
    obtain ⟨x, at_, _, _, _, _, rfl⟩ := tables.member_read store.batch checked h sent
    obtain ⟨m, there, fields⟩ := memberAt at_
    simp only [Header.memberFields, Header.MemData.fields, Prod.mk.injEq] at fields
    refine ⟨_, by rw [same.shape]; simp only [PublicCheck.shape, List.getElem?_map]; rw [there]; rfl, ?_⟩
    have type := shifted_type helpers same.shift (same.bounded x (List.mem_of_getElem? at_)).1
      (Header.member_facts store checked get rfl h tables at_).instantiated
    rw [type, ← fields.2.2.1]
    rfl
  · -- constructors
    intro t n slot nF type typeR sent
    obtain ⟨x, y, at_, ctorAt, _, rfl, _, rfl⟩ := tables.ctor_read store.batch checked h sent
    obtain ⟨m, there, fields⟩ := memberAt at_
    simp only [Header.memberFields, Header.MemData.fields, Prod.mk.injEq] at fields
    obtain ⟨z, there', fields'⟩ := map_at fields.2.2.2 ctorAt
    simp only [Header.ctorFields, Header.CtorData.fields, Prod.mk.injEq] at fields'
    refine ⟨_, encodeConstant (formals p.original.numUniverses) z.toConstant,
      by rw [same.shape]; simp only [PublicCheck.shape, List.getElem?_map]; rw [there]; rfl, ?_, ?_⟩
    · simp only [List.getElem?_map, there', Option.map_some, fields'.2.1]
      rfl
    · have type := shifted_type helpers same.shift
        ((same.bounded x (List.mem_of_getElem? at_)).2 y (List.mem_of_getElem? ctorAt))
        (Header.ctor_facts store.batch checked h tables at_ ctorAt).instantiated
      rw [type, ← fields'.2.2]
      rfl
  · -- recursors
    intro i slot nIdx tgt nRules type cls gty sent
    obtain ⟨rec, at_, name, _⟩ := (Header.blockTables store.batch checked h tables rep).recursors sent
    obtain ⟨x, there, _, _, _, _, _, rfl, _⟩ := tables.rec_read store.batch checked h sent
    have at_ : C.shape.recs[i.val]? = some rec := by rw [same.shape]; exact at_
    obtain ⟨cv, found, equal⟩ := map_at same.recs at_
    exact ⟨cv, found, equal.trans name, by rw [same.classes, List.getElem?_map, there]; rfl⟩

end VLean.K.Nested.Generator
