import Proof.K.Family.Decoded.Block

/-! The chosen syntax of the decoded block and the order of its shared prefix.

The seal concatenates the parameters, the motives and the minor premises into
the prefix, and requires that the motives lie above the parameters and the
minor premises above both. The motives are the entries of the member rows,
and the minor premises those of the constructor rows, member by member.

A constructor row holds only a part of its syntax. The remainder is in the rows
that its requests reach, so it is an argument `rest`, and the minor premise
and the recursive flag are taken from the row. The prefix therefore does not
depend on `rest`. -/

set_option autoImplicit false
namespace VLean.K.Family.Decoded
open Swirl Core Core.Families
open Expressions hiding childDifference
open Judgment.Normal (Active)
open Seal (Row)
open Member (Support ReadsLayout PrefixOrder)

local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {labels : Nat → ConLeche.Name} {r : Frame} {es : List Seal.Entry} {e : Seal.Entry}
  {i j : Nat} {rest : Seal.Entry → Nat × Frame → MutualConstructorLayout}

/-! ### The decoded syntax -/

section Definitions
variable (d : Decoders) (traces : List (Option Trace))

/-- The syntax `rest` of a constructor, with the minor premise 209 and the
recursive flag 160 of its row `k`. -/
noncomputable def constructorLayout (rest : MutualConstructorLayout) (k : Frame) :
    MutualConstructorLayout :=
  { rest with
    minorDepth := (cell k.cur 211).val
    minorType := readExpr d traces (cell k.cur 212)
    recursive := decide (cell k.cur 160 = 1) }

/-- The syntax of a member: that of its row, and of its constructors in order. -/
noncomputable def memberLayout (rest : Seal.Entry → Nat × Frame → MutualConstructorLayout)
    (e : Seal.Entry) : MutualMemberLayout :=
  Member.layout d traces e.row.2 (e.ctors.map fun k => constructorLayout d traces (rest e k) k.2)

/-- The syntax of the block of the seal `r`: the parameters 53, the level 29
and the members in order. -/
noncomputable def layout (rest : Seal.Entry → Nat × Frame → MutualConstructorLayout) (r : Frame)
    (es : List Seal.Entry) : MutualLayout where
  params := Arrays.readArray d traces (cell r.cur 53)
  blockLevel := d.readLevel (cell r.cur 29)
  members := es.map (memberLayout d traces rest)

end Definitions

/-- Nothing is replaced in the syntax of a constructor that agrees with its row. -/
theorem constructorLayout_eq {cl : MutualConstructorLayout} {k : Frame}
    (minor : cl.minor = .fvar (cell k.cur 211).val (readExpr d traces (cell k.cur 212)))
    (recursive : cl.recursive = decide (cell k.cur 160 = 1)) : constructorLayout d traces cl k = cl := by
  obtain ⟨depth, type⟩ := VLean.Expr.fvar.inj minor
  rw [constructorLayout, ← depth, ← type, ← recursive]

/-! ### Stored local variables -/

/-- Every entry of an ordered list is a local variable. -/
theorem local_of_ordered {xs : List VLean.Expr} {low : Nat} (h : LocalsAfter xs low) {x : VLean.Expr}
    (mem : x ∈ xs) : ∃ depth type, x = .fvar depth type := by
  induction h with
  | locals_after_nil => simp at mem
  | locals_after_snoc _ a _ depth _ _ _ ih =>
    rcases List.mem_append.mp mem with mem | mem
    · exact ih mem
    · exact ⟨depth, a, List.mem_singleton.mp mem⟩

/-- A stored term that is a local variable has the depth and type of its record. -/
theorem fvar_record (store : Judgment.Application.Store key params pvs heights traces events d)
    {m : LevelNorm.Member} {k : Frame} {start : Nat} (live : Active params events m k)
    (mem : Nested.Apps.exprRecord m.selector start ∈ m.reads) {depth : Nat} {type : VLean.Expr}
    (local_ : readExpr d traces (cell k.cur start) = .fvar depth type) :
    readExpr d traces (cell k.cur start) =
      .fvar (cell k.cur (start + 2)).val (readExpr d traces (cell k.cur (start + 3))) := by
  obtain ⟨row, eq, _, x, y⟩ := store.read_ctor (live.expr mem).fields
  rw [eq] at local_ ⊢
  unfold construct at local_ ⊢
  split at local_ <;> simp_all [Core.Primitive.Literal.expr]

/-- The bound of an array's variables, from its record. -/
theorem array_fvb (store : Judgment.Application.Store key params pvs heights traces events d)
    {m : LevelNorm.Member} {k : Frame} {start : Nat} (live : Active params events m k)
    (mem : Nested.Apps.arrayRecord m.selector start ∈ m.reads) :
    arrayFvb (Arrays.readArray d traces (cell k.cur start)) = (cell k.cur (start + 6)).val :=
  (Arrays.expression_array store.batch store.expressions store.arrays store.agrees
    (live.record (bus := 5) (start := start) (width := 7) mem)).2.2.1.fvb_eq

/-! ### The prefix of the seal -/

section Block
variable (sup : Support key params pvs heights traces events d)
  (row : Row key params pvs traces events Seal.group j r)
include sup row

/-- The prefix array 60 of the seal. -/
theorem prefix_read : Arrays.readArray d traces (cell r.cur 60) =
    Arrays.readArray d traces (cell r.cur 53) ++ Arrays.readArray d traces (cell r.cur 46) ++
      Arrays.readArray d traces (cell r.cur 39) := by
  have front := sup.concat (row.active.request (bus := 60) (message := [c 53, c 46, c 67]) (by decide))
  have whole := sup.concat (row.active.request (bus := 60) (message := [c 67, c 39, c 60]) (by decide))
  simp only [total] at front whole
  rw [whole, front]

/-- The motives lie above the parameters, and the minor premises above both. -/
theorem prefix_order : PrefixOrder (Arrays.readArray d traces (cell r.cur 53))
    (Arrays.readArray d traces (cell r.cur 46)) (Arrays.readArray d traces (cell r.cur 39)) := by
  have store := sup.tele.store
  have front := sup.concat (row.active.request (bus := 60) (message := [c 53, c 46, c 67]) (by decide))
  have above := sup.locals (row.active.request (bus := 64) (message := [c 46, c 59]) (by decide))
  have last := sup.locals (row.active.request (bus := 64) (message := [c 39, c 73]) (by decide))
  simp only [total] at front above last
  refine ⟨?_, ?_⟩
  · rw [array_fvb store row.active (start := 53) (by decide)]
    exact above
  · rw [← front, array_fvb store row.active (start := 67) (by decide)]
    exact last

omit sup row in
/-- The motives array 46 lists the motives of the decoded syntax. -/
theorem motives_read (sup : Support key params pvs heights traces events d)
    (checked : Member.checkInventory key = true)
    (sealed : Seal.Block key params pvs d traces events r es) :
    (layout d traces rest r es).motives = Arrays.readArray d traces (cell r.cur 46) := by
  rw [Arrays.readArray, show Arrays.Kind.expr.read traces (cell r.cur 46) = _ from sealed.lists.motives,
    MutualLayout.motives, layout, List.map_map, List.map_map]
  refine List.map_congr_left fun e mem => ?_
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
  exact (Member.motive_read sup
    (active checked sup.tele.store.batch (sealed.rows.entry at_).1)).symm

/-- The minor premise of a constructor row is a local variable. -/
theorem minor_read (sealed : Seal.Block key params pvs d traces events r es) (mem : e ∈ es)
    {k : Nat × Frame} (inside : k ∈ e.ctors) : readExpr d traces (cell k.2.cur 209) =
      .fvar (cell k.2.cur 211).val (readExpr d traces (cell k.2.cur 212)) := by
  obtain ⟨n, at_⟩ := List.mem_iff_getElem?.mp inside
  have listed : readExpr d traces (cell k.2.cur 209) ∈ Arrays.readArray d traces (cell r.cur 39) := by
    rw [Arrays.readArray, show Arrays.Kind.expr.read traces (cell r.cur 39) = _ from sealed.lists.minors]
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨e, mem, List.mem_map_of_mem inside⟩)
  obtain ⟨_, _, local_⟩ := local_of_ordered (prefix_order sup row).last listed
  exact fvar_record sup.tele.store ((sealed.rows.constructors e mem).row at_).1.active (by decide) local_

/-- The minor premises array 39 lists those of the decoded syntax. -/
theorem minors_read (sealed : Seal.Block key params pvs d traces events r es) :
    (layout d traces rest r es).minors = Arrays.readArray d traces (cell r.cur 39) := by
  rw [Arrays.readArray, show Arrays.Kind.expr.read traces (cell r.cur 39) = _ from sealed.lists.minors,
    MutualLayout.minors, layout, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun e mem => ?_
  rw [memberLayout, Member.layout, List.map_map, List.map_map]
  exact List.map_congr_left fun k inside => (minor_read sup row sealed mem inside).symm

/-- The prefix of the decoded syntax is the prefix array 60. -/
theorem prefixVars_read (checked : Member.checkInventory key = true)
    (sealed : Seal.Block key params pvs d traces events r es) :
    (layout d traces rest r es).prefixVars = Arrays.readArray d traces (cell r.cur 60) := by
  rw [prefix_read sup row, MutualLayout.prefixVars, motives_read sup checked sealed,
    minors_read sup row sealed]
  rfl

theorem layout_order (checked : Member.checkInventory key = true)
    (sealed : Seal.Block key params pvs d traces events r es) :
    PrefixOrder (layout d traces rest r es).params (layout d traces rest r es).motives
      (layout d traces rest r es).minors := by
  rw [motives_read sup checked sealed, minors_read sup row sealed]
  exact prefix_order sup row

/-- The row of every member carries the shared syntax of the decoded block. -/
theorem reads_layout (checked : Member.checkInventory key = true)
    (sealed : Seal.Block key params pvs d traces events r es) (at_ : es[i]? = some e) :
    ReadsLayout d traces e.row.2 (layout d traces rest r es) := by
  have same := shared_at sealed.rows at_
  exact ⟨by rw [same.params]; rfl, by rw [same.level]; rfl,
    by rw [same.prefixVars, prefixVars_read sup row checked sealed], layout_order sup row checked sealed⟩

/-- All variables of the prefix are ordered. -/
theorem prefix_ordered (checked : Member.checkInventory key = true)
    (sealed : Seal.Block key params pvs d traces events r es) :
    LocalsAfter (layout d traces rest r es).prefixVars 0 := by
  obtain ⟨e, mem⟩ := List.exists_mem_of_ne_nil es sealed.flags.nonempty
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
  refine (layout_order sup row checked sealed).ordered ?_
  rw [(reads_layout (rest := rest) sup row checked sealed at_).params]
  exact Member.params_ordered sup (active checked sup.tele.store.batch (sealed.rows.entry at_).1)

end Block

end VLean.K.Family.Decoded
