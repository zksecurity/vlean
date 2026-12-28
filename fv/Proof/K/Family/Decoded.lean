import Proof.K.Family.Decoded.Target

/-! A sealed block and its members, docs/rules.md §9.3. An active seal decodes
to one block and one choice of its syntax, and the row of every member reads
this block, its own member and the shared syntax. The premises of
`MutualMemberCheck` and `MutualFamily` then follow for the whole block, given
those of its constructors.

The judgments of the premises are read in three contexts: those below the
first rank before the block, those up to `ready` with the types of the block,
and those below the last rank with all its entries. The bounds are columns of
the seal, so every member has the same ones. As for every telescope, the
annotation map must agree with the committed addresses at the constants of
the domains that a member opens itself. -/

set_option autoImplicit false
namespace VLean.K.Family.Decoded
open Swirl Core Core.Families
open Expressions hiding childDifference
open Judgment.Normal (Active)
open Seal (Row)
open Member (Support ReadsBlockData ReadsMemberData ReadsLayout KnownDomains)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {labels : Nat → ConLeche.Name} {r : Frame} {es : List Seal.Entry} {e : Seal.Entry}
  {i j : Nat} {rest : Seal.Entry → Nat × Frame → MutualConstructorLayout}
  {annotations : Nat → Option Nat} {roles : Roles} {before ΓF ΓR : Context}

/-! ### The rows of the members -/

/-- The row `m` of the member rule admits the member `i` of the block `b` with
the chosen syntax `L`. -/
structure Reads (params : Array F) (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (b : Block) (L : MutualLayout) (i : Nat) (m : Frame) : Prop where
  active : Active params events Member.member m
  index : (cell m.cur 89).val = i
  block : ReadsBlockData d traces m b
  member : ∃ own, b.members[i]? = some own ∧ ReadsMemberData d traces m b own
  layout : ReadsLayout d traces m L

theorem reads (sup : Support key params pvs heights traces events d)
    (checked : Member.checkInventory key = true) (row : Row key params pvs traces events Seal.group j r)
    (sealed : Seal.Block key params pvs d traces events r es) (at_ : es[i]? = some e) :
    Reads params events d traces (block d traces labels r es) (layout d traces rest r es) i e.row.2 :=
  have entry := sealed.rows.entry at_
  ⟨active checked sup.tele.store.batch entry.1, entry.2.1, reads_block sealed at_,
    ⟨_, member_at at_, reads_member sealed.rows at_⟩, reads_layout sup row checked sealed at_⟩

/-- Every active seal has a decoded block, whose members are read by the rows
of the seal. -/
theorem decoded_of_seal (sup : Support key params pvs heights traces events d)
    (sealChecked : Seal.checkInventory key = true) (checked : Member.checkInventory key = true)
    (row : Row key params pvs traces events Seal.group j r) :
    ∃ es, Seal.Block key params pvs d traces events r es ∧
      ∀ labels rest i m, (block d traces labels r es).members[i]? = some m →
        ∃ e, es[i]? = some e ∧ m = member d traces labels e ∧
          Reads params events d traces (block d traces labels r es) (layout d traces rest r es) i e.row.2 := by
  obtain ⟨es, sealed⟩ := Seal.block_of_seal sup.tele.store sealChecked sup.tele.gets sup.levelRows
    sup.levels row
  refine ⟨es, sealed, fun labels rest i m at_ => ?_⟩
  obtain ⟨e, at_, eq⟩ := entry_of_member at_
  exact ⟨e, at_, eq, reads sup checked row sealed at_⟩

/-- Every active member row reads the decoded block of a seal. -/
theorem decoded_of_member (sup : Support key params pvs heights traces events d)
    (sealChecked : Seal.checkInventory key = true) (checked : Member.checkInventory key = true) {m : Frame}
    (row : Row key params pvs traces events Seal.member j m) :
    ∃ i r es, Row key params pvs traces events Seal.group i r ∧
      Seal.Block key params pvs d traces events r es ∧
      ∀ labels rest, Reads params events d traces (block d traces labels r es) (layout d traces rest r es)
        (cell m.cur 89).val m := by
  obtain ⟨i, r, es, e, seal_, sealed, at_, eq⟩ := Seal.block_of_member sup.tele.store sealChecked
    sup.tele.gets sup.levelRows sup.levels row
  refine ⟨i, r, es, seal_, sealed, fun labels rest => ?_⟩
  have := reads (labels := labels) (rest := rest) sup checked seal_ sealed at_
  rwa [eq] at this

/-! ### The checks of the members -/

/-- The checks of the member `i`, given those of its constructors. -/
theorem member_check (sup : Support key params pvs heights traces events d)
    (checked : Member.checkInventory key = true) (row : Row key params pvs traces events Seal.group j r)
    (sealed : Seal.Block key params pvs d traces events r es)
    (several : 2 ≤ (block d traces labels r es).members.length) (at_ : es[i]? = some e)
    (known : KnownDomains params traces events d annotations e.row.2)
    (formers : Point.Below key params pvs traces events (d.reading traces)
      (withTypes before (block d traces labels r es) roles (block d traces labels r es).formers)
      ((cell r.cur 74).val + 1))
    (entries : Point.Below key params pvs traces events (d.reading traces)
      (withTypes before (block d traces labels r es) roles (block d traces labels r es).entries)
      (cell r.cur 90).val)
    (constructors : ∀ k ∈ e.ctors, MutualConstructor annotations
      (withTypes before (block d traces labels r es) roles (block d traces labels r es).formers)
      (withTypes before (block d traces labels r es) roles (block d traces labels r es).entries)
      (block d traces labels r es) (layout d traces rest r es) (member d traces labels e)
      (memberLayout d traces rest e).motive (constructor d traces labels k.2)
      (constructorLayout d traces (rest e k) k.2)) :
    MutualMemberCheck annotations
      (withTypes before (block d traces labels r es) roles (block d traces labels r es).formers)
      (withTypes before (block d traces labels r es) roles (block d traces labels r es).entries)
      (block d traces labels r es) (layout d traces rest r es) i (member d traces labels e)
      (memberLayout d traces rest e) := by
  have same := shared_at sealed.rows at_
  have entry := sealed.rows.entry at_
  have check := Member.member_check (annotations := annotations) (roles := roles) (before := before) sup
    (active checked sup.tele.store.batch entry.1) (reads_block sealed at_)
    (reads_member (labels := labels) sealed.rows at_) (reads_layout (rest := rest) sup row checked sealed at_)
    several (ctors := e.ctors.map fun k => constructorLayout d traces (rest e k) k.2)
    (by simp [member]) ?_ known (by rw [Member.FormerBelow, same.ready]; exact formers)
    (by rw [Member.RecursorBelow, same.rank]; exact entries)
  · rw [entry.2.1] at check
    exact check
  · intro n x cl left right
    simp only [member, List.getElem?_map, Option.map_eq_some_iff] at left right
    obtain ⟨k, at', rfl⟩ := left
    obtain ⟨k', at'', rfl⟩ := right
    obtain rfl := Option.some.inj (at'.symm.trans at'')
    exact constructors k (List.mem_of_getElem? at')

/-! ### The family rule -/

/-- **A sealed block with several members** satisfies the family rule for
mutual blocks, given the premises of its constructors. -/
theorem mutual_family (sup : Support key params pvs heights traces events d)
    (sealChecked : Seal.checkInventory key = true) (checked : Member.checkInventory key = true)
    (formation : Tele.checkInventory key = true) (row : Row key params pvs traces events Seal.group j r)
    (sealed : Seal.Block key params pvs d traces events r es) (several : 2 ≤ (cell r.cur 23).val)
    (known : ∀ e ∈ es, KnownDomains params traces events d annotations e.row.2)
    (early : Point.Below key params pvs traces events (d.reading traces) before (cell r.cur 26).val)
    (formers : Point.Below key params pvs traces events (d.reading traces)
      (withTypes before (block d traces labels r es) roles (block d traces labels r es).formers)
      ((cell r.cur 74).val + 1))
    (entries : Point.Below key params pvs traces events (d.reading traces)
      (withTypes before (block d traces labels r es) roles (block d traces labels r es).entries)
      (cell r.cur 90).val)
    (constructors : ∀ e ∈ es, ∀ k ∈ e.ctors, MutualConstructor annotations
      (withTypes before (block d traces labels r es) roles (block d traces labels r es).formers)
      (withTypes before (block d traces labels r es) roles (block d traces labels r es).entries)
      (block d traces labels r es) (layout d traces rest r es) (member d traces labels e)
      (memberLayout d traces rest e).motive (constructor d traces labels k.2)
      (constructorLayout d traces (rest e k) k.2)) :
    MutualFamily roles annotations before (block d traces labels r es) (layout d traces rest r es) := by
  rw [← members_length (labels := labels) sealed] at several
  have types : ∀ m ∈ (block d traces labels r es).members, (∃ u, HasSort before m.former.type u) ∧
      Occurs m.former.type (blockHeads (block d traces labels r es)) false := by
    intro m mem
    obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨e, at_, rfl⟩ := entry_of_member found
    exact formed sup formation checked (Seal.spans_check sealChecked) sealed at_ early
  refine ⟨several, fun m mem => (types m mem).1, fun m mem => (types m mem).2, member_count, ?_,
    recursive_eq sealed, large_eq sup.level sealed several⟩
  intro i m ml left right
  obtain ⟨e, at_, rfl⟩ := entry_of_member left
  simp only [layout, List.getElem?_map, at_, Option.map_some, Option.some.injEq] at right
  subst right
  have mem := List.mem_of_getElem? at_
  exact member_check sup checked row sealed several at_ (known e mem) formers entries (constructors e mem)

/-- The constructor premises depend on the shared syntax only. -/
theorem constructor_congr {b : Block} {L L' : MutualLayout} {m : Families.Member} {motive : VLean.Expr}
    {x : Constructor} {cl : MutualConstructorLayout} (paramsEq : L.params = L'.params)
    (level : L.blockLevel = L'.blockLevel) (motives : L.motives = L'.motives)
    (prefixEq : L.prefixVars = L'.prefixVars) (h : MutualConstructor annotations ΓF ΓR b L m motive x cl) :
    MutualConstructor annotations ΓF ΓR b L' m motive x cl := by
  obtain ⟨formed, opening, sorts, fold, separation, minor, equation⟩ := h
  rw [paramsEq, prefixEq] at opening minor equation
  rw [level] at sorts
  rw [paramsEq, prefixEq, motives] at fold
  exact ⟨formed, opening, sorts, fold, separation, minor, equation⟩

/-- The same when each constructor has some syntax that agrees with its row
on the minor premise and the recursive flag. The premises can be proved over
any choice `rest` of the syntax, because the prefix does not depend on it. -/
theorem mutual_family_of_constructors (sup : Support key params pvs heights traces events d)
    (sealChecked : Seal.checkInventory key = true) (checked : Member.checkInventory key = true)
    (formation : Tele.checkInventory key = true) (row : Row key params pvs traces events Seal.group j r)
    (sealed : Seal.Block key params pvs d traces events r es) (several : 2 ≤ (cell r.cur 23).val)
    (known : ∀ e ∈ es, KnownDomains params traces events d annotations e.row.2)
    (early : Point.Below key params pvs traces events (d.reading traces) before (cell r.cur 26).val)
    (formers : Point.Below key params pvs traces events (d.reading traces)
      (withTypes before (block d traces labels r es) roles (block d traces labels r es).formers)
      ((cell r.cur 74).val + 1))
    (entries : Point.Below key params pvs traces events (d.reading traces)
      (withTypes before (block d traces labels r es) roles (block d traces labels r es).entries)
      (cell r.cur 90).val)
    (constructors : ∀ e ∈ es, ∀ k ∈ e.ctors, ∃ cl : MutualConstructorLayout,
      cl.minor = .fvar (cell k.2.cur 211).val (readExpr d traces (cell k.2.cur 212)) ∧
      cl.recursive = decide (cell k.2.cur 160 = 1) ∧
      MutualConstructor annotations
        (withTypes before (block d traces labels r es) roles (block d traces labels r es).formers)
        (withTypes before (block d traces labels r es) roles (block d traces labels r es).entries)
        (block d traces labels r es) (layout d traces rest r es) (member d traces labels e)
        (memberLayout d traces rest e).motive (constructor d traces labels k.2) cl) :
    ∃ rest', MutualFamily roles annotations before (block d traces labels r es)
      (layout d traces rest' r es) := by
  classical
  let choice : Seal.Entry → Nat × Frame → MutualConstructorLayout := fun e k =>
    if h : e ∈ es ∧ k ∈ e.ctors then Classical.choose (constructors e h.1 k h.2) else rest e k
  refine ⟨choice, mutual_family sup sealChecked checked formation row sealed several known early formers
    entries fun e mem k inside => ?_⟩
  obtain ⟨minor, recursive, h⟩ := Classical.choose_spec (constructors e mem k inside)
  have chosen : choice e k = Classical.choose (constructors e mem k inside) := dite_eq_left ⟨mem, inside⟩
  rw [chosen, constructorLayout_eq minor recursive]
  exact constructor_congr (L := layout d traces rest r es) (motive := (memberLayout d traces rest e).motive)
    rfl rfl ((motives_read sup checked sealed).trans (motives_read sup checked sealed).symm)
    ((prefixVars_read sup row checked sealed).trans (prefixVars_read sup row checked sealed).symm) h

end VLean.K.Family.Decoded

#print axioms VLean.K.Family.Decoded.active
#print axioms VLean.K.Family.Decoded.decoded_of_seal
#print axioms VLean.K.Family.Decoded.decoded_of_member
#print axioms VLean.K.Family.Decoded.prefix_ordered
#print axioms VLean.K.Family.Decoded.prefix_length
#print axioms VLean.K.Family.Decoded.offset_eq
#print axioms VLean.K.Family.Decoded.minor_at
#print axioms VLean.K.Family.Decoded.recursors_read
#print axioms VLean.K.Family.Decoded.stored
#print axioms VLean.K.Family.Decoded.formed
#print axioms VLean.K.Family.Decoded.target_of_request
#print axioms VLean.K.Family.Decoded.member_check
#print axioms VLean.K.Family.Decoded.mutual_family
#print axioms VLean.K.Family.Decoded.mutual_family_of_constructors
