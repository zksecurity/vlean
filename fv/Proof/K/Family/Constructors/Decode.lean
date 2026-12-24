import Proof.K.Family.Constructors.Loop
import Proof.K.Family.Constructors.Equation
import Proof.K.Judgment.Projection.LInst
import Proof.K.Slot.Closure

/-! The block that the constructor loop decodes, and the rule premises of
each of its constructors. The member lists the constructors in the order of
the constructor array. Declared names are read from their digests by an
arbitrary function, which no premise of the member depends on. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructors
open Swirl Expressions Core Core.Families
open Judgment.Application (Store)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {ann : Nat → Option Nat}
  {K : Key} {q first nu ty recTy : F} {name recName : List F} {large : Bool} {u : Level}

section
variable (d : Decoders) (traces : List (Option Trace)) (nameOf : List F → ConLeche.Name)

/-- The declaration of a slot with this type index and this name digest. -/
noncomputable def constant (id ty : F) (name : List F) : Constant :=
  ⟨d.slot id, nameOf name, readExpr d traces ty⟩

noncomputable def constructor (x : Item) : Constructor where
  toConstant := constant d traces nameOf x.slot x.ty x.name
  numFields := x.fields
  rhs := readExpr d traces x.rhs

noncomputable def member (K : Key) (ty recTy : F) (name recName : List F) (isK : Bool)
    (items : List Item) : Member where
  former := constant d traces nameOf K.former ty name
  numIndices := 0
  ctors := items.map (constructor d traces nameOf)
  recursor := constant d traces nameOf K.recursor recTy recName
  isK := isK

/-- The block of one member, recursive when a constructor is. -/
noncomputable def block (K : Key) (nu ty recTy : F) (name recName : List F) (large isK : Bool)
    (items : List Item) : Core.Families.Block where
  numUniverses := nu.val
  numParams := 0
  members := [member d traces nameOf K ty recTy name recName isK items]
  recursive := items.any (·.recursive)
  large := large
end

variable {nameOf : List F → ConLeche.Name} {isK : Bool} {items : List Item}

/-- The equation of a constructor, from its rule check at the block's rank. -/
theorem equation_of_good (set : Setting key params pvs heights traces events d)
    (ops : Operators key traces events d) (routing : Judgment.Routing key params pvs traces events)
    (H : Header traces events d K q first nu ty recTy name recName large u) {ΓR : Context}
    (below : Point.Below key params pvs traces events (d.reading traces) ΓR q.val)
    {j : Nat} {x : Item}
    (good : Good traces events d K q first nu recTy name recName large items.length j x) :
    ∃ front fields openedRhs, DirectEquation ΓR
      (block d traces nameOf K nu ty recTy name recName large isK items)
      (member d traces nameOf K ty recTy name recName isK items)
      (constructor d traces nameOf x) front fields openedRhs := by
  obtain ⟨count, nf, counts, fields, sent⟩ := good.rule
  obtain ⟨front, vars, opened, frontCount, fieldCount, ordered, closed, equation⟩ :=
    directRule_of_request set ops routing below H.head sent
  rw [H.head, good.entry] at equation
  refine ⟨front, vars, opened, ?_, fieldCount.trans fields, ordered, closed, equation⟩
  rw [frontCount, counts]
  simp [member]

/-- **A constructor of the loop.** Its slot, its minor premise and its rule
satisfy the constructor premises of the direct rules, in the ordinary or in
the recursive form. -/
theorem constructor_of_good (set : Setting key params pvs heights traces events d)
    (ops : Operators key traces events d) (reads : FieldReads traces events d ann)
    (shift : Judgment.Projection.ReadsLInst d traces events)
    (routing : Judgment.Routing key params pvs traces events)
    (H : Header traces events d K q first nu ty recTy name recName large u) {before ΓR : Context}
    (early : Point.Below key params pvs traces events (d.reading traces) before first.val)
    (below : Point.Below key params pvs traces events (d.reading traces) ΓR q.val)
    {j : Nat} {x : Item}
    (good : Good traces events d K q first nu recTy name recName large items.length j x) :
    DirectRecursiveConstructor ann before ΓR
      (block d traces nameOf K nu ty recTy name recName large isK items)
      (member d traces nameOf K ty recTy name recName isK items) u j
      (constructor d traces nameOf x) (readExpr d traces x.minor) x.recursive := by
  have equation := equation_of_good (nameOf := nameOf) (isK := isK) (ty := ty) set ops routing H below good
  have length : (member d traces nameOf K ty recTy name recName isK items).ctors.length =
      items.length := by simp [member]
  rcases good.form with ⟨count, ordinary, type, minor, body⟩ | ⟨count, loop, type, minor, body⟩ |
    ⟨domain, shifted, count, ordinary, typed, type, ⟨rank, sent, _, gap⟩, ⟨us, inst, levels⟩, minor, body⟩
  · rw [ordinary]
    refine .ordinary ⟨⟨none, .nullary count type, ?_, ?_⟩, equation⟩
    · rw [minor, good.entry]; rfl
    · rw [length]; exact body
  · rw [loop]
    refine .recursive count type ?_ ?_ equation
    · rw [minor, H.major, good.entry]; rfl
    · rw [H.major, H.head] at body
      rw [length]; exact body
  · rw [ordinary]
    have ok := fieldOk_of_request set H reads routing early sent gap
    have shifts := shift inst
    rw [levels] at shifts
    refine .ordinary ⟨⟨some (readExpr d traces shifted), .field _ _ count type ok.closed ok.independent
      ok.formed ok.bare ok.positive shifts, ?_, ?_⟩, equation⟩
    · rw [minor, good.entry]; rfl
    · rw [length]; exact body

/-- The recursor of the decoded block has the shape of the direct rules. -/
theorem recursorShape (routing : Judgment.Routing key params pvs traces events)
    (H : Header traces events d K q first nu ty recTy name recName large u) {ΓR : Context}
    (below : Point.Below key params pvs traces events (d.reading traces) ΓR q.val) {rules : F}
    (whole : Whole traces events d K q first nu recTy rules name recName large items) :
    DirectRecursorShape ΓR (block d traces nameOf K nu ty recTy name recName large isK items)
      (member d traces nameOf K ty recTy name recName isK items)
      (items.map (readExpr d traces ·.minor)) := by
  refine ⟨by simp [member], ?_, ?_⟩
  · have type := whole.type
    rw [H.major, ← List.length_map (constructor d traces nameOf)] at type
    exact type
  · obtain ⟨sort, rank, l, sent, sorted, gap⟩ := H.formed
    obtain ⟨bound, provider⟩ := routing.ranked (bus := 18) (pre := [recTy, sort]) (by decide) sent
    have checked := below.check (rank_lt bound gap) provider
    change Check ΓR.1 ΓR.2 (readExpr d traces recTy) (readExpr d traces sort) at checked
    exact ⟨l, sorted ▸ checked⟩

/-- **The nonrecursive direct member**, from one header and its loop. -/
theorem directMember (set : Setting key params pvs heights traces events d)
    (ops : Operators key traces events d) (reads : FieldReads traces events d ann)
    (shift : Judgment.Projection.ReadsLInst d traces events)
    (routing : Judgment.Routing key params pvs traces events)
    (H : Header traces events d K q first nu ty recTy name recName large u) {before : Context}
    {roles : Roles} {k rules result flag : F}
    (close : Closing traces events d K k rules result flag large)
    (whole : Whole traces events d K q first nu recTy rules name recName large items)
    (final : flag = if items.any (·.recursive) then 1 else 0)
    (ordinary : items.any (·.recursive) = false)
    (early : Point.Below key params pvs traces events (d.reading traces) before first.val)
    (below : let b := block d traces nameOf K nu ty recTy name recName large (k == 1) items
      Point.Below key params pvs traces events (d.reading traces)
        (withTypes before b roles b.entries) q.val) :
    DirectMember roles ann before (block d traces nameOf K nu ty recTy name recName large (k == 1) items)
      (member d traces nameOf K ty recTy name recName (k == 1) items) := by
  refine ⟨rfl, rfl, rfl, ordinary, by simpa [member] using whole.nonempty, u, _, H.sort, ?_,
    recursorShape routing H below whole, ?_⟩
  · have count : (Arrays.readArray d traces K.ctors).length =
        (member d traces nameOf K ty recTy name recName (k == 1) items).ctors.length := by
      simp [whole.entries, member]
    have flag0 : flag = 0 := by simpa [ordinary] using final
    have off : ¬ flag = 1 := by rw [flag0]; decide
    rcases H.elimination with ⟨typed, pos, large_⟩ | ⟨prop, zero, large_⟩
    · refine .inl ⟨pos, large_, ?_⟩
      rcases close.isK with ⟨_, prop, _⟩ | ⟨isK, _⟩
      · rw [typed] at prop; exact absurd prop (by decide)
      · simp [member, isK]
    · refine .inr ⟨zero, by rw [← count]; exact large_, ?_⟩
      rcases close.isK with ⟨isK, _, all, _⟩ | ⟨isK, typed | small | on⟩
      · simp [member, block, isK, all]
      · rw [prop] at typed; exact absurd typed (by decide)
      · simp [member, block, isK, small]
      · exact absurd on off
  · intro j c minor atCtor atMinor
    simp only [member, List.getElem?_map, Option.map_eq_some_iff] at atCtor atMinor
    obtain ⟨x, found, rfl⟩ := atCtor
    obtain ⟨y, found', rfl⟩ := atMinor
    obtain rfl : x = y := Option.some.inj (found.symm.trans found')
    have step := constructor_of_good (nameOf := nameOf) (isK := (k == 1)) (ty := ty) set ops reads shift
      routing H early below (whole.good j x found)
    rw [show x.recursive = false by
      simpa using (List.any_eq_false.mp ordinary) x (List.mem_of_getElem? found)] at step
    cases step with
    | ordinary step => exact step

/-- **The recursive direct member**, from one header and its loop. -/
theorem directRecursiveMember (set : Setting key params pvs heights traces events d)
    (ops : Operators key traces events d) (reads : FieldReads traces events d ann)
    (shift : Judgment.Projection.ReadsLInst d traces events)
    (routing : Judgment.Routing key params pvs traces events)
    (H : Header traces events d K q first nu ty recTy name recName large u) {before : Context}
    {roles : Roles} {k rules result flag : F}
    (close : Closing traces events d K k rules result flag large)
    (whole : Whole traces events d K q first nu recTy rules name recName large items)
    (final : flag = if items.any (·.recursive) then 1 else 0)
    (loops : items.any (·.recursive) = true)
    (early : Point.Below key params pvs traces events (d.reading traces) before first.val)
    (below : let b := block d traces nameOf K nu ty recTy name recName large (k == 1) items
      Point.Below key params pvs traces events (d.reading traces)
        (withTypes before b roles b.entries) q.val) :
    DirectRecursiveMember roles ann before
      (block d traces nameOf K nu ty recTy name recName large (k == 1) items)
      (member d traces nameOf K ty recTy name recName (k == 1) items) := by
  have on : flag = 1 := by simpa [loops] using final
  refine ⟨rfl, rfl, rfl, by simpa [member] using whole.nonempty, loops, ?_,
    u, _, items.map (·.recursive), H.sort, ?_, recursorShape routing H below whole, by simp [member],
    by simpa [List.any_map] using loops, ?_⟩
  · rcases close.isK with ⟨_, _, _, off⟩ | ⟨isK, _⟩
    · rw [on] at off; exact absurd off (by decide)
    · simp [member, isK]
  · have count : (Arrays.readArray d traces K.ctors).length =
        (member d traces nameOf K ty recTy name recName (k == 1) items).ctors.length := by
      simp [whole.entries, member]
    rcases H.elimination with ⟨_, pos, large_⟩ | ⟨_, zero, large_⟩
    · exact .inl ⟨pos, large_⟩
    · exact .inr ⟨zero, by rw [← count]; exact large_⟩
  · intro j c minor flag atCtor atMinor atFlag
    simp only [member, List.getElem?_map, Option.map_eq_some_iff] at atCtor atMinor atFlag
    obtain ⟨x, found, rfl⟩ := atCtor
    obtain ⟨y, found', rfl⟩ := atMinor
    obtain rfl : x = y := Option.some.inj (found.symm.trans found')
    obtain ⟨z, found', rfl⟩ := atFlag
    obtain rfl : x = z := Option.some.inj (found.symm.trans found')
    exact constructor_of_good set ops reads shift routing H early below (whole.good j x found)

end VLean.K.Family.Constructors
