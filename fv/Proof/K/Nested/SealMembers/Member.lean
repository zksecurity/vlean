import Proof.K.Nested.SealMembers.Reads

/-! NpMemOk and NpMemIdx: one original member, with its index binders. -/

set_option autoImplicit false
namespace VLean.K.Nested.SealMembers
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Normal (provider_of_request)
open CoreSoundness (term)
open Shift (readTerm readTerms)
open Typing (levelNames Request Typed)
open scoped Occur
open Occur (kind_of_live)
open Recursor (sort_at val_add_small)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness}
  {source : Environment} {S₀ S₁ : StageBundle}

/-- The type of a former or constructor, as the certificate's shape holds it. -/
abbrev encoded (p : PublicBlock) (e : VLean.Expr) : ConLeche.Expr :=
  encode (formals p.original.numUniverses) e

/-- The member behind an entry, with the readings of its two types. -/
theorem Setting.member (set : Setting key params pvs heights traces events d b first p w)
    {t slot ni nc ty tyR : F} (sent : Request events 226 [b, first, t, slot, ni, nc, ty, tyR]) :
    ∃ m, p.original.members[t.val]? = some m ∧ m.former.index = d.slot slot ∧
      m.numIndices = ni.val ∧ m.ctors.length = nc.val ∧ m.former.type = readExpr d traces ty ∧
      readTerm (levelNames p.original.large) d traces tyR = encoded p m.former.type := by
  obtain ⟨m, hit, slot, indices, count, type⟩ := set.block.members sent
  have small := former_bound set.bounds hit
  refine ⟨m, hit, slot, indices, count, type, ?_⟩
  rw [type] at small ⊢
  exact shifted_type small (set.entries.member sent)

/-- `NpMemIdx(t, n)`: the first `n` index binders of the member, opened after
the parameters, have a sort as type. -/
def IndexPrefix (source : Environment) (S : StageBundle) (p : PublicBlock) (m : Member) (n : Nat) : Prop :=
  ∀ i < n, ∃ tfvs trest fv u,
    ConLeche.openPisAtFvars (p.original.numParams + m.numIndices) (encoded p m.former.type) 0 =
      some (tfvs, trest) ∧
    tfvs[p.original.numParams + i]? = some fv ∧
    S.infer source (p.original.numParams + i) fv.fvarTypeD (.sort u)

theorem npMemIdx_of_request (set : Setting key params pvs heights traces events d b first p w)
    (typed₁ : Typed events d traces b first 1 source p.original.large S₁)
    {t n : F} (sent : Request events 404 [b, first, t, n]) :
    ∀ m, p.original.members[t.val]? = some m → IndexPrefix source S₁ p m n.val := by
  induction size : n.val using Nat.strong_induction_on generalizing n with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ :=
      provider_of_request set.store.batch (checkedBus set.checked (bus := 404) (rows := idxMembers)
        (by simp [buses])) (by decide) sent
    simp only [idxMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      subst size
      intro m hit i lt
    · exact (Nat.not_lt_zero i lt).elim
    · have indexBound := live.natBound (col := 84) (by decide)
      have paramBound := live.natBound (col := 123) (by decide)
      have widthBound := live.natBound (col := 117) (by decide)
      have next := valAddOne indexBound
      rw [next] at lt
      have earlier := ih _ (by rw [next]; exact Nat.lt_succ_self _)
        (live.request (bus := 404) (message := [c 56, c 63, c 181, c 84]) (by decide)) rfl m hit
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with before | rfl
      · exact earlier i before
      obtain ⟨m', hit', _, indices, _, _, type⟩ := set.member (live.request (bus := 226)
        (message := [c 56, c 63, c 181, c 150, c 117, c 114, c 200, c 209]) (by decide))
      cases Option.some.inj (hit'.symm.trans hit)
      obtain ⟨_, np, _⟩ := set.block.header (live.request (bus := 222)
        (message := [c 56, c 63, c 141, c 138, c 123, c 105, c 102, c 126, c 108, c 132, c 111, c 120,
          c 129, c 135, c 144, c 174, c 99, c 147]) (by decide))
      have opened := Tele.npOpen_of_request set.store set.helpers.opened set.helpers.concat set.helpers.one
        (levelNames p.original.large)
        (live.request (bus := 202) (message := [c 209, c 117 +ₑ c 123, k 0, c 184, c 191]) (by decide))
      have at_ := get_term set.store set.helpers.get (levelNames p.original.large)
        (live.request (bus := 8) (message := [c 184, c 84 +ₑ c 123, c 66]) (by decide))
      have inferred := typed₁.infer (live.request (bus := 253)
        (message := [c 56, c 63, k 1, c 87, c 84 +ₑ c 123, c 75, c 90]) (by decide))
      have store := set.store
      read_node 1 at 66 with store, live as binder
      rw [show cell row.cur 69 = cell row.cur 75 from live.column (rhs := c 75) (by decide)] at binder
      obtain ⟨u, sort⟩ := sort_at set.store live (levelNames p.original.large) (start := 90) (by decide)
        (by decide)
      simp only [total, val_add_small widthBound paramBound, val_add_small indexBound paramBound]
        at opened at_ inferred indices type np
      rw [sort] at inferred
      rw [type, Nat.add_comm, ← indices, ← np] at opened
      rw [Nat.add_comm, ← np] at at_ inferred
      refine ⟨_, _, _, u, opened, at_, ?_⟩
      simpa only [readTerm, binder, term, ConLeche.Expr.fvarTypeD] using inferred

/-- The clauses `formerTelescopes`, `originalMajors`, `formersTyped`,
`formersSort`, `opened` and `indices` of the relaxed certificate at one member. -/
structure MemberOk (source : Environment) (S₀ S₁ : StageBundle) (p : PublicBlock) (w : RelaxedWitness)
    (m : Member) : Prop where
  telescope : ∃ ds u, fieldPiSpine m.former.type = (ds, .sort u) ∧
    ds.length = p.original.numParams + m.numIndices
  major : ∃ dom body args,
    PiTail m.recursor.type (p.recPrefix + m.numIndices) (.pi dom body) ∧
    Spine dom (.const m.former.index
      (universes p.original.numUniverses p.original.large.toNat)) args ∧
    args.take p.original.numParams = leadingParams p.original.numParams (p.recPrefix + m.numIndices)
  typed : ∃ u, S₀.infer source 0 (encoded p m.former.type) (.sort u)
  sort : ∃ ds, (encoded p m.former.type).stripPis (p.original.numParams + m.numIndices) =
    some (ds, .sort w.sort)
  opened : ∃ body, ConLeche.openPisAtFvars p.original.numParams (encoded p m.former.type) 0 =
    some (w.params, body)
  indices : ∃ tfvs trest,
    ConLeche.openPisAtFvars (p.original.numParams + m.numIndices) (encoded p m.former.type) 0 =
      some (tfvs, trest) ∧
    ∀ i fv, (tfvs.drop p.original.numParams)[i]? = some fv →
      ∃ u, S₁.infer source (p.original.numParams + i) fv.fvarTypeD (.sort u)

/-- Opening `n` binders leaves `n` variables. -/
theorem open_length {n i : Nat} {e body : ConLeche.Expr} {fvs : List ConLeche.Expr}
    (opened : ConLeche.openPisAtFvars n e i = some (fvs, body)) : fvs.length = n := by
  induction n generalizing e i fvs body with
  | zero => cases opened; rfl
  | succ n ih =>
    cases e <;> simp only [ConLeche.openPisAtFvars, reduceCtorEq] at opened
    split at opened
    · next inner =>
      cases opened
      exact congrArg (· + 1) (ih inner)
    · cases opened

/-- The full prefix is the `indices` clause. A member without indices opens at
its parameters alone. -/
theorem IndexPrefix.clause {m : Member} {params : List ConLeche.Expr} {body : ConLeche.Expr}
    (all : IndexPrefix source S₁ p m m.numIndices)
    (opened : ConLeche.openPisAtFvars p.original.numParams (encoded p m.former.type) 0 = some (params, body)) :
    ∃ tfvs trest,
      ConLeche.openPisAtFvars (p.original.numParams + m.numIndices) (encoded p m.former.type) 0 =
        some (tfvs, trest) ∧
      ∀ i fv, (tfvs.drop p.original.numParams)[i]? = some fv →
        ∃ u, S₁.infer source (p.original.numParams + i) fv.fvarTypeD (.sort u) := by
  rcases Nat.eq_zero_or_pos m.numIndices with none | some
  · refine ⟨params, body, by rw [none]; exact opened, fun i fv hit => ?_⟩
    rw [List.drop_eq_nil_of_le (open_length opened).le] at hit
    simp at hit
  · obtain ⟨tfvs, trest, _, _, full, _⟩ := all 0 some
    refine ⟨tfvs, trest, full, fun i fv hit => ?_⟩
    rw [List.getElem?_drop] at hit
    have inside := (List.getElem?_eq_some_iff.mp hit).1
    rw [open_length full] at inside
    obtain ⟨tfvs', trest', fv', u, full', hit', typed⟩ := all i (by omega)
    cases Option.some.inj (full.symm.trans full')
    cases Option.some.inj (hit.symm.trans hit')
    exact ⟨u, typed⟩

/-- An array which reads as the first `n` of `top` variables stores them. -/
theorem leading_of_bvars {names : CoreSoundness.Names} {n top : Nat} {xs : List VLean.Expr}
    (length : xs.length = n)
    (bvars : xs.map (term names id) =
      (List.range (xs.map (term names id)).length).map fun i => ConLeche.Expr.bvar (top - 1 - i)) :
    xs = leadingParams n top := by
  subst length
  apply List.ext_getElem (by simp [leadingParams])
  intro i inside _
  have at_ := congrArg (·[i]?) bvars
  simp only [List.getElem?_map, List.length_map, List.getElem?_range inside, List.getElem?_eq_getElem inside,
    Option.map_some, Option.some.injEq] at at_
  simp only [leadingParams, List.getElem_map, List.getElem_range]
  generalize xs[i] = e at at_
  cases e <;> simp_all [term]

theorem npMemOk_of_request (set : Setting key params pvs heights traces events d b first p w)
    (typed₀ : Typed events d traces b first 0 source p.original.large S₀)
    (typed₁ : Typed events d traces b first 1 source p.original.large S₁)
    {t : F} (sent : Request events 403 [b, first, t]) :
    ∃ m, p.original.members[t.val]? = some m ∧ MemberOk source S₀ S₁ p w m := by
  obtain ⟨m, among, row, live, message⟩ :=
    provider_of_request set.store.batch (checkedBus set.checked (bus := 403) (rows := memberMembers)
      (by simp [buses])) (by decide) sent
  cases List.mem_singleton.mp among
  change [_, _, _] = _ at message
  simp only [total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl⟩ := message
  have store := set.store
  let names := levelNames p.original.large
  -- The entries of the member, its recursor and the header.
  obtain ⟨m, hit, slot, indices, _, type, typeR⟩ := set.member (live.request (bus := 226)
    (message := [c 56, c 77, c 342, c 295, c 166, c 163, c 368, c 377]) (by decide))
  have header := live.request (bus := 222) (message := [c 56, c 77, c 213, c 187, c 172, c 99, c 96, c 175,
    c 157, c 181, c 160, c 169, c 178, c 184, c 276, c 319, c 93, c 286]) (by decide)
  obtain ⟨_, np, _⟩ := set.block.header header
  obtain ⟨_, recPrefix, sort, _, _⟩ := set.entries.header header
  obtain ⟨parameters, _, shifted⟩ := set.entries.arrays (live.request (bus := 223)
    (message := [c 56, c 77, c 199, c 80, c 361, c 206, c 63, c 87, c 289, c 270, c 70, c 150, c 279, c 143])
    (by decide))
  have recType := set.entries.recursor (live.request (bus := 228)
    (message := [c 56, c 77, c 342, c 234, c 228, c 258, c 231, c 261, c 216, c 219]) (by decide)) hit
  simp only [total] at slot indices type typeR np recPrefix sort parameters shifted recType
  have niB := live.natBound (col := 166) (by decide)
  have npB := live.natBound (col := 172) (by decide)
  have rpB := live.natBound (col := 276) (by decide)
  have width : (cell row.cur 166 + cell row.cur 172).val = p.original.numParams + m.numIndices := by
    rw [val_add_small niB npB, ← indices, ← np, Nat.add_comm]
  have depth : (cell row.cur 166 + cell row.cur 276).val = p.recPrefix + m.numIndices := by
    rw [val_add_small niB rpB, ← indices, ← recPrefix, Nat.add_comm]
  -- The telescope of the former.
  have telescope := Tele.npPiAll_of_request store set.helpers.piAll set.helpers.concat names
    (live.request (bus := 201) (message := [c 368, c 166 +ₑ c 172, c 345, c 352]) (by decide))
  obtain ⟨u, telSort⟩ := sort_at store live names (start := 352) (by decide) (by decide)
  -- The major premise of the recursor.
  have tail := Judgment.Projection.readsPiTail store set.helpers.tail
    (live.request (bus := 105) (message := [c 261, c 166 +ₑ c 276, c 102]) (by decide))
  have spine := Spine.readsSpine store set.helpers.spine
    (live.request (bus := 15) (message := [c 118, c 127, c 111]) (by decide))
  have taken := ArrayOps.takeReads store set.helpers.take set.helpers.concat
    (live.request (bus := 197) (message := [c 111, c 172, c 136]) (by decide))
  have bvars := (Tele.npBvarSeq_of_request store set.helpers.bvarSeq names
    (live.request (bus := 205) (message := [c 136, c 166 +ₑ c 276]) (by decide))).2
  have leadLength := (Occur.array_length store live (start := 136) (by decide)).1
  rw [show cell row.cur (136 + 4) = cell row.cur 172 from
    live.column (col := 140) (rhs := c 172) (by decide), ← np] at leadLength
  read_node 6 at 102 with store, live as major
  rw [show cell row.cur 104 = cell row.cur 118 from live.column (rhs := c 118) (by decide)] at major
  read_node 3 at 127 with store, live as head
  rw [show cell row.cur 129 = cell row.cur 295 from live.column (rhs := c 295) (by decide),
    show cell row.cur 130 = cell row.cur 289 from live.column (rhs := c 289) (by decide), shifted, ← slot] at head
  -- The typing, the sort and the opened parameters of the former.
  have inferred := typed₀.infer (live.request (bus := 253)
    (message := [c 56, c 77, k 0, c 386, k 0, c 377, c 389]) (by decide))
  obtain ⟨v, typedSort⟩ := sort_at store live names (start := 389) (by decide) (by decide)
  have strip := Tele.npStrip_of_request store set.helpers.strip set.helpers.concat names
    (live.request (bus := 199) (message := [c 377, c 166 +ₑ c 172, c 335, c 326]) (by decide))
  read_node 2 at 326 with store, live as result
  rw [show cell row.cur 328 = cell row.cur 319 from live.column (rhs := c 319) (by decide)] at result
  have opened := Tele.npOpen_of_request store set.helpers.opened set.helpers.concat set.helpers.one names
    (live.request (bus := 202) (message := [c 377, c 172, k 0, c 199, c 190]) (by decide))
  have indexed := npMemIdx_of_request set typed₁
    (live.request (bus := 404) (message := [c 56, c 77, c 342, c 166]) (by decide)) m hit
  simp only [total] at telescope tail spine taken bvars inferred strip opened indexed
  rw [width] at telescope strip
  rw [depth] at tail bvars
  rw [typeR, typedSort] at inferred
  rw [typeR, readTerm, result, term, ← sort] at strip
  rw [typeR, ← np, ← parameters] at opened
  rw [← indices] at indexed
  refine ⟨m, hit, ?_, ?_, ⟨v, inferred⟩, ⟨_, strip⟩, ⟨_, opened⟩, indexed.clause opened⟩
  · obtain ⟨binders, count⟩ := telescope
    rw [readTerm, ← type, piBinders_term, telSort] at binders
    obtain ⟨domains, result⟩ := Prod.mk.inj binders
    obtain ⟨u', final⟩ := sort_of_term result
    refine ⟨(fieldPiSpine m.former.type).1, u', by rw [← final], ?_⟩
    rw [count, ← domains, List.length_map]
  · rw [major, ← recType] at tail
    rw [head] at spine
    refine ⟨_, _, _, tail, spine, ?_⟩
    rw [np, ← taken, ← np]
    exact leading_of_bvars leadLength bvars

end VLean.K.Nested.SealMembers
