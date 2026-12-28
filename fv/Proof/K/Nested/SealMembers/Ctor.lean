import Proof.K.Nested.SealMembers.Member

/-! NpCtorOk: one constructor of an original member. -/

set_option autoImplicit false
namespace VLean.K.Nested.SealMembers
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Normal (provider_of_request)
open CoreSoundness (term level spineAgreement)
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
  {source : Environment} {S₁ : StageBundle}

/-- The constructor behind an entry, with the readings of its two types. -/
theorem Setting.ctor (set : Setting key params pvs heights traces events d b first p w)
    {t j slot nf ty tyR : F} (sent : Request events 227 [b, first, t, j, slot, nf, ty, tyR]) :
    ∃ m x, p.original.members[t.val]? = some m ∧ m.ctors[j.val]? = some x ∧
      x.numFields = nf.val ∧ x.type = readExpr d traces ty ∧
      readTerm (levelNames p.original.large) d traces tyR = encoded p x.type := by
  obtain ⟨m, x, hit, hitCtor, _, fields, type⟩ := set.block.constructors sent
  have small := ctor_bound set.bounds hit hitCtor
  refine ⟨m, x, hit, hitCtor, fields, type, ?_⟩
  rw [type] at small ⊢
  exact shifted_type small (set.entries.ctor sent)

/-- The clauses `ctorHeads` and `ctors` of the relaxed certificate at one
constructor. -/
structure CtorOk (source : Environment) (S₁ : StageBundle) (p : PublicBlock) (w : RelaxedWitness)
    (m : Member) (x : Constructor) : Prop where
  head : ∃ body args, PiTail x.type (p.original.numParams + x.numFields) body ∧
    Spine body (.const m.former.index (universes p.original.numUniverses 0)) args
  cert : CtorCertAt source S₁ (shape p w.sort) (Tables.memberShape p m)
    (encodeConstant (formals p.original.numUniverses) x.toConstant) x.numFields

theorem npCtorOk_of_request (set : Setting key params pvs heights traces events d b first p w)
    (typed₁ : Typed events d traces b first 1 source p.original.large S₁)
    (fields : FieldReads events d traces b first source p.original.large S₁)
    {t j : F} (sent : Request events 405 [b, first, t, j]) :
    ∃ m x, p.original.members[t.val]? = some m ∧ m.ctors[j.val]? = some x ∧
      CtorOk source S₁ p w m x := by
  obtain ⟨m, among, row, live, message⟩ :=
    provider_of_request set.store.batch (checkedBus set.checked (bus := 405) (rows := ctorMembers)
      (by simp [buses])) (by decide) sent
  cases List.mem_singleton.mp among
  change [_, _, _, _] = _ at message
  simp only [total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl, rfl⟩ := message
  have store := set.store
  let names := levelNames p.original.large
  -- The entries of the constructor, its member and the header.
  obtain ⟨m, x, hit, hitCtor, nFields, type, typeR⟩ := set.ctor (live.request (bus := 227)
    (message := [c 56, c 119, c 398, c 163, c 70, c 195, c 94, c 103]) (by decide))
  obtain ⟨m', hit', slot, indices, _, _, formerR⟩ := set.member (live.request (bus := 226)
    (message := [c 56, c 119, c 398, c 328, c 198, c 192, c 408, c 417]) (by decide))
  cases Option.some.inj (hit'.symm.trans hit)
  have header := live.request (bus := 222) (message := [c 56, c 119, c 300, c 219, c 204, c 169, c 166, c 207,
    c 186, c 213, c 189, c 201, c 210, c 216, c 309, c 352, c 160, c 319]) (by decide)
  obtain ⟨_, np, large⟩ := set.block.header header
  obtain ⟨_, _, sort, isProp, _⟩ := set.entries.header header
  obtain ⟨_, plain, shifted⟩ := set.entries.arrays (live.request (bus := 223)
    (message := [c 56, c 119, c 286, c 147, c 401, c 293, c 63, c 154, c 322, c 303, c 112, c 179, c 312, c 172])
    (by decide))
  simp only [total] at nFields type typeR slot indices formerR np large sort isProp plain shifted
  have nfB := live.natBound (col := 195) (by decide)
  have niB := live.natBound (col := 198) (by decide)
  have npB := live.natBound (col := 204) (by decide)
  have width : (cell row.cur 195 + cell row.cur 204).val = p.original.numParams + x.numFields := by
    rw [val_add_small nfB npB, ← nFields, ← np, Nat.add_comm]
  have arity : (cell row.cur 198 + cell row.cur 204).val = p.original.numParams + m.numIndices := by
    rw [val_add_small niB npB, ← indices, ← np, Nat.add_comm]
  -- The result of the stored type.
  have tail := Judgment.Projection.readsPiTail store set.helpers.tail
    (live.request (bus := 105) (message := [c 94, c 195 +ₑ c 204, c 129]) (by decide))
  have rawSpine := Spine.readsSpine store set.helpers.spine
    (live.request (bus := 15) (message := [c 129, c 138, c 122]) (by decide))
  read_node 3 at 138 with store, live as rawHead
  rw [show cell row.cur 140 = cell row.cur 328 from live.column (rhs := c 328) (by decide),
    show cell row.cur 141 = cell row.cur 154 from live.column (rhs := c 154) (by decide), plain, ← slot] at rawHead
  -- The type and its telescope.
  have inferred := typed₁.infer (live.request (bus := 253)
    (message := [c 56, c 119, k 1, c 426, k 0, c 103, c 429]) (by decide))
  obtain ⟨u, typedSort⟩ := sort_at store live names (start := 429) (by decide) (by decide)
  have strip := Tele.npStrip_of_request store set.helpers.strip set.helpers.concat names
    (live.request (bus := 199) (message := [c 103, c 195 +ₑ c 204, c 384, c 366]) (by decide))
  have stripSpine := spineAgreement names id _ _ _ (Spine.readsSpine store set.helpers.spine
    (live.request (bus := 15) (message := [c 366, c 375, c 359]) (by decide)))
  read_node 3 at 375 with store, live as stripHead
  rw [show cell row.cur 377 = cell row.cur 328 from live.column (rhs := c 328) (by decide),
    show cell row.cur 378 = cell row.cur 322 from live.column (rhs := c 322) (by decide), shifted, ← slot] at stripHead
  have stripLength := (Occur.array_length store live (start := 359) (by decide)).1
  rw [show cell row.cur (359 + 4) = cell row.cur 198 + cell row.cur 204 from
    live.column (col := 363) (rhs := c 198 +ₑ c 204) (by decide), arity] at stripLength
  have stripTake := ArrayOps.takeReads store set.helpers.take set.helpers.concat
    (live.request (bus := 197) (message := [c 359, c 204, c 391]) (by decide))
  have bvars := Tele.npBvarSeq_structPsAt_of_request store set.helpers.bvarSeq names
    (live.request (bus := 205) (message := [c 391, c 195 +ₑ c 204]) (by decide))
  -- The opened type.
  have opened₁ := Tele.npOpen_of_request store set.helpers.opened set.helpers.concat set.helpers.one names
    (live.request (bus := 202) (message := [c 103, c 204, k 0, c 245, c 261]) (by decide))
  have opened₂ := Tele.npOpen_of_request store set.helpers.opened set.helpers.concat set.helpers.one names
    (live.request (bus := 202) (message := [c 417, c 204, k 0, c 245, c 270]) (by decide))
  have opened₃ := Tele.npOpen_of_request store set.helpers.opened set.helpers.concat set.helpers.one names
    (live.request (bus := 202) (message := [c 261, c 195, c 204, c 279, c 252]) (by decide))
  have openSpine := spineAgreement names id _ _ _ (Spine.readsSpine store set.helpers.spine
    (live.request (bus := 15) (message := [c 252, c 229, c 222]) (by decide)))
  read_node 3 at 229 with store, live as openHead
  rw [show cell row.cur 231 = cell row.cur 328 from live.column (rhs := c 328) (by decide),
    show cell row.cur 232 = cell row.cur 322 from live.column (rhs := c 322) (by decide), shifted, ← slot] at openHead
  have openLength := (Occur.array_length store live (start := 222) (by decide)).1
  rw [show cell row.cur (222 + 4) = cell row.cur 198 + cell row.cur 204 from
    live.column (col := 226) (rhs := c 198 +ₑ c 204) (by decide), arity] at openLength
  have openTake := ArrayOps.takeReads store set.helpers.take set.helpers.concat
    (live.request (bus := 197) (message := [c 222, c 204, c 245]) (by decide))
  have openDrop := Tele.npDropL_of_request store set.helpers.drop set.helpers.concat
    (live.request (bus := 198) (message := [c 222, c 204, c 238]) (by decide))
  have sorts := live.request (bus := 293)
    (message := [c 56, c 119, k 1, c 160, c 169, c 352, c 204, c 279, c 238, k 0]) (by decide)
  simp only [total] at tail rawSpine inferred strip stripSpine stripTake bvars opened₁ opened₂ opened₃
  simp only [total] at openSpine openTake openDrop
  simp only [List.map_cons, List.map_nil, total] at sorts
  rw [width] at tail strip bvars
  rw [show (0 : F).val = 0 from rfl] at inferred opened₁ opened₂
  rw [typeR] at inferred strip opened₁
  rw [formerR] at opened₂
  rw [← np] at stripTake opened₁ opened₂ opened₃ openTake openDrop
  rw [← nFields] at opened₃
  have constant : term names id (.const m.former.index
      (universes p.original.numUniverses p.original.large.toNat)) =
      .const (indexNames.constant m.former.index) ((formals p.original.numUniverses).map .param) := by
    rw [term, level_universes]
    rfl
  rw [stripHead, constant] at stripSpine
  rw [openHead, constant] at openSpine
  have lps : (shape p w.sort).lps = formals p.original.numUniverses := Tables.shape_lps hit
  have leading : (readTerms names d traces (cell row.cur 391)).length = p.original.numParams := by
    rw [List.length_map, stripTake, List.length_take, stripLength]
    omega
  rw [leading, Nat.add_sub_cancel_left] at bvars
  have parameters : readTerms names d traces (cell row.cur 245) =
      (readTerms names d traces (cell row.cur 222)).take p.original.numParams := by
    rw [readTerms, openTake, List.map_take]
  have indexArgs : readTerms names d traces (cell row.cur 238) =
      (readTerms names d traces (cell row.cur 222)).drop p.original.numParams := by
    rw [readTerms, openDrop, List.map_drop]
  have sorted := fields (isProp := (shape p w.sort).isProp) (elim := p.original.large) (by
    rw [isProp, show cell row.cur 169 = Occur.bit p.original.large from
      Fin.ext (by rw [← large]; cases p.original.large <;> rfl)] at sorts
    exact sorts)
  rw [← np, ← sort, indexArgs] at sorted
  rw [← type] at tail
  rw [rawHead] at rawSpine
  refine ⟨m, x, hit, hitCtor, ⟨_, _, tail, rawSpine⟩, ⟨u, ?_⟩, ⟨_, _, strip, ?_, ?_, ?_⟩,
    _, _, _, _, _, opened₁, opened₂, opened₃, ?_, ?_, ?_, ?_⟩
  · rw [← typedSort]; exact inferred
  · rw [lps]; exact stripSpine.1
  · rw [stripSpine.2, List.length_map, stripLength]; rfl
  · rw [stripSpine.2, ← List.map_take]
    exact (congrArg (List.map (term names id)) stripTake).symm.trans bvars
  · rw [lps]; exact openSpine.1
  · rw [openSpine.2]; exact parameters.symm
  · rw [openSpine.2, List.length_map, openLength]; rfl
  · rw [openSpine.2]; exact sorted

end VLean.K.Nested.SealMembers
