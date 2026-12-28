import Proof.K.Nested.Iota.Rows

/-! `NpFire`: the firing mode of the rules of one recursor. -/

set_option autoImplicit false
namespace VLean.K.Nested.Iota
open Swirl Expressions
open CoreSoundness (Names term level)
open Compare (Setting UnitRequest)
open Judgment.Normal (Active provider_of_request)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The firing mode `recFire` computes for a recursor, as the three result
columns state it. -/
def FireMeaning (names : Names) (d : Decoders) (traces : List (Option Trace)) (sh : ConLeche.BlockShape)
    (r nested lvls pins : F) : Prop :=
  ∃ rc, sh.recs[r.val]? = some rc ∧
    ((nested = 0 ∧ ConLeche.recFire sh rc = .plain) ∨
      (nested = 1 ∧ ConLeche.recFire sh rc =
        .nested (readLvls names traces lvls) (readTerms names d traces pins)))

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {names : Names} {sh : ConLeche.BlockShape} {pre large : Nat}
  {find : ConLeche.Name → Option ConLeche.ConstantInfo} {annotations : Nat → Option Nat}

theorem npFire_of_request (set : Setting key params pvs heights traces events d)
    (checked : checkInventory key = true) (look : Lookups events d traces names)
    {b first i nested lvls pins : F}
    (block : BlockReads events d traces names b first sh pre large find annotations)
    (sent : UnitRequest events 385 [b, first, i, nested, lvls, pins]) :
    FireMeaning names d traces sh i nested lvls pins := by
  obtain ⟨m, among, r, live, message⟩ :=
    provider_of_request set.store.batch (checkedBus checked (rows := fireMembers) (by simp [buses]))
      (by decide : 385 ≠ 2) sent
  simp only [fireMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl | rfl
  · change [cell r.cur 45, cell r.cur 55, cell r.cur 125, 0, 0, 0] = _ at message
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    obtain ⟨rc, found, _, _, target, _⟩ := block.recursor (live.request (bus := 228)
      (message := [c 45, c 55, c 125, c 128, c 119, c 152, c 122, c 155, c 52, c 58]) (by decide))
    obtain ⟨_, members, _⟩ := block.header (live.request (bus := 222)
      (message := [c 45, c 55, c 103, c 100, c 85, c 73, c 70, c 88, c 76, c 94, c 79, c 82, c 91,
        c 97, c 106, c 112, c 67, c 109]) (by decide))
    have lt := lt_at live (x := cell r.cur 152) (y := cell r.cur 70) (lo := 164) (hi := 165)
      (e := (k (-1) +ₑ c 70) +ₑ (c 152 *ₑ k (-1))) (live.natBound (col := 152) (by decide)) (by decide)
      (by simp only [total]; grind)
    simp only [total] at target members
    exact ⟨rc, found, .inl ⟨rfl, by rw [ConLeche.recFire, ite_eq_left (by omega)]⟩⟩
  · change [cell r.cur 52, cell r.cur 87, cell r.cur 196, 1, cell r.cur 238, cell r.cur 182] = _ at message
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    obtain ⟨rc, found, prefix_, major, target, _, type⟩ := block.recursor (live.request (bus := 228)
      (message := [c 52, c 87, c 196, c 202, c 176, c 226, c 179, c 229, c 68, c 90]) (by decide))
    obtain ⟨_, members, recPrefix⟩ := block.header (live.request (bus := 222)
      (message := [c 52, c 87, c 135, c 132, c 117, c 105, c 102, c 120, c 108, c 126, c 111, c 114,
        c 123, c 129, c 138, c 144, c 99, c 141]) (by decide))
    have outside := le_at live (x := cell r.cur 102) (y := cell r.cur 226) (lo := 244) (hi := 245)
      (e := (c 102 *ₑ k (-1)) +ₑ c 226) (live.natBound (col := 102) (by decide)) (by decide)
      (by simp only [total]; grind)
    have strip := look.strip (live.request (bus := 199)
      (message := [c 229, (c 138 +ₑ c 176), c 189, c 59]) (by decide))
    obtain ⟨body, pi⟩ := forall_at set names live (start := 59) (x := 71) (by decide) (by decide) (by decide)
    obtain ⟨headFn, args⟩ := look.spine (live.request (bus := 15) (message := [c 71, c 151, c 45]) (by decide))
    have head := const_at set names live (start := 151) (us := 238) (by decide) (by decide) (by decide)
    have kept := look.take (live.request (bus := 197) (message := [c 45, c 173, c 160]) (by decide))
    have dropped := look.drop (live.request (bus := 175)
      (message := [k 4, c 176, k 0, k 0, c 80, c 167, c 160, c 182]) (by decide))
    obtain ⟨len, lenBound⟩ := terms_length set names live (start := 45) (by decide)
    have count := truncated_at live (len := 49) (n := 176) (out := 173) (short := 199) (long := 246)
      (both := 247) (lo := 248) (hi := 249) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (live.natBound (col := 173) (by decide)) (live.natBound (col := 176) (by decide)) lenBound
    simp only [total] at target members type recPrefix major strip headFn args kept dropped
    rw [val_add (live.natBound (col := 138) (by decide)) (live.natBound (col := 176) (by decide)),
      recPrefix, ← major, ← type, pi] at strip
    refine ⟨rc, found, .inr ⟨rfl, ?_⟩⟩
    have width : rc.mI - rc.rP = (cell r.cur 176).val := by omega
    simp only [ConLeche.recFire, ite_eq_right (show ¬ rc.tgt < sh.k by omega), strip, headFn, head,
      args, width, dropped, kept, count, len]
  · change [cell r.cur 45, cell r.cur 62, cell r.cur 135, 0, 0, 0] = _ at message
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    obtain ⟨rc, found, prefix_, major, target, _, type⟩ := block.recursor (live.request (bus := 228)
      (message := [c 45, c 62, c 135, c 147, c 126, c 171, c 129, c 174, c 52, c 65]) (by decide))
    obtain ⟨_, _, recPrefix⟩ := block.header (live.request (bus := 222)
      (message := [c 45, c 62, c 110, c 107, c 92, c 80, c 77, c 95, c 83, c 101, c 86, c 89, c 98,
        c 104, c 113, c 119, c 74, c 116]) (by decide))
    obtain ⟨binders, count⟩ := look.piAll (live.request (bus := 201)
      (message := [c 174, c 132, c 55, c 138]) (by decide))
    have sum := val_add (live.natBound (col := 113) (by decide)) (live.natBound (col := 126) (by decide))
    have fewer := lt_at live (x := cell r.cur 132) (y := cell r.cur 113 + cell r.cur 126)
      (lo := 185) (hi := 186) (e := ((k (-1) +ₑ c 113) +ₑ c 126) +ₑ (c 132 *ₑ k (-1)))
      (live.natBound (col := 132) (by decide)) (by decide) (by simp only [total]; grind)
    simp only [total] at type recPrefix major binders count
    have none : rc.cvR.type.stripPis rc.mI = none :=
      stripPis_short _ _ (by rw [type, binders]; dsimp only; omega)
    refine ⟨rc, found, .inl ⟨rfl, ?_⟩⟩
    simp only [ConLeche.recFire, none, ite_self]
  · change [cell r.cur 45, cell r.cur 64, cell r.cur 141, 0, 0, 0] = _ at message
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    obtain ⟨rc, found, prefix_, major, target, _, type⟩ := block.recursor (live.request (bus := 228)
      (message := [c 45, c 64, c 141, c 144, c 128, c 168, c 131, c 171, c 61, c 67]) (by decide))
    obtain ⟨_, _, recPrefix⟩ := block.header (live.request (bus := 222)
      (message := [c 45, c 64, c 112, c 109, c 94, c 82, c 79, c 97, c 85, c 103, c 88, c 91, c 100,
        c 106, c 115, c 121, c 76, c 118]) (by decide))
    have strip := look.strip (live.request (bus := 199)
      (message := [c 171, (c 115 +ₑ c 128), c 134, c 52]) (by decide))
    have other := Compare.not_forall set names live (start := 52) (by decide)
      (Occur.excluded_of_live live (start := 52) (tag := 6) (flag := 182) (by decide))
    simp only [total] at type recPrefix major strip
    rw [val_add (live.natBound (col := 115) (by decide)) (live.natBound (col := 128) (by decide)),
      recPrefix, ← major, ← type] at strip
    refine ⟨rc, found, .inl ⟨rfl, ?_⟩⟩
    simp only [ConLeche.recFire, strip]
    split
    · rfl
    · split
      · next same => exact absurd (congrArg Prod.snd (Option.some.inj same)) (other _ _)
      · rfl
  · change [cell r.cur 52, cell r.cur 80, cell r.cur 166, 0, 0, 0] = _ at message
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    obtain ⟨rc, found, prefix_, major, target, _, type⟩ := block.recursor (live.request (bus := 228)
      (message := [c 52, c 80, c 166, c 169, c 153, c 193, c 156, c 196, c 68, c 83]) (by decide))
    obtain ⟨_, _, recPrefix⟩ := block.header (live.request (bus := 222)
      (message := [c 52, c 80, c 128, c 125, c 110, c 98, c 95, c 113, c 101, c 119, c 104, c 107,
        c 116, c 122, c 131, c 137, c 92, c 134]) (by decide))
    have strip := look.strip (live.request (bus := 199)
      (message := [c 196, (c 131 +ₑ c 153), c 159, c 59]) (by decide))
    obtain ⟨body, pi⟩ := forall_at set names live (start := 59) (x := 71) (by decide) (by decide) (by decide)
    obtain ⟨headFn, _⟩ := look.spine (live.request (bus := 15) (message := [c 71, c 144, c 45]) (by decide))
    have other := not_const set names live (start := 144) (by decide)
      (Occur.excluded_of_live live (start := 144) (tag := 3) (flag := 207) (by decide))
    simp only [total] at type recPrefix major strip headFn
    rw [val_add (live.natBound (col := 131) (by decide)) (live.natBound (col := 153) (by decide)),
      recPrefix, ← major, ← type, pi] at strip
    refine ⟨rc, found, .inl ⟨rfl, ?_⟩⟩
    simp only [ConLeche.recFire, strip, headFn]
    split
    · rfl
    · match same : readTerm names d traces (cell r.cur 144) with
      | .const n us => exact absurd same (other n us)
      | .bvar _ | .fvar _ _ | .sort _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _
      | .proj _ _ _ => rfl

end VLean.K.Nested.Iota
