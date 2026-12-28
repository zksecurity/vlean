import Proof.K.LevelSubstitution.Levels

/-! Interpretation of bus 111. In the snoc case the unit store openings
identify the two prefixes and the two final entries. -/

set_option autoImplicit false
namespace VLean.K.LevelSubstitution
open Swirl Core Expressions Abstraction
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame}

private theorem arrayView (batch : Batch key params pvs heights traces events)
    (inv : Arrays.checkInventory key = true) {start : Nat}
    (sent : ((6, L.cols r.cur start 6), (1 : F)) ∈ events) :
    Arrays.View .level traces (cell r.cur start) (cell r.cur (start+1)) (cell r.cur (start+2))
      (cell r.cur (start+3)) (cell r.cur (start+4)) :=
  Arrays.view batch inv (tail := [cell r.cur (start+5)]) sent

private theorem nilShape {id tag prior entry len : F}
    (v : Arrays.View .level traces id tag prior entry len) (off : tag = 0) :
    Arrays.readLevels traces id = [] := by
  rcases v.cases with ⟨_, nil⟩ | ⟨on, _⟩
  · simp [Arrays.readLevels, nil]
  · exact absurd (off.symm.trans on) (by decide)

private theorem snocShape {id tag prior entry len : F}
    (v : Arrays.View .level traces id tag prior entry len) (on : tag = 1) :
    prior.val < id.val ∧
      Arrays.readLevels traces id = Arrays.readLevels traces prior ++ [Levels.read traces entry] := by
  rcases v.cases with ⟨off, _⟩ | ⟨_, lt, snoc⟩
  · exact absurd (off.symm.trans on) (by decide)
  · exact ⟨lt, by simp [Arrays.readLevels, snoc]⟩

private theorem readNil (batch : Batch key params pvs heights traces events)
    (inv : Arrays.checkInventory key = true) (h : Active arrayNil params events r) :
    let a := cell r.cur
    LInstAS (Arrays.readLevels traces (a 7)) (Arrays.readLevels traces (a 1))
      (Arrays.readLevels traces (a 13)) := by
  let a := cell r.cur
  have src := arrayView batch inv (start := 7) (h.recordAt (bus := 6) (by decide) h.live)
  have dst := arrayView batch inv (start := 13) (h.recordAt (bus := 6) (by decide) h.live)
  have srcNil := nilShape src (h.column (rhs := k 0) (by decide) h.live)
  have dstNil := nilShape dst (h.column (rhs := k 0) (by decide) h.live)
  change LInstAS (Arrays.readLevels traces (a 7)) _ (Arrays.readLevels traces (a 13))
  rw [srcNil, dstNil]
  exact .linstas_nil _

private def BelowArray (traces : List (Option Trace)) (events : List Event) (parent : F) : Prop :=
  ∀ {src us dst : F}, src.val < parent.val → ((111, [src, us, dst]), (1 : F)) ∈ events →
    LInstAS (Arrays.readLevels traces src) (Arrays.readLevels traces us) (Arrays.readLevels traces dst)

private theorem readSnoc (batch : Batch key params pvs heights traces events)
    (inv : Arrays.checkInventory key = true) (levels : ReadsLInstLS (Arrays.withLevels d traces) events)
    (h : Active arraySnoc params events r) (ih : BelowArray traces events (cell r.cur 33)) :
    let a := cell r.cur
    LInstAS (Arrays.readLevels traces (a 33)) (Arrays.readLevels traces (a 27))
      (Arrays.readLevels traces (a 39)) := by
  let a := cell r.cur
  have src := arrayView batch inv (start := 33) (h.recordAt (bus := 6) (by decide) h.live)
  have dst := arrayView batch inv (start := 39) (h.recordAt (bus := 6) (by decide) h.live)
  have st : a 34 = 1 := h.column (rhs := k 1) (by decide) h.live
  have sp : a 35 = a 1 := h.column (rhs := c 1) (by decide) h.live
  have se : a 36 = a 13 := h.column (rhs := c 13) (by decide) h.live
  have dt : a 40 = 1 := h.column (rhs := k 1) (by decide) h.live
  have dp : a 41 = a 7 := h.column (rhs := c 7) (by decide) h.live
  have de : a 42 = a 20 := h.column (rhs := c 20) (by decide) h.live
  change Arrays.View .level traces (a 33) (a 34) (a 35) (a 36) (a 37) at src
  change Arrays.View .level traces (a 39) (a 40) (a 41) (a 42) (a 43) at dst
  rw [sp, se] at src
  rw [dp, de] at dst
  obtain ⟨lt, source⟩ := snocShape src st
  have target := (snocShape dst dt).2
  have prefixes := ih lt (h.requestAt (bus := 111) (msg := [c 1, c 27, c 7]) (by decide) h.live)
  have entry := levels (h.requestAt (bus := 110) (msg := [c 13, c 27, c 20]) (by decide) h.live)
  change LInstAS (Arrays.readLevels traces (a 33)) _ (Arrays.readLevels traces (a 39))
  rw [source, target]
  exact .linstas_snoc _ _ _ _ _ prefixes entry

theorem readsLInstAS (batch : Batch key params pvs heights traces events)
    (inv : checkBus key 111 arrayLayouts = true) (arrays : Arrays.checkInventory key = true)
    (levels : ReadsLInstLS (Arrays.withLevels d traces) events) :
    ReadsLInstAS (Arrays.withLevels d traces) events := by
  intro src us dst sent
  change LInstAS (Arrays.readLevels traces src) (Arrays.readLevels traces us) (Arrays.readLevels traces dst)
  induction rank : src.val using Nat.strong_induction_on generalizing src us dst with
  | ind _ ih =>
    have below : BelowArray traces events src := by
      intro child args result lt req
      exact ih _ (rank ▸ lt) req rfl
    obtain ⟨l, mem, r, h, fields⟩ := Abstraction.receive batch (by decide) inv sent
    simp only [arrayLayouts, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;>
      simp only [arrayNil, arraySnoc, layout, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        at fields <;>
      obtain ⟨rfl, rfl, rfl⟩ := fields
    · exact readNil batch arrays h
    · exact readSnoc batch arrays levels h below

end VLean.K.LevelSubstitution
