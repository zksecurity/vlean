import Proof.K.LevelSubstitution.Expressions

/-! Interpretation of bus 110 using the level store and bus 9 lookup.
The remaining inputs are the two simplifying constructors, on buses
113 and 114 of the checked batch. -/

set_option autoImplicit false
namespace VLean.K.LevelSubstitution
open Swirl Core Expressions Abstraction
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

def ReadsLMaxS (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {a b out : F}, ((113, [a, b, out]), (1 : F)) ∈ events →
    LMaxS (Levels.read traces a) (Levels.read traces b) (Levels.read traces out)

def ReadsLIMaxS (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {a b out : F}, ((114, [a, b, out]), (1 : F)) ∈ events →
    LIMaxS (Levels.read traces a) (Levels.read traces b) (Levels.read traces out)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame}

def LevelRequest (events : List Event) (r : Frame) (start : Nat) : Prop :=
  ((4, L.cols r.cur start 7), (1 : F)) ∈ events

def levelCtor (read : F → Level) (tag x y : F) : Level :=
  match tag.val with
  | 1 => .param x.val
  | 2 => .succ (read x)
  | 3 => .max (read x) (read y)
  | 4 => .imax (read x) (read y)
  | _ => .zero

structure LevelView (traces : List (Option Trace)) (id tag x y bound pos : F) : Prop where
  shape : Levels.read traces id = levelCtor (Levels.read traces) tag x y
  lpb : lpb (Levels.read traces id) = bound.val
  small : bound.val < 2 ^ 28
  positive : pos = if positive (Levels.read traces id) then 1 else 0

theorem levelView (batch : Batch key params pvs heights traces events)
    (inv : Levels.checkAir key = true) {id tag x y bound zero pos : F}
    (sent : ((4, [id, tag, x, y, bound, zero, pos]), (1 : F)) ∈ events) :
    LevelView traces id tag x y bound pos := by
  obtain ⟨s, trace, j, bus, found⟩ := batch.lookup (.inr rfl) sent
  have hs : s = .level := by cases s <;> simp [Stores.Store.bus] at bus ⊢
  subst s
  have den := Arrays.levels batch inv trace j id _ found
  have eq := (Levels.record_of_read found).2
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨ht, hx, hy, hb, _, hp⟩ := eq
  have attr := Arrays.level_lpb batch inv found
  refine ⟨?_, attr.1, attr.2, hp.trans den.positive⟩
  rw [ht, hx, hy]
  cases den.constructor <;> simp_all [levelCtor]

theorem levelAt (batch : Batch key params pvs heights traces events) (inv : Levels.checkAir key = true)
    {start : Nat} (sent : LevelRequest events r start) :
    LevelView traces (cell r.cur start) (cell r.cur (start+1)) (cell r.cur (start+2))
      (cell r.cur (start+3)) (cell r.cur (start+4)) (cell r.cur (start+6)) :=
  levelView batch inv sent

private def BelowLevel (traces : List (Option Trace)) (events : List Event) (parent : F) : Prop :=
  ∀ {src us dst : F}, sizeOf (Levels.read traces src) < sizeOf (Levels.read traces parent) →
    ((110, [src, us, dst]), (1 : F)) ∈ events →
    LInstLS (Levels.read traces src) (Arrays.readLevels traces us) (Levels.read traces dst)

private theorem readSkipLevel (batch : Batch key params pvs heights traces events)
    (inv : Levels.checkAir key = true) (h : Active levelSkip params events r) :
    let a := cell r.cur
    LInstLS (Levels.read traces (a 1)) (Arrays.readLevels traces (a 8)) (Levels.read traces (a 1)) := by
  have src : LevelRequest events r 1 := h.recordAt (bus := 4) (by decide) h.live
  have attr := (levelAt batch inv src).lpb
  have zero : cell r.cur 5 = 0 := h.column (rhs := k 0) (by decide) h.live
  rw [zero] at attr
  exact .linstls_skip _ _ attr

private theorem readParam (batch : Batch key params pvs heights traces events)
    (inv : Levels.checkAir key = true) (arrays : Arrays.checkInventory key = true)
    (get : Arrays.checkGet key = true) (h : Active levelParam params events r) :
    let a := cell r.cur
    LInstLS (Levels.read traces (a 4)) (Arrays.readLevels traces (a 18)) (Levels.read traces (a 11)) := by
  let a := cell r.cur
  have src : LevelRequest events r 4 := h.recordAt (bus := 4) (by decide) h.live
  have tag : a 5 = 1 := h.column (rhs := k 1) (by decide) h.live
  have index : a 6 = a 1 := h.column (rhs := c 1) (by decide) h.live
  have shape : Levels.read traces (a 4) = .param (a 1).val := by
    simpa [a, levelCtor, tag, index] using (levelAt batch inv src).shape
  have entry := Arrays.lget batch arrays get
    (h.requestAt (bus := 9) (msg := [c 18, c 1, c 11]) (by decide) h.live)
  change LInstLS (Levels.read traces (a 4)) _ _
  rw [shape]
  exact .linstls_param _ _ _ entry

private theorem readSucc (batch : Batch key params pvs heights traces events)
    (inv : Levels.checkAir key = true) (h : Active levelSucc params events r)
    (ih : BelowLevel traces events (cell r.cur 15)) :
    let a := cell r.cur
    LInstLS (Levels.read traces (a 15)) (Arrays.readLevels traces (a 29)) (Levels.read traces (a 22)) := by
  let a := cell r.cur
  let u := Levels.read traces
  have src : LevelRequest events r 15 := h.recordAt (bus := 4) (by decide) h.live
  have dst : LevelRequest events r 22 := h.recordAt (bus := 4) (by decide) h.live
  have st : a 16 = 2 := h.column (rhs := k 2) (by decide) h.live
  have sx : a 17 = a 1 := h.column (rhs := c 1) (by decide) h.live
  have dt : a 23 = 2 := h.column (rhs := k 2) (by decide) h.live
  have dx : a 24 = a 8 := h.column (rhs := c 8) (by decide) h.live
  have source : u (a 15) = .succ (u (a 1)) := by
    simpa [a, u, levelCtor, st, sx] using (levelAt batch inv src).shape
  have target : u (a 22) = .succ (u (a 8)) := by
    simpa [a, u, levelCtor, dt, dx] using (levelAt batch inv dst).shape
  have child := ih (src := a 1) (us := a 29) (dst := a 8)
    (by change sizeOf (u (a 1)) < sizeOf (u (a 15)); rw [source]; simp)
    (h.requestAt (bus := 110) (msg := [c 1, c 29, c 8]) (by decide) h.live)
  change LInstLS (u (a 15)) _ (u (a 22))
  rw [source, target]
  exact .linstls_succ _ _ _ child

private theorem readJoin (batch : Batch key params pvs heights traces events)
    (inv : Levels.checkAir key = true) (maxReads : ReadsLMaxS traces events)
    (imaxReads : ReadsLIMaxS traces events) {imax : Bool}
    (h : Active (levelJoin imax) params events r)
    (ih : BelowLevel traces events (cell r.cur 29)) :
    let a := cell r.cur
    LInstLS (Levels.read traces (a 29)) (Arrays.readLevels traces (a 43)) (Levels.read traces (a 36)) := by
  let a := cell r.cur
  let u := Levels.read traces
  have src : LevelRequest events r 29 := h.recordAt (bus := 4) (by cases imax <;> decide) h.live
  have view := levelAt batch inv src
  have tag : a 30 = (if imax then 4 else 3) :=
    h.column (rhs := k (if imax then 4 else 3)) (by cases imax <;> decide) h.live
  have sx : a 31 = a 1 := h.column (rhs := c 1) (by cases imax <;> decide) h.live
  have sy : a 32 = a 15 := h.column (rhs := c 15) (by cases imax <;> decide) h.live
  have source : u (a 29) = joinLevel imax (u (a 1)) (u (a 15)) := by
    cases imax <;> simpa [a, u, levelCtor, joinLevel, tag, sx, sy] using view.shape
  have gap := h.split (gate := c 0) (value := k (-1) +ₑ c 33) (lo := 49) (hi := 50)
    (by cases imax <;> decide) h.live
  have pos : 0 < lpb (u (a 29)) := by
    have lt := (Range.lt28 (left := 0) (right := a 33) (by decide) view.small gap
      (by simp only [total]; grind)).1
    exact view.lpb.symm ▸ lt
  have left := ih (src := a 1) (us := a 43) (dst := a 8)
    (by change sizeOf (u (a 1)) < sizeOf (u (a 29)); rw [source]; cases imax <;> simp [joinLevel] <;> omega)
    (h.requestAt (bus := 110) (msg := [c 1, c 43, c 8]) (by cases imax <;> decide) h.live)
  have right := ih (src := a 15) (us := a 43) (dst := a 22)
    (by change sizeOf (u (a 15)) < sizeOf (u (a 29)); rw [source]; cases imax <;> simp [joinLevel])
    (h.requestAt (bus := 110) (msg := [c 15, c 43, c 22]) (by cases imax <;> decide) h.live)
  have combine := h.requestAt (bus := if imax then 114 else 113) (msg := [c 8, c 22, c 36])
    (by cases imax <;> decide) h.live
  change LInstLS (u (a 29)) _ _
  rw [source]
  have positive := source ▸ pos
  cases imax
  · exact .linstls_max _ _ _ _ _ _ positive left right (maxReads combine)
  · exact .linstls_imax _ _ _ _ _ _ positive left right (imaxReads combine)

/-- Bus 110 implements the level relation on the production level and array readers. -/
theorem readsLInstLS (batch : Batch key params pvs heights traces events)
    (inv : checkBus key 110 levelLayouts = true) (level : Levels.checkAir key = true)
    (arrays : Arrays.checkInventory key = true) (get : Arrays.checkGet key = true)
    (maxReads : ReadsLMaxS traces events) (imaxReads : ReadsLIMaxS traces events) :
    ReadsLInstLS (Arrays.withLevels d traces) events := by
  intro src us dst sent
  change LInstLS (Levels.read traces src) (Arrays.readLevels traces us) (Levels.read traces dst)
  induction rank : sizeOf (Levels.read traces src) using Nat.strong_induction_on
    generalizing src us dst with
  | ind _ ih =>
    have below : BelowLevel traces events src := by
      intro child args result lt req
      exact ih _ (rank ▸ lt) req rfl
    obtain ⟨l, mem, r, h, fields⟩ := Abstraction.receive batch (by decide) inv sent
    simp only [levelLayouts, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;>
      simp only [levelSkip, levelParam, levelSucc, levelJoin, layout, List.map_cons,
        List.map_nil, List.cons.injEq, and_true] at fields <;>
      obtain ⟨rfl, rfl, rfl⟩ := fields
    · exact readSkipLevel batch level h
    · exact readParam batch level arrays get h
    · exact readSucc batch level h below
    · exact readJoin batch level maxReads imaxReads h below
    · exact readJoin batch level maxReads imaxReads h below

end VLean.K.LevelSubstitution
