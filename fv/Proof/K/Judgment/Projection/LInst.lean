import Proof.K.Judgment.Projection.Group
import Proof.K.Judgment.Projection.Stores
import Proof.K.Arrays.Get

/-! The providers of `Bus::LInst` (12), `Bus::LInstL` (13) and
`Bus::LInstA` (14): the plain universe substitution into expressions,
levels and level arrays, emitted by `Rule::expr_substitution("linst", _)`,
`Rule::level_substitution` and `Rule::structural("linsta-_")`. The sixteen
providers are the members of the grouped AIR 227. None of the three buses
carries a rank. Level requests are interpreted by induction on the size of
the source level, array requests on the length of the source array and
expression requests on the size of the source expression. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Projection
open Swirl Core Expressions
open Application (Store ExprRequest)
local notation "c" => Swirl.Expr.cur
local notation "litE" => Swirl.Expr.lit

/-- A member of the grouped AIR 227. The multiplicity columns of the
sixteen providers follow the sixteen selectors in the same order. -/
def plain (selector : Nat) (message : List Swirl.Expr) (reqs : List Requirement) : Variant where
  air := 227
  selector := selector
  mult := 94 + selector
  message := message
  reqs := reqs

/-- The level record in the seven columns from `start`. -/
def levelRecord (gate start : Nat) : Requirement := .request 4 (List.range' start 7) (c gate)

/-- The level array record in the six columns from `start`. -/
def levelsRecord (gate start : Nat) : Requirement := .request 6 (List.range' start 6) (c gate)

/-- The expression record in the nine columns from `start`. -/
def exprRecord (gate start : Nat) : Requirement := .request 3 (List.range' start 9) (c gate)

/-- `linstl-skip`: the level at column 16 has no parameter. -/
def linstlSkip : Variant :=
  plain 0 [c 16, c 23, c 16] [levelRecord 0 16, equalWhen 0 20 (litE 0)]

/-- `linstl-param`: the level at column 19 is the parameter whose index is
at column 16, and the result at column 26 is that entry of the array at
column 33. -/
def linstlParam : Variant :=
  plain 1 [c 19, c 33, c 26]
    [levelRecord 1 19, equalWhen 1 20 (litE 1), equalWhen 1 21 (c 16),
      .request 9 [33, 16, 26] (c 1)]

/-- `linstl-zero`: the level at column 16 is zero. -/
def linstlZero : Variant :=
  plain 2 [c 16, c 23, c 16] [levelRecord 2 16, equalWhen 2 17 (litE 0)]

/-- `linstl-succ`: the levels at columns 30 and 37 are the successors of
the levels at columns 16 and 23. -/
def linstlSucc : Variant :=
  plain 3 [c 30, c 44, c 37]
    [levelRecord 3 30, levelRecord 3 37, equalWhen 3 31 (litE 2), equalWhen 3 32 (c 16),
      equalWhen 3 38 (litE 2), equalWhen 3 39 (c 23), .request 13 [16, 44, 23] (c 3)]

/-- `linstl-max` and `linstl-imax`: the levels at columns 44 and 51 join
the levels at columns 16 and 30 and their images at columns 23 and 37. -/
def linstlJoin (imax : Bool) : Variant :=
  let s := if imax then 5 else 4
  let tag : F := if imax then 4 else 3
  plain s [c 44, c 58, c 51]
    [levelRecord s 44, levelRecord s 51, equalWhen s 45 (litE tag), equalWhen s 46 (c 16),
      equalWhen s 47 (c 30), equalWhen s 52 (litE tag), equalWhen s 53 (c 23),
      equalWhen s 54 (c 37), .request 13 [16, 58, 23] (c s), .request 13 [30, 58, 37] (c s)]

def linstlVariants : List Variant :=
  [linstlSkip, linstlParam, linstlZero, linstlSucc, linstlJoin false, linstlJoin true]

/-- `linsta-nil`: the arrays at columns 22 and 28 are empty. -/
def linstaNil : Variant :=
  plain 6 [c 22, c 16, c 28]
    [levelsRecord 6 22, levelsRecord 6 28, equalWhen 6 23 (litE 0), equalWhen 6 29 (litE 0)]

/-- `linsta-snoc`: the arrays at columns 48 and 54 extend the arrays at
columns 16 and 22 by the levels at columns 28 and 35. -/
def linstaSnoc : Variant :=
  plain 7 [c 48, c 42, c 54]
    [levelsRecord 7 48, levelsRecord 7 54, equalWhen 7 49 (litE 1), equalWhen 7 50 (c 16),
      equalWhen 7 51 (c 28), equalWhen 7 55 (litE 1), equalWhen 7 56 (c 22),
      equalWhen 7 57 (c 35), .request 14 [16, 42, 22] (c 7), .request 13 [28, 42, 35] (c 7)]

def linstaVariants : List Variant := [linstaNil, linstaSnoc]

/-- `linst-skip`: the expression at column 16 has no free variable and no
universe parameter. -/
def linstSkip : Variant :=
  plain 8 [c 16, c 25, c 16] [exprRecord 8 16, equalWhen 8 22 (litE 0), equalWhen 8 23 (litE 0)]

/-- `linst-sort`: the sorts at columns 16 and 25 of the levels at columns
34 and 41. -/
def linstSort : Variant :=
  plain 9 [c 16, c 48, c 25]
    [exprRecord 9 16, exprRecord 9 25, equalWhen 9 22 (litE 0), equalWhen 9 17 (litE 2),
      equalWhen 9 18 (c 34), equalWhen 9 26 (litE 2), equalWhen 9 27 (c 41),
      .request 13 [34, 48, 41] (c 9)]

/-- `linst-const`: the constants at columns 40 and 49 of the slot at column
16, with the level arrays at columns 64 and 70. -/
def linstConst : Variant :=
  plain 10 [c 40, c 58, c 49]
    [exprRecord 10 40, exprRecord 10 49, equalWhen 10 46 (litE 0), equalWhen 10 41 (litE 3),
      equalWhen 10 42 (c 16), equalWhen 10 43 (c 64), equalWhen 10 50 (litE 3),
      equalWhen 10 51 (c 16), equalWhen 10 52 (c 70), .request 14 [64, 58, 70] (c 10)]

/-- `linst-app`: the applications at columns 34 and 43 of the functions at
columns 52 and 61 to the arguments at columns 16 and 25. -/
def linstApp : Variant :=
  plain 11 [c 34, c 70, c 43]
    [exprRecord 11 34, exprRecord 11 43, equalWhen 11 40 (litE 0), equalWhen 11 35 (litE 4),
      equalWhen 11 36 (c 52), equalWhen 11 37 (c 16), equalWhen 11 44 (litE 4),
      equalWhen 11 45 (c 61), equalWhen 11 46 (c 25), .request 12 [52, 70, 61] (c 11),
      .request 12 [16, 70, 25] (c 11)]

/-- `linst-lam` and `linst-pi`: the binders at columns 52 and 61 of the
domains at columns 16 and 25 and the bodies at columns 34 and 43. -/
def linstBinder (pi : Bool) : Variant :=
  let s := if pi then 13 else 12
  let tag : F := if pi then 6 else 5
  plain s [c 52, c 70, c 61]
    [exprRecord s 52, exprRecord s 61, equalWhen s 58 (litE 0), equalWhen s 53 (litE tag),
      equalWhen s 54 (c 16), equalWhen s 55 (c 34), equalWhen s 62 (litE tag),
      equalWhen s 63 (c 25), equalWhen s 64 (c 43), .request 12 [16, 70, 25] (c s),
      .request 12 [34, 70, 43] (c s)]

/-- `linst-proj`: the projections at columns 40 and 49 out of the structure
at column 16 with the index at column 58, of the terms at columns 67 and
76. -/
def linstProj : Variant :=
  plain 14 [c 40, c 61, c 49]
    [exprRecord 14 40, exprRecord 14 49, equalWhen 14 46 (litE 0), equalWhen 14 41 (litE 8),
      equalWhen 14 42 (c 16), equalWhen 14 43 (c 58), equalWhen 14 44 (c 67),
      equalWhen 14 50 (litE 8), equalWhen 14 51 (c 16), equalWhen 14 52 (c 58),
      equalWhen 14 53 (c 76), .request 12 [67, 61, 76] (c 14)]

/-- `linst-let`: the let expressions at columns 52 and 61 with the types
at columns 16 and 25, the values at columns 76 and 85 and the bodies at
columns 34 and 43. -/
def linstLet : Variant :=
  plain 15 [c 52, c 70, c 61]
    [exprRecord 15 52, exprRecord 15 61, equalWhen 15 58 (litE 0), equalWhen 15 53 (litE 7),
      equalWhen 15 54 (c 16), equalWhen 15 55 (c 76), equalWhen 15 56 (c 34),
      equalWhen 15 62 (litE 7), equalWhen 15 63 (c 25), equalWhen 15 64 (c 85),
      equalWhen 15 65 (c 43), .request 12 [16, 70, 25] (c 15), .request 12 [76, 70, 85] (c 15),
      .request 12 [34, 70, 43] (c 15)]

def linstVariants : List Variant :=
  [linstSkip, linstSort, linstConst, linstApp, linstBinder false, linstBinder true, linstProj,
    linstLet]

/-- The sixteen members are the only providers of the three buses, and the
level lookup of the parameter member is the audited one. -/
def checkLInst (key : OracleCircuit) : Bool :=
  checkVariants key 12 linstVariants && checkVariants key 13 linstlVariants &&
    checkVariants key 14 linstaVariants && Arrays.checkGet key

#guard Generated.candidateCircuit.any checkLInst

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {message : List F} {r : Frame}

/-- The level that a record's tag and fields construct. -/
private def levelCtor (read : F → Level) (tag x y : F) : Level :=
  match tag.val with
  | 1 => .param x.val
  | 2 => .succ (read x)
  | 3 => .max (read x) (read y)
  | 4 => .imax (read x) (read y)
  | _ => .zero

/-- A unit level record carries the constructor of the level read at its
identifier and the bound of that level's parameters. -/
private theorem levelFields (batch : Batch key params pvs heights traces events)
    (levels : Levels.checkAir key = true) {id tag x y bound zero pos : F}
    (sent : ((4, [id, tag, x, y, bound, zero, pos]), (1 : F)) ∈ events) :
    Levels.read traces id = levelCtor (Levels.read traces) tag x y ∧
      lpb (Levels.read traces id) = bound.val := by
  obtain ⟨_, balance, ext⟩ := batch.balance
  obtain ⟨row, _, fields, denotes⟩ := (Arrays.levels batch levels).lookup
    batch.decoded batch.stores batch.evaluation balance ext sent
  simp only [List.cons.injEq, and_true] at fields
  obtain ⟨rfl, rfl, rfl, rfl, _, _⟩ := fields
  refine ⟨?_, denotes.lpb.symm⟩
  cases denotes.constructor <;> simp_all [levelCtor]

private theorem nilShape {id tag prior entry len : F}
    (view : Arrays.View .level traces id tag prior entry len) (off : tag = 0) :
    Arrays.readLevels traces id = [] := by
  rcases view.cases with ⟨_, nil⟩ | ⟨on, _⟩
  · simp [Arrays.readLevels, nil]
  · exact absurd (off.symm.trans on) (by decide)

private theorem snocShape {id tag prior entry len : F}
    (view : Arrays.View .level traces id tag prior entry len) (on : tag = 1) :
    Arrays.readLevels traces id =
      Arrays.readLevels traces prior ++ [Levels.read traces entry] := by
  rcases view.cases with ⟨off, _⟩ | ⟨_, _, snoc⟩
  · exact absurd (off.symm.trans on) (by decide)
  · simp [Arrays.readLevels, snoc]

section Row
variable {v : Variant} (selected : Selected params events v message r)
include selected

private theorem levelAt (batch : Batch key params pvs heights traces events)
    (levels : Levels.checkAir key = true) {gate start : Nat}
    (mem : levelRecord gate start ∈ v.reqs) (on : cell r.cur gate = 1) :
    Levels.read traces (cell r.cur start) = levelCtor (Levels.read traces)
        (cell r.cur (start+1)) (cell r.cur (start+2)) (cell r.cur (start+3)) ∧
      lpb (Levels.read traces (cell r.cur start)) = (cell r.cur (start+4)).val :=
  levelFields batch levels (zero := cell r.cur (start+5)) (pos := cell r.cur (start+6))
    (selected.request 4 (List.range' start 7) (c gate) mem on)

private theorem levelsAt (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) {gate start : Nat}
    (mem : levelsRecord gate start ∈ v.reqs) (on : cell r.cur gate = 1) :
    Arrays.View .level traces (cell r.cur start) (cell r.cur (start+1)) (cell r.cur (start+2))
      (cell r.cur (start+3)) (cell r.cur (start+4)) :=
  Arrays.view batch arrays (tail := [cell r.cur (start+5)])
    (selected.request 6 (List.range' start 6) (c gate) mem on)

private theorem recordAt {gate start : Nat} (mem : exprRecord gate start ∈ v.reqs)
    (on : cell r.cur gate = 1) : ExprRequest events r start :=
  selected.request 3 (List.range' start 9) (c gate) mem on

/-- The constructor fields of the expression record in the columns from
`start`. -/
private theorem termAt (store : Store key params pvs heights traces events d)
    {gate start : Nat} (mem : exprRecord gate start ∈ v.reqs) (on : cell r.cur gate = 1) :
    ∃ row : Array F,
      readExpr d traces (cell r.cur start) =
        construct d (readExpr d traces) (cell r.cur start) row ∧
      cell row 9 = cell r.cur (start+1) ∧ cell row 10 = cell r.cur (start+2) ∧
      cell row 11 = cell r.cur (start+3) ∧ cell row 12 = cell r.cur (start+4) :=
  store.batch.unit_constructor store.expressions store.agrees (recordAt selected mem on).fields

/-- An expression whose record stores no free variable is closed. -/
private theorem scopeAt (store : Store key params pvs heights traces events d)
    {gate start : Nat} (mem : exprRecord gate start ∈ v.reqs) (on : cell r.cur gate = 1)
    (closed : cell r.cur (start+6) = 0) : (readExpr d traces (cell r.cur start)).fvb = 0 := by
  rw [(store.batch.unit_attributes store.expressions store.agrees
    (recordAt selected mem on).fields).2.1, closed]
  rfl

end Row

/-- Interpretation of the unit requests on bus 13: the source level, the
universe arguments and the substituted level. -/
def ReadsLInstL (d : Decoders) (events : List Event) : Prop :=
  ∀ {src us dst : F}, ((13, [src, us, dst]), (1 : F)) ∈ events →
    LInstL (d.readLevel src) (d.readLevels us) (d.readLevel dst)

/-- Interpretation of the unit requests on bus 14: the source array, the
universe arguments and the substituted array. -/
def ReadsLInstA (d : Decoders) (events : List Event) : Prop :=
  ∀ {src us dst : F}, ((14, [src, us, dst]), (1 : F)) ∈ events →
    LInstA (d.readLevels src) (d.readLevels us) (d.readLevels dst)

/-- The level requests whose source is smaller than the level at `parent`. -/
private def BelowLevel (traces : List (Option Trace)) (events : List Event) (parent : F) :
    Prop :=
  ∀ {src us dst : F}, sizeOf (Levels.read traces src) < sizeOf (Levels.read traces parent) →
    ((13, [src, us, dst]), (1 : F)) ∈ events →
    LInstL (Levels.read traces src) (Arrays.readLevels traces us) (Levels.read traces dst)

private theorem readLevelSkip (batch : Batch key params pvs heights traces events)
    (levels : Levels.checkAir key = true)
    (selected : Selected params events linstlSkip message r) :
    LInstL (Levels.read traces (cell r.cur 16)) (Arrays.readLevels traces (cell r.cur 23))
      (Levels.read traces (cell r.cur 16)) := by
  have on : cell r.cur 0 = 1 := selected.on
  have record := levelAt selected batch levels (gate := 0) (start := 16) (by decide) on
  have closed : cell r.cur 20 = 0 := selected.equalAt (rhs := litE 0) (by decide) on
  exact .linstl_skip _ _ (by rw [record.2, closed]; rfl)

private theorem readLevelParam (batch : Batch key params pvs heights traces events)
    (levels : Levels.checkAir key = true) (arrays : Arrays.checkInventory key = true)
    (get : Arrays.checkGet key = true)
    (selected : Selected params events linstlParam message r) :
    LInstL (Levels.read traces (cell r.cur 19)) (Arrays.readLevels traces (cell r.cur 33))
      (Levels.read traces (cell r.cur 26)) := by
  have on : cell r.cur 1 = 1 := selected.on
  have record := levelAt selected batch levels (gate := 1) (start := 19) (by decide) on
  have tag : cell r.cur 20 = 1 := selected.equalAt (rhs := litE 1) (by decide) on
  have index : cell r.cur 21 = cell r.cur 16 := selected.equalAt (rhs := c 16) (by decide) on
  have shape : Levels.read traces (cell r.cur 19) = .param (cell r.cur 16).val := by
    simpa [levelCtor, tag, index] using record.1
  have entry := Arrays.lget batch arrays get
    (selected.request 9 [33, 16, 26] (c 1) (by decide) on)
  rw [shape]
  exact .linstl_param _ _ _ entry

private theorem readLevelZero (batch : Batch key params pvs heights traces events)
    (levels : Levels.checkAir key = true)
    (selected : Selected params events linstlZero message r) :
    LInstL (Levels.read traces (cell r.cur 16)) (Arrays.readLevels traces (cell r.cur 23))
      (Levels.read traces (cell r.cur 16)) := by
  have on : cell r.cur 2 = 1 := selected.on
  have record := levelAt selected batch levels (gate := 2) (start := 16) (by decide) on
  have tag : cell r.cur 17 = 0 := selected.equalAt (rhs := litE 0) (by decide) on
  have shape : Levels.read traces (cell r.cur 16) = .zero := by
    simpa [levelCtor, tag] using record.1
  rw [shape]
  exact .linstl_zero _

private theorem readLevelSucc (batch : Batch key params pvs heights traces events)
    (levels : Levels.checkAir key = true)
    (selected : Selected params events linstlSucc message r)
    (ih : BelowLevel traces events (cell r.cur 30)) :
    LInstL (Levels.read traces (cell r.cur 30)) (Arrays.readLevels traces (cell r.cur 44))
      (Levels.read traces (cell r.cur 37)) := by
  let u := Levels.read traces
  have on : cell r.cur 3 = 1 := selected.on
  have src := levelAt selected batch levels (gate := 3) (start := 30) (by decide) on
  have dst := levelAt selected batch levels (gate := 3) (start := 37) (by decide) on
  have st : cell r.cur 31 = 2 := selected.equalAt (rhs := litE 2) (by decide) on
  have sx : cell r.cur 32 = cell r.cur 16 := selected.equalAt (rhs := c 16) (by decide) on
  have dt : cell r.cur 38 = 2 := selected.equalAt (rhs := litE 2) (by decide) on
  have dx : cell r.cur 39 = cell r.cur 23 := selected.equalAt (rhs := c 23) (by decide) on
  have source : u (cell r.cur 30) = .succ (u (cell r.cur 16)) := by
    simpa [u, levelCtor, st, sx] using src.1
  have target : u (cell r.cur 37) = .succ (u (cell r.cur 23)) := by
    simpa [u, levelCtor, dt, dx] using dst.1
  have child := ih (src := cell r.cur 16) (us := cell r.cur 44) (dst := cell r.cur 23)
    (by change sizeOf (u (cell r.cur 16)) < sizeOf (u (cell r.cur 30)); rw [source]; simp)
    (selected.request 13 [16, 44, 23] (c 3) (by decide) on)
  change LInstL (u (cell r.cur 30)) _ (u (cell r.cur 37))
  rw [source, target]
  exact .linstl_succ _ _ _ child

private theorem readLevelJoin (batch : Batch key params pvs heights traces events)
    (levels : Levels.checkAir key = true) {imax : Bool}
    (selected : Selected params events (linstlJoin imax) message r)
    (ih : BelowLevel traces events (cell r.cur 44)) :
    LInstL (Levels.read traces (cell r.cur 44)) (Arrays.readLevels traces (cell r.cur 58))
      (Levels.read traces (cell r.cur 51)) := by
  let u := Levels.read traces
  have on : cell r.cur (if imax then 5 else 4) = 1 := selected.on
  have src := levelAt selected batch levels (start := 44) (by cases imax <;> decide) on
  have dst := levelAt selected batch levels (start := 51) (by cases imax <;> decide) on
  have st : cell r.cur 45 = (if imax then 4 else 3) :=
    selected.equalAt (rhs := litE (if imax then 4 else 3)) (by cases imax <;> decide) on
  have sx : cell r.cur 46 = cell r.cur 16 :=
    selected.equalAt (rhs := c 16) (by cases imax <;> decide) on
  have sy : cell r.cur 47 = cell r.cur 30 :=
    selected.equalAt (rhs := c 30) (by cases imax <;> decide) on
  have dt : cell r.cur 52 = (if imax then 4 else 3) :=
    selected.equalAt (rhs := litE (if imax then 4 else 3)) (by cases imax <;> decide) on
  have dx : cell r.cur 53 = cell r.cur 23 :=
    selected.equalAt (rhs := c 23) (by cases imax <;> decide) on
  have dy : cell r.cur 54 = cell r.cur 37 :=
    selected.equalAt (rhs := c 37) (by cases imax <;> decide) on
  have source : u (cell r.cur 44) = joinLevel imax (u (cell r.cur 16)) (u (cell r.cur 30)) := by
    cases imax <;> simpa [u, levelCtor, joinLevel, st, sx, sy] using src.1
  have target : u (cell r.cur 51) = joinLevel imax (u (cell r.cur 23)) (u (cell r.cur 37)) := by
    cases imax <;> simpa [u, levelCtor, joinLevel, dt, dx, dy] using dst.1
  have left := ih (src := cell r.cur 16) (us := cell r.cur 58) (dst := cell r.cur 23)
    (by
      change sizeOf (u (cell r.cur 16)) < sizeOf (u (cell r.cur 44))
      rw [source]
      cases imax <;> simp [joinLevel] <;> omega)
    (selected.request 13 [16, 58, 23] (c (if imax then 5 else 4))
      (by cases imax <;> decide) on)
  have right := ih (src := cell r.cur 30) (us := cell r.cur 58) (dst := cell r.cur 37)
    (by
      change sizeOf (u (cell r.cur 30)) < sizeOf (u (cell r.cur 44))
      rw [source]
      cases imax <;> simp [joinLevel])
    (selected.request 13 [30, 58, 37] (c (if imax then 5 else 4))
      (by cases imax <;> decide) on)
  change LInstL (u (cell r.cur 44)) _ (u (cell r.cur 51))
  rw [source, target]
  cases imax
  · exact .linstl_max _ _ _ _ _ left right
  · exact .linstl_imax _ _ _ _ _ left right

/-- The level requests of the grouped AIR are `LInstL` derivations on the
level store and the level arrays of the batch. -/
private theorem plainLevels (batch : Batch key params pvs heights traces events)
    (inventory : checkVariants key 13 linstlVariants = true)
    (levels : Levels.checkAir key = true) (arrays : Arrays.checkInventory key = true)
    (get : Arrays.checkGet key = true) {src us dst : F}
    (sent : ((13, [src, us, dst]), (1 : F)) ∈ events) :
    LInstL (Levels.read traces src) (Arrays.readLevels traces us) (Levels.read traces dst) := by
  induction size : sizeOf (Levels.read traces src) using Nat.strong_induction_on
    generalizing src us dst with
  | ind _ ih =>
    subst size
    have below : BelowLevel traces events src := fun lt request => ih _ lt request rfl
    obtain ⟨v, mem, r, selected⟩ := select batch (by decide) inventory sent
    have message := selected.message
    simp only [linstlVariants, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [linstlSkip, linstlParam, linstlZero, linstlSucc, linstlJoin, plain,
        List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message <;>
      obtain ⟨rfl, rfl, rfl⟩ := message
    · exact readLevelSkip batch levels selected
    · exact readLevelParam batch levels arrays get selected
    · exact readLevelZero batch levels selected
    · exact readLevelSucc batch levels selected below
    · exact readLevelJoin batch levels selected below
    · exact readLevelJoin batch levels selected below

/-- The array requests of the grouped AIR are `LInstA` derivations. -/
private theorem plainArrays (batch : Batch key params pvs heights traces events)
    (inventory : checkVariants key 14 linstaVariants = true)
    (arrays : Arrays.checkInventory key = true)
    (entries : ∀ {src us dst : F}, ((13, [src, us, dst]), (1 : F)) ∈ events →
      LInstL (Levels.read traces src) (Arrays.readLevels traces us) (Levels.read traces dst))
    {src us dst : F} (sent : ((14, [src, us, dst]), (1 : F)) ∈ events) :
    LInstA (Arrays.readLevels traces src) (Arrays.readLevels traces us)
      (Arrays.readLevels traces dst) := by
  induction size : (Arrays.readLevels traces src).length using Nat.strong_induction_on
    generalizing src us dst with
  | ind _ ih =>
    subst size
    obtain ⟨v, mem, r, selected⟩ := select batch (by decide) inventory sent
    have message := selected.message
    simp only [linstaVariants, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;>
      simp only [linstaNil, linstaSnoc, plain, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at message <;>
      obtain ⟨rfl, rfl, rfl⟩ := message
    · have on : cell r.cur 6 = 1 := selected.on
      have source := nilShape (levelsAt selected batch arrays (gate := 6) (start := 22)
        (by decide) on) (selected.equalAt (rhs := litE 0) (by decide) on)
      have target := nilShape (levelsAt selected batch arrays (gate := 6) (start := 28)
        (by decide) on) (selected.equalAt (rhs := litE 0) (by decide) on)
      rw [source, target]
      exact .linsta_nil _
    · have on : cell r.cur 7 = 1 := selected.on
      have src := levelsAt selected batch arrays (gate := 7) (start := 48) (by decide) on
      have dst := levelsAt selected batch arrays (gate := 7) (start := 54) (by decide) on
      have st : cell r.cur 49 = 1 := selected.equalAt (rhs := litE 1) (by decide) on
      have sp : cell r.cur 50 = cell r.cur 16 := selected.equalAt (rhs := c 16) (by decide) on
      have se : cell r.cur 51 = cell r.cur 28 := selected.equalAt (rhs := c 28) (by decide) on
      have dt : cell r.cur 55 = 1 := selected.equalAt (rhs := litE 1) (by decide) on
      have dp : cell r.cur 56 = cell r.cur 22 := selected.equalAt (rhs := c 22) (by decide) on
      have de : cell r.cur 57 = cell r.cur 35 := selected.equalAt (rhs := c 35) (by decide) on
      have source := snocShape src st
      have target := snocShape dst dt
      rw [sp, se] at source
      rw [dp, de] at target
      have prefixes := ih _
        (by rw [source, List.length_append, List.length_singleton]; omega)
        (selected.request 14 [16, 42, 22] (c 7) (by decide) on) rfl
      have entry := entries (selected.request 13 [28, 42, 35] (c 7) (by decide) on)
      rw [source, target]
      exact .linsta_snoc _ _ _ _ _ prefixes entry

/-- The expression requests whose source is smaller than the expression at
`parent`. -/
private def BelowExpr (d : Decoders) (traces : List (Option Trace)) (events : List Event)
    (parent : F) : Prop :=
  ∀ {src us dst : F}, sizeOf (readExpr d traces src) < sizeOf (readExpr d traces parent) →
    ((12, [src, us, dst]), (1 : F)) ∈ events →
    LInst (readExpr d traces src) (d.readLevels us) (readExpr d traces dst)

private theorem readSkip (store : Store key params pvs heights traces events d)
    (selected : Selected params events linstSkip message r) :
    LInst (readExpr d traces (cell r.cur 16)) (d.readLevels (cell r.cur 25))
      (readExpr d traces (cell r.cur 16)) := by
  have on : cell r.cur 8 = 1 := selected.on
  have scope := scopeAt selected store (gate := 8) (start := 16) (by decide) on
    (selected.equalAt (rhs := litE 0) (by decide) on)
  have noParams : cell r.cur 23 = 0 := selected.equalAt (rhs := litE 0) (by decide) on
  refine .linst_skip _ _ scope ?_
  rw [(store.batch.unit_attributes store.expressions store.agrees
    (recordAt selected (gate := 8) (start := 16) (by decide) on).fields).2.2.1, noParams]
  rfl

private theorem readSort (store : Store key params pvs heights traces events d)
    (levelReads : ReadsLInstL d events) (selected : Selected params events linstSort message r) :
    LInst (readExpr d traces (cell r.cur 16)) (d.readLevels (cell r.cur 48))
      (readExpr d traces (cell r.cur 25)) := by
  have on : cell r.cur 9 = 1 := selected.on
  have scope := scopeAt selected store (gate := 9) (start := 16) (by decide) on
    (selected.equalAt (rhs := litE 0) (by decide) on)
  obtain ⟨_, srcEq, st, sx, _, _⟩ :=
    termAt selected store (gate := 9) (start := 16) (by decide) on
  obtain ⟨_, dstEq, dt, dx, _, _⟩ :=
    termAt selected store (gate := 9) (start := 25) (by decide) on
  have st' : cell r.cur 17 = 2 := selected.equalAt (rhs := litE 2) (by decide) on
  have sx' : cell r.cur 18 = cell r.cur 34 := selected.equalAt (rhs := c 34) (by decide) on
  have dt' : cell r.cur 26 = 2 := selected.equalAt (rhs := litE 2) (by decide) on
  have dx' : cell r.cur 27 = cell r.cur 41 := selected.equalAt (rhs := c 41) (by decide) on
  have source : readExpr d traces (cell r.cur 16) = .sort (d.readLevel (cell r.cur 34)) := by
    simpa [construct, st, sx, st', sx'] using srcEq
  have target : readExpr d traces (cell r.cur 25) = .sort (d.readLevel (cell r.cur 41)) := by
    simpa [construct, dt, dx, dt', dx'] using dstEq
  have child := levelReads (selected.request 13 [34, 48, 41] (c 9) (by decide) on)
  have closed := source ▸ scope
  rw [source, target]
  exact .linst_sort _ _ _ closed child

private theorem readConst (store : Store key params pvs heights traces events d)
    (arrayReads : ReadsLInstA d events)
    (selected : Selected params events linstConst message r) :
    LInst (readExpr d traces (cell r.cur 40)) (d.readLevels (cell r.cur 58))
      (readExpr d traces (cell r.cur 49)) := by
  have on : cell r.cur 10 = 1 := selected.on
  have scope := scopeAt selected store (gate := 10) (start := 40) (by decide) on
    (selected.equalAt (rhs := litE 0) (by decide) on)
  obtain ⟨_, srcEq, st, sx, sy, _⟩ :=
    termAt selected store (gate := 10) (start := 40) (by decide) on
  obtain ⟨_, dstEq, dt, dx, dy, _⟩ :=
    termAt selected store (gate := 10) (start := 49) (by decide) on
  have st' : cell r.cur 41 = 3 := selected.equalAt (rhs := litE 3) (by decide) on
  have sx' : cell r.cur 42 = cell r.cur 16 := selected.equalAt (rhs := c 16) (by decide) on
  have sy' : cell r.cur 43 = cell r.cur 64 := selected.equalAt (rhs := c 64) (by decide) on
  have dt' : cell r.cur 50 = 3 := selected.equalAt (rhs := litE 3) (by decide) on
  have dx' : cell r.cur 51 = cell r.cur 16 := selected.equalAt (rhs := c 16) (by decide) on
  have dy' : cell r.cur 52 = cell r.cur 70 := selected.equalAt (rhs := c 70) (by decide) on
  have source : readExpr d traces (cell r.cur 40) =
      .const (d.slot (cell r.cur 16)) (d.readLevels (cell r.cur 64)) := by
    simpa [construct, st, sx, sy, st', sx', sy'] using srcEq
  have target : readExpr d traces (cell r.cur 49) =
      .const (d.slot (cell r.cur 16)) (d.readLevels (cell r.cur 70)) := by
    simpa [construct, dt, dx, dy, dt', dx', dy'] using dstEq
  have child := arrayReads (selected.request 14 [64, 58, 70] (c 10) (by decide) on)
  have closed := source ▸ scope
  rw [source, target]
  exact .linst_const _ _ _ _ closed child

private theorem readApp (store : Store key params pvs heights traces events d)
    (selected : Selected params events linstApp message r)
    (ih : BelowExpr d traces events (cell r.cur 34)) :
    LInst (readExpr d traces (cell r.cur 34)) (d.readLevels (cell r.cur 70))
      (readExpr d traces (cell r.cur 43)) := by
  let e := readExpr d traces
  have on : cell r.cur 11 = 1 := selected.on
  have scope := scopeAt selected store (gate := 11) (start := 34) (by decide) on
    (selected.equalAt (rhs := litE 0) (by decide) on)
  obtain ⟨_, srcEq, st, sx, sy, _⟩ :=
    termAt selected store (gate := 11) (start := 34) (by decide) on
  obtain ⟨_, dstEq, dt, dx, dy, _⟩ :=
    termAt selected store (gate := 11) (start := 43) (by decide) on
  have st' : cell r.cur 35 = 4 := selected.equalAt (rhs := litE 4) (by decide) on
  have sx' : cell r.cur 36 = cell r.cur 52 := selected.equalAt (rhs := c 52) (by decide) on
  have sy' : cell r.cur 37 = cell r.cur 16 := selected.equalAt (rhs := c 16) (by decide) on
  have dt' : cell r.cur 44 = 4 := selected.equalAt (rhs := litE 4) (by decide) on
  have dx' : cell r.cur 45 = cell r.cur 61 := selected.equalAt (rhs := c 61) (by decide) on
  have dy' : cell r.cur 46 = cell r.cur 25 := selected.equalAt (rhs := c 25) (by decide) on
  have source : e (cell r.cur 34) = .app (e (cell r.cur 52)) (e (cell r.cur 16)) := by
    simpa [e, construct, st, sx, sy, st', sx', sy'] using srcEq
  have target : e (cell r.cur 43) = .app (e (cell r.cur 61)) (e (cell r.cur 25)) := by
    simpa [e, construct, dt, dx, dy, dt', dx', dy'] using dstEq
  have function := ih (src := cell r.cur 52) (us := cell r.cur 70) (dst := cell r.cur 61)
    (by
      change sizeOf (e (cell r.cur 52)) < sizeOf (e (cell r.cur 34))
      rw [source]
      simp
      omega)
    (selected.request 12 [52, 70, 61] (c 11) (by decide) on)
  have argument := ih (src := cell r.cur 16) (us := cell r.cur 70) (dst := cell r.cur 25)
    (by change sizeOf (e (cell r.cur 16)) < sizeOf (e (cell r.cur 34)); rw [source]; simp)
    (selected.request 12 [16, 70, 25] (c 11) (by decide) on)
  change (e (cell r.cur 34)).fvb = 0 at scope
  have closed := source ▸ scope
  change LInst (e (cell r.cur 34)) _ (e (cell r.cur 43))
  rw [source, target]
  exact .linst_app _ _ _ _ _ closed function argument

/-- The lambda or Pi with the given domain and body. -/
private def binder : Bool → VLean.Expr → VLean.Expr → VLean.Expr
  | false => .lam
  | true => .pi

private theorem readBinder (store : Store key params pvs heights traces events d) {pi : Bool}
    (selected : Selected params events (linstBinder pi) message r)
    (ih : BelowExpr d traces events (cell r.cur 52)) :
    LInst (readExpr d traces (cell r.cur 52)) (d.readLevels (cell r.cur 70))
      (readExpr d traces (cell r.cur 61)) := by
  let e := readExpr d traces
  have on : cell r.cur (if pi then 13 else 12) = 1 := selected.on
  have scope := scopeAt selected store (start := 52) (by cases pi <;> decide) on
    (selected.equalAt (rhs := litE 0) (by cases pi <;> decide) on)
  obtain ⟨_, srcEq, st, sx, sy, _⟩ :=
    termAt selected store (start := 52) (by cases pi <;> decide) on
  obtain ⟨_, dstEq, dt, dx, dy, _⟩ :=
    termAt selected store (start := 61) (by cases pi <;> decide) on
  have st' : cell r.cur 53 = (if pi then 6 else 5) :=
    selected.equalAt (rhs := litE (if pi then 6 else 5)) (by cases pi <;> decide) on
  have sx' : cell r.cur 54 = cell r.cur 16 :=
    selected.equalAt (rhs := c 16) (by cases pi <;> decide) on
  have sy' : cell r.cur 55 = cell r.cur 34 :=
    selected.equalAt (rhs := c 34) (by cases pi <;> decide) on
  have dt' : cell r.cur 62 = (if pi then 6 else 5) :=
    selected.equalAt (rhs := litE (if pi then 6 else 5)) (by cases pi <;> decide) on
  have dx' : cell r.cur 63 = cell r.cur 25 :=
    selected.equalAt (rhs := c 25) (by cases pi <;> decide) on
  have dy' : cell r.cur 64 = cell r.cur 43 :=
    selected.equalAt (rhs := c 43) (by cases pi <;> decide) on
  have source : e (cell r.cur 52) = binder pi (e (cell r.cur 16)) (e (cell r.cur 34)) := by
    cases pi <;> simpa [e, construct, binder, st, sx, sy, st', sx', sy'] using srcEq
  have target : e (cell r.cur 61) = binder pi (e (cell r.cur 25)) (e (cell r.cur 43)) := by
    cases pi <;> simpa [e, construct, binder, dt, dx, dy, dt', dx', dy'] using dstEq
  have domain := ih (src := cell r.cur 16) (us := cell r.cur 70) (dst := cell r.cur 25)
    (by
      change sizeOf (e (cell r.cur 16)) < sizeOf (e (cell r.cur 52))
      rw [source]
      cases pi <;> simp [binder] <;> omega)
    (selected.request 12 [16, 70, 25] (c (if pi then 13 else 12))
      (by cases pi <;> decide) on)
  have body := ih (src := cell r.cur 34) (us := cell r.cur 70) (dst := cell r.cur 43)
    (by
      change sizeOf (e (cell r.cur 34)) < sizeOf (e (cell r.cur 52))
      rw [source]
      cases pi <;> simp [binder])
    (selected.request 12 [34, 70, 43] (c (if pi then 13 else 12))
      (by cases pi <;> decide) on)
  change (e (cell r.cur 52)).fvb = 0 at scope
  have closed := source ▸ scope
  change LInst (e (cell r.cur 52)) _ (e (cell r.cur 61))
  rw [source, target]
  cases pi
  · exact .linst_lam _ _ _ _ _ closed domain body
  · exact .linst_pi _ _ _ _ _ closed domain body

private theorem readProj (store : Store key params pvs heights traces events d)
    (selected : Selected params events linstProj message r)
    (ih : BelowExpr d traces events (cell r.cur 40)) :
    LInst (readExpr d traces (cell r.cur 40)) (d.readLevels (cell r.cur 61))
      (readExpr d traces (cell r.cur 49)) := by
  let e := readExpr d traces
  have on : cell r.cur 14 = 1 := selected.on
  have scope := scopeAt selected store (gate := 14) (start := 40) (by decide) on
    (selected.equalAt (rhs := litE 0) (by decide) on)
  obtain ⟨_, srcEq, st, sx, sy, sz⟩ :=
    termAt selected store (gate := 14) (start := 40) (by decide) on
  obtain ⟨_, dstEq, dt, dx, dy, dz⟩ :=
    termAt selected store (gate := 14) (start := 49) (by decide) on
  have st' : cell r.cur 41 = 8 := selected.equalAt (rhs := litE 8) (by decide) on
  have sx' : cell r.cur 42 = cell r.cur 16 := selected.equalAt (rhs := c 16) (by decide) on
  have sy' : cell r.cur 43 = cell r.cur 58 := selected.equalAt (rhs := c 58) (by decide) on
  have sz' : cell r.cur 44 = cell r.cur 67 := selected.equalAt (rhs := c 67) (by decide) on
  have dt' : cell r.cur 50 = 8 := selected.equalAt (rhs := litE 8) (by decide) on
  have dx' : cell r.cur 51 = cell r.cur 16 := selected.equalAt (rhs := c 16) (by decide) on
  have dy' : cell r.cur 52 = cell r.cur 58 := selected.equalAt (rhs := c 58) (by decide) on
  have dz' : cell r.cur 53 = cell r.cur 76 := selected.equalAt (rhs := c 76) (by decide) on
  have source : e (cell r.cur 40) =
      .proj (d.slot (cell r.cur 16)) (cell r.cur 58).val (e (cell r.cur 67)) := by
    simpa [e, construct, st, sx, sy, sz, st', sx', sy', sz'] using srcEq
  have target : e (cell r.cur 49) =
      .proj (d.slot (cell r.cur 16)) (cell r.cur 58).val (e (cell r.cur 76)) := by
    simpa [e, construct, dt, dx, dy, dz, dt', dx', dy', dz'] using dstEq
  have child := ih (src := cell r.cur 67) (us := cell r.cur 61) (dst := cell r.cur 76)
    (by change sizeOf (e (cell r.cur 67)) < sizeOf (e (cell r.cur 40)); rw [source]; simp)
    (selected.request 12 [67, 61, 76] (c 14) (by decide) on)
  change (e (cell r.cur 40)).fvb = 0 at scope
  have closed := source ▸ scope
  change LInst (e (cell r.cur 40)) _ (e (cell r.cur 49))
  rw [source, target]
  exact .linst_proj _ _ _ _ _ closed child

private theorem readLet (store : Store key params pvs heights traces events d)
    (selected : Selected params events linstLet message r)
    (ih : BelowExpr d traces events (cell r.cur 52)) :
    LInst (readExpr d traces (cell r.cur 52)) (d.readLevels (cell r.cur 70))
      (readExpr d traces (cell r.cur 61)) := by
  let e := readExpr d traces
  have on : cell r.cur 15 = 1 := selected.on
  have scope := scopeAt selected store (gate := 15) (start := 52) (by decide) on
    (selected.equalAt (rhs := litE 0) (by decide) on)
  obtain ⟨_, srcEq, st, sx, sy, sz⟩ :=
    termAt selected store (gate := 15) (start := 52) (by decide) on
  obtain ⟨_, dstEq, dt, dx, dy, dz⟩ :=
    termAt selected store (gate := 15) (start := 61) (by decide) on
  have st' : cell r.cur 53 = 7 := selected.equalAt (rhs := litE 7) (by decide) on
  have sx' : cell r.cur 54 = cell r.cur 16 := selected.equalAt (rhs := c 16) (by decide) on
  have sy' : cell r.cur 55 = cell r.cur 76 := selected.equalAt (rhs := c 76) (by decide) on
  have sz' : cell r.cur 56 = cell r.cur 34 := selected.equalAt (rhs := c 34) (by decide) on
  have dt' : cell r.cur 62 = 7 := selected.equalAt (rhs := litE 7) (by decide) on
  have dx' : cell r.cur 63 = cell r.cur 25 := selected.equalAt (rhs := c 25) (by decide) on
  have dy' : cell r.cur 64 = cell r.cur 85 := selected.equalAt (rhs := c 85) (by decide) on
  have dz' : cell r.cur 65 = cell r.cur 43 := selected.equalAt (rhs := c 43) (by decide) on
  have source : e (cell r.cur 52) =
      .letE (e (cell r.cur 16)) (e (cell r.cur 76)) (e (cell r.cur 34)) := by
    simpa [e, construct, st, sx, sy, sz, st', sx', sy', sz'] using srcEq
  have target : e (cell r.cur 61) =
      .letE (e (cell r.cur 25)) (e (cell r.cur 85)) (e (cell r.cur 43)) := by
    simpa [e, construct, dt, dx, dy, dz, dt', dx', dy', dz'] using dstEq
  have type := ih (src := cell r.cur 16) (us := cell r.cur 70) (dst := cell r.cur 25)
    (by
      change sizeOf (e (cell r.cur 16)) < sizeOf (e (cell r.cur 52))
      rw [source]
      simp
      omega)
    (selected.request 12 [16, 70, 25] (c 15) (by decide) on)
  have value := ih (src := cell r.cur 76) (us := cell r.cur 70) (dst := cell r.cur 85)
    (by
      change sizeOf (e (cell r.cur 76)) < sizeOf (e (cell r.cur 52))
      rw [source]
      simp
      omega)
    (selected.request 12 [76, 70, 85] (c 15) (by decide) on)
  have body := ih (src := cell r.cur 34) (us := cell r.cur 70) (dst := cell r.cur 43)
    (by change sizeOf (e (cell r.cur 34)) < sizeOf (e (cell r.cur 52)); rw [source]; simp)
    (selected.request 12 [34, 70, 43] (c 15) (by decide) on)
  change (e (cell r.cur 52)).fvb = 0 at scope
  have closed := source ▸ scope
  change LInst (e (cell r.cur 52)) _ (e (cell r.cur 61))
  rw [source, target]
  exact .linst_let _ _ _ _ _ _ _ closed type value body

/-- Bus 12 implements the plain universe substitution on the expression,
level and level array readers of the batch. -/
theorem readsLInst (store : Store key params pvs heights traces events d)
    (inventory : checkLInst key = true) (levels : Levels.checkAir key = true)
    (reader : d.readLevel = Levels.read traces)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel) :
    ReadsLInst d traces events := by
  simp only [checkLInst, Bool.and_eq_true] at inventory
  obtain ⟨⟨⟨exprBus, levelBus⟩, arrayBus⟩, get⟩ := inventory
  have same : ∀ i, d.readLevels i = Arrays.readLevels traces i := fun i => by
    rw [arrays, reader]
    rfl
  have levelReads : ReadsLInstL d events := by
    intro src us dst sent
    rw [reader, same]
    exact plainLevels store.batch levelBus levels store.arrays get sent
  have arrayReads : ReadsLInstA d events := by
    intro src us dst sent
    simp only [same]
    exact plainArrays store.batch arrayBus store.arrays
      (plainLevels store.batch levelBus levels store.arrays get) sent
  intro src us dst sent
  induction size : sizeOf (readExpr d traces src) using Nat.strong_induction_on
    generalizing src us dst with
  | ind _ ih =>
    subst size
    have below : BelowExpr d traces events src := fun lt request => ih _ lt request rfl
    obtain ⟨v, mem, r, selected⟩ := select store.batch (by decide) exprBus sent
    have message := selected.message
    simp only [linstVariants, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [linstSkip, linstSort, linstConst, linstApp, linstBinder, linstProj, linstLet,
        plain, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message <;>
      obtain ⟨rfl, rfl, rfl⟩ := message
    · exact readSkip store selected
    · exact readSort store levelReads selected
    · exact readConst store arrayReads selected
    · exact readApp store selected below
    · exact readBinder store selected below
    · exact readBinder store selected below
    · exact readProj store selected below
    · exact readLet store selected below

end VLean.K.Judgment.Projection
