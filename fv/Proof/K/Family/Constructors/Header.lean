import Proof.K.Family.Constructors.Prefix
import Proof.K.Nested.HeaderRest.Levels
import Proof.K.Levels.Predicates
import Proof.K.Spans
import Proof.K.ExportCore.Setup

/-! The header of a direct block. Every constructor row requests the bus
`DirectBlock` (52), whose only providers are `adm-direct` and
`adm-direct-prop`. The provider row fixes the former, the recursor and the
universe lists that the constructor rows use, and closes the constructor loop
at the full constructor array. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructors
open Swirl Expressions Core Core.Families
open LevelNorm (on eq need natural)
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The interpretations of the shared stores that the rows read, and the
layout checks of the providers whose requests they use. -/
structure Setting (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (traces : List (Option Trace)) (events : List Event)
    (d : Decoders) : Prop where
  store : Store key params pvs heights traces events d
  checked : checkInventory key = true
  get : Arrays.checkGet key = true
  levelRows : Levels.checkAir key = true
  levelParams : Nested.HeaderRest.checkLevelParams key = true
  predicates : Levels.Predicates.checkInventory key = true
  spans : Spans.checkInventory key = true
  level : d.readLevel = Levels.read traces
  levels : d.readLevels = Arrays.readLevels traces

/-- The columns that every row of one loop repeats: the slots of the former
and of the recursor, the constructor array, the unshifted universe list, the
recursor constant, the major premise and whether the former is a `Prop`. -/
structure Key where
  former : F
  recursor : F
  ctors : F
  plain : F
  head : F
  major : F
  prop : F

def Key.fields (K : Key) : List F :=
  [K.former, K.recursor, K.ctors, K.plain, K.head, K.major, K.prop]

theorem Key.eq_of_fields {K L : Key} (h : K.fields = L.fields) : K = L := by
  cases K; cases L
  simpa [Key.fields] using h

/-- The unit request that names the digest `out` as the extension of `name` by `rec`. The
meaning of the compression belongs to the name commitments. -/
def AppendsRec (params : Array F) (events : List Event) (name out : List F) : Prop :=
  name.length = 8 ∧ out.length = 8 ∧ ((2, ExportCore.paramDigest params 192 ++ name ++
    List.zipWith (· + ·) (ExportCore.paramDigest params 193) out), (1 : F)) ∈ events

/-- The decoded header of a direct block at one key. `q` is the rank of the
block, `first` the first rank of its span, `nu` its number of universes. -/
structure Header (traces : List (Option Trace)) (events : List Event) (d : Decoders)
    (K : Key) (q first nu ty recTy : F) (name recName : List F) (large : Bool) (l : Level) : Prop where
  former : SlotAt events K.former 4 nu ty 0 q name
  recursor : ∃ nuR : F, SlotAt events K.recursor 6 nuR recTy 0 q recName ∧
    nuR.val = nu.val + large.toNat
  small : nu.val < 2 ^ 28
  plain : d.readLevels K.plain = universes nu.val 0
  head : readExpr d traces K.head =
    .const (d.slot K.recursor) (universes (nu.val + large.toNat) 0)
  major : readExpr d traces K.major = .const (d.slot K.former) (universes nu.val large.toNat)
  motive : ∃ rest, readExpr d traces recTy =
    .pi (.pi (readExpr d traces K.major) (.sort (if large then .param 0 else .zero))) rest
  sort : readExpr d traces ty = .sort l
  elimination : (K.prop = 0 ∧ Core.Pos l ∧ large = true) ∨
    (K.prop = 1 ∧ Core.Zero l ∧ large = ((Arrays.readArray d traces K.ctors).length == 1))
  nonempty : 0 < (Arrays.readArray d traces K.ctors).length
  span : ((59, [1, K.ctors, first, q]), (1 : F)) ∈ events
  formed : ∃ sort rank u, ((18, [recTy, sort, rank]), (1 : F)) ∈ events ∧
    readExpr d traces sort = .sort u ∧ (-1 + q + rank * -1).val < 2 ^ 28

/-- The end of the constructor loop at one key: the whole constructor array,
the rule array of the recursor and the final result of the recursor type. -/
structure Closing (traces : List (Option Trace)) (events : List Event) (d : Decoders)
    (K : Key) (isK rules result flag : F) (large : Bool) : Prop where
  loop : ∃ chains, ((51, K.fields ++ [isK, K.ctors, rules, result, flag] ++ chains), (1 : F)) ∈ events
  result : readExpr d traces result = .pi (readExpr d traces K.major)
    (.app (.bvar ((Arrays.readArray d traces K.ctors).length + 1)) (.bvar 0))
  isK : (isK = 1 ∧ K.prop = 1 ∧ large = true ∧ flag = 0) ∨
    (isK = 0 ∧ (K.prop = 0 ∨ large = false ∨ flag = 1))

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {m : LevelNorm.Member}

/-- A universe list whose entries are consecutive parameters. -/
theorem Setting.universes_of_live (set : Setting key params pvs heights traces events d)
    (live : Active params events m r) {id start : Nat} {base : Swirl.Expr}
    (mem : Constructors.levels m.selector id start ∈ m.reads)
    (sent : need m.selector 48 [c id, base] ∈ m.reads) :
    d.readLevels (cell r.cur id) =
      universes (cell r.cur (start+3)).val (total params r base).val := by
  have read := Nested.HeaderRest.levelParams_of_request set.store.batch set.store.arrays set.levelRows
    set.levelParams (live.request sent)
  simp only [total] at read
  rw [set.levels, read, (levels_length set.store live mem).1]
  simp [universes, Nested.HeaderRest.levelRange, Nat.add_comm]

theorem Setting.level_of_live (set : Setting key params pvs heights traces events d)
    (live : Active params events m r) {id start : Nat} (mem : Constructors.level m.selector id start ∈ m.reads) :
    LevelMax.Shape (Levels.read traces) (cell r.cur id) (cell r.cur start) (cell r.cur (start+1))
      (cell r.cur (start+2)) :=
  (LevelMax.record set.store.batch set.levelRows (fields_of_live live mem)).shape

/-- A boolean column. -/
theorem bit_of_live (live : Active params events m r) {col : Nat}
    (mem : on m.selector (c col *ₑ (k (-1) +ₑ c col)) ∈ m.zeros) :
    cell r.cur col = 0 ∨ cell r.cur col = 1 := by
  have zero := live.poly mem
  simp only [total] at zero
  rcases (babyBear_mul_eq_zero _ _).mp zero with off | one
  · exact .inl off
  · exact .inr (by grind)

theorem count_small (set : Setting key params pvs heights traces events d)
    (live : Active params events m r) (mem : Constructors.levels m.selector 42 43 ∈ m.reads)
    (count : eq m.selector 46 (c 10) ∈ m.zeros) : (cell r.cur 10).val < 2 ^ 28 := by
  have bound := (levels_length set.store live mem).2
  rwa [show cell r.cur (43 + 3) = cell r.cur 10 from live.column (rhs := c 10) count] at bound

/-- The two header rows. The columns of the second are shifted by `s` after the
flag of large elimination, whose universe shift is `base`. -/
inductive Shape : LevelNorm.Member → Nat → Swirl.Expr → Swirl.Expr → Swirl.Expr → Prop
  | direct : Shape admDirect 0 (k 1) (k 0) (k 0)
  | prop : Shape admProp 2 (c 104) (k 1) (c 207)

local macro "listed" shape:ident : tactic => `(tactic| (cases $shape:ident <;> decide))

/-- The columns that both header rows treat alike. -/
theorem header_of_shape (set : Setting key params pvs heights traces events d) {s : Nat}
    {base prop isK : Swirl.Expr} (shape : Shape m s base prop isK) (live : Active params events m r)
    {large : Bool} (shift : (total params r base).val = large.toNat)
    (arity : (cell r.cur 50).val = (cell r.cur 10).val + large.toNat)
    (eliminator : Levels.read traces (cell r.cur (142+s)) = if large then .param 0 else .zero)
    (elimination : (total params r prop = 0 ∧ Core.Pos (d.readLevel (cell r.cur (105+s))) ∧ large = true) ∨
      (total params r prop = 1 ∧ Core.Zero (d.readLevel (cell r.cur (105+s))) ∧
        large = ((Arrays.readArray d traces (cell r.cur 32)).length == 1)))
    (flag : (total params r isK = 1 ∧ total params r prop = 1 ∧ large = true ∧ cell r.cur (204+s) = 0) ∨
      (total params r isK = 0 ∧ (total params r prop = 0 ∨ large = false ∨ cell r.cur (204+s) = 1))) :
    let K : Key := ⟨cell r.cur 8, cell r.cur 48, cell r.cur 32, cell r.cur 42, cell r.cur 72,
      cell r.cur (121+s), total params r prop⟩
    Header traces events d K (cell r.cur 97) (cell r.cur 39) (cell r.cur 10) (cell r.cur 11)
        (cell r.cur 51) (L.cols r.cur 16 8) (L.cols r.cur 56 8) large (d.readLevel (cell r.cur (105+s))) ∧
      Closing traces events d K (total params r isK) (cell r.cur 90) (cell r.cur (171+s))
        (cell r.cur (204+s)) large ∧
      AppendsRec params events (L.cols r.cur 16 8) (L.cols r.cur 56 8) := by
  intro K
  have store := set.store
  have ctors := list_of_live store live (id := 32) (start := 33) (by listed shape)
  have plainLength := levels_length store live (id := 42) (start := 43) (by listed shape)
  have count : cell r.cur 46 = cell r.cur 10 := live.column (rhs := c 10) (by listed shape)
  have small : (cell r.cur 10).val < 2 ^ 28 := count ▸ plainLength.2
  have plain := set.universes_of_live live (id := 42) (start := 43) (base := k 0)
    (by listed shape) (by listed shape)
  have full := set.universes_of_live live (id := 75) (start := 166+s) (base := k 0)
    (by listed shape) (by listed shape)
  have shifted := set.universes_of_live live (id := 130+s) (start := 136+s) (base := base)
    (by listed shape) (by listed shape)
  rw [show cell r.cur (43 + 3) = _ from count] at plain
  rw [show cell r.cur (166 + s + 3) = cell r.cur 50 from live.column (rhs := c 50) (by listed shape),
    arity] at full
  rw [show cell r.cur (136 + s + 3) = cell r.cur 10 from live.column (rhs := c 10) (by listed shape),
    shift] at shifted
  have head := node_const store live (id := 72) (start := 73) (by listed shape) (by listed shape)
  rw [show cell r.cur (73 + 1) = cell r.cur 48 from live.column (rhs := c 48) (by listed shape),
    show d.readLevels (cell r.cur (73 + 2)) = _ from full] at head
  have major := node_const store live (id := 121+s) (start := 128+s) (by listed shape) (by listed shape)
  rw [show cell r.cur (128 + s + 1) = cell r.cur 8 from live.column (rhs := c 8) (by listed shape),
    show cell r.cur (128 + s + 2) = cell r.cur (130 + s) from by rw [Nat.add_right_comm],
    shifted] at major
  have former := slot_of_live live (id := 8) (start := 9) (by listed shape)
  rw [show cell r.cur 9 = 4 from live.column (rhs := k 4) (by listed shape),
    show cell r.cur (9 + 4) = 0 from live.poly (e := c 13) (by listed shape),
    show cell r.cur (9 + 6) = cell r.cur 97 from live.column (rhs := c 97) (by listed shape)] at former
  have recursor := slot_of_live live (id := 48) (start := 49) (by listed shape)
  rw [show cell r.cur 49 = 6 from live.column (rhs := k 6) (by listed shape),
    show cell r.cur (49 + 4) = 0 from live.poly (e := c 53) (by listed shape),
    show cell r.cur (49 + 6) = cell r.cur 97 from live.column (rhs := c 97) (by listed shape)] at recursor
  have outer := node_pi store live (id := 51) (start := 112+s) (by listed shape) (by listed shape)
  have motive := node_pi store live (id := 113+s) (start := 120+s) (by listed shape) (by listed shape)
  have motiveSort := node_sort store live (id := 122+s) (start := 141+s) (by listed shape) (by listed shape)
  have sort := node_sort store live (id := 11) (start := 104+s) (by listed shape) (by listed shape)
  have formedSort := node_sort store live (id := 81) (start := 82) (by listed shape) (by listed shape)
  have positive : 0 < (cell r.cur 36).val := by
    have gap : (-1 + cell r.cur 36).val < 2 ^ 28 :=
      live.bound (s := ⟨c m.selector, k (-1) +ₑ c 36, 102, 103⟩) (by listed shape) live.live
    rcases Nat.eq_zero_or_pos (cell r.cur 36).val with zero | pos
    · have : cell r.cur 36 = 0 := Fin.ext zero
      rw [this] at gap
      exact absurd gap (by decide)
    · exact pos
  have result := node_pi store live (id := 171+s) (start := 172+s) (by listed shape) (by listed shape)
  have body := node_app store live (id := 174+s) (start := 180+s) (by listed shape) (by listed shape)
  have fn := node_bvar store live (id := 181+s) (start := 188+s) (by listed shape) (by listed shape)
  have arg := node_bvar store live (id := 182+s) (start := 196+s) (by listed shape) (by listed shape)
  rw [show cell r.cur (188 + s + 1) = 1 + cell r.cur 36 from
    live.column (rhs := k 1 +ₑ c 36) (by listed shape), succ_val ctors.2.1] at fn
  rw [show cell r.cur (196 + s + 1) = 0 from live.poly (e := c (196+s+1)) (by listed shape)] at arg
  simp only [Nat.add_right_comm _ s, Nat.reduceAdd] at outer motive motiveSort sort formedSort result body
  refine ⟨⟨former, ⟨_, recursor, arity⟩, small, plain, head, major,
    ⟨readExpr d traces (cell r.cur (114+s)), ?_⟩, sort, elimination, ?_,
    live.request (bus := 59) (message := [k 1, c 32, c 39, c 97]) (by listed shape),
    ⟨cell r.cur 81, cell r.cur (163+s), _,
      live.request (bus := 18) (message := [c 51, c 81, c (163+s)]) (by listed shape), formedSort, ?_⟩⟩,
    ⟨?_, ?_, flag⟩, ?_⟩
  · rw [outer, motive, motiveSort, set.level, eliminator]
  · change 0 < (Arrays.readArray d traces (cell r.cur 32)).length
    rw [ctors.1]
    exact positive
  · exact live.bound (s := ⟨c m.selector, k (-1) +ₑ c 97 +ₑ (c (163+s) *ₑ k (-1)), 164+s, 165+s⟩)
      (by listed shape) live.live
  · cases shape
    · exact ⟨_, live.request (bus := 51) (message := [c 8, c 48, c 32, c 42, c 72, c 121, k 0, k 0, c 32,
        c 90, c 171, c 204, c 205, c 206, c 207, c 208, c 209, c 210, c 211, c 212, c 213, c 214, c 215,
        c 216, c 217, c 218, c 219, c 220]) (by decide)⟩
    · exact ⟨_, live.request (bus := 51) (message := [c 8, c 48, c 32, c 42, c 72, c 123, k 1, c 207, c 32,
        c 90, c 173, c 206, c 208, c 209, c 210, c 211, c 212, c 213, c 214, c 215, c 216, c 217,
        c 218, c 219, c 220, c 221, c 222, c 223]) (by decide)⟩
  · rw [result, show cell r.cur (173 + s) = cell r.cur (121 + s) from
        live.column (col := 173+s) (rhs := c (121+s)) (by listed shape), body, fn, arg]
    change _ = VLean.Expr.pi _ (.app (.bvar ((Arrays.readArray d traces (cell r.cur 32)).length + 1)) _)
    rw [ctors.1]
    rfl
  · have named (i : Nat) (hi : i < 8) : cell r.cur (56+i) = cell r.cur (155+s+i) := by
      have mem : eq m.selector (56+i) (c (155+s+i)) ∈ m.zeros := by
        have : eq m.selector (56+i) (c (155+s+i)) ∈ recName m.selector (155+s) :=
          List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
        cases shape <;> exact List.mem_append_right _ this
      exact live.column mem
    have sent := live.request (bus := 2) (message := (appendRec m.selector (155+s)).message) (by
      cases shape <;> exact List.mem_cons_self)
    have result : L.cols r.cur 56 8 = (List.range 8).map fun i => cell r.cur (155+s+i) := by
      rw [L.cols, List.range'_eq_map_range, List.map_map]
      exact List.map_congr_left fun i mem => named i (List.mem_range.mp mem)
    refine ⟨by simp [L.cols], by simp [L.cols], ?_⟩
    rw [result]
    simpa [appendRec, need, ExportCore.paramDigest, L.cols, List.range_succ, List.range', total] using sent

/-- A header at one key together with the end of its loop and the request that
derives the name of the recursor. -/
def BlockAt (params : Array F) (traces : List (Option Trace)) (events : List Event) (d : Decoders) (K : Key)
    (q first : F) : Prop :=
  ∃ nu ty recTy name recName large l isK rules result flag,
    Header traces events d K q first nu ty recTy name recName large l ∧
      Closing traces events d K isK rules result flag large ∧ AppendsRec params events name recName

theorem block_of_direct (set : Setting key params pvs heights traces events d)
    (live : Active params events admDirect r) :
    BlockAt params traces events d ⟨cell r.cur 8, cell r.cur 48, cell r.cur 32, cell r.cur 42, cell r.cur 72,
      cell r.cur 121, 0⟩ (cell r.cur 97) (cell r.cur 39) := by
  have small := count_small set live (by decide) (by decide)
  have eliminator := (set.level_of_live live (id := 142) (start := 149) (by decide)).isParam
    (live.column (rhs := k 1) (by decide))
  rw [show cell r.cur (149 + 1) = 0 from live.poly (e := c 150) (by decide)] at eliminator
  have pos := Levels.Predicates.pos_of_request set.store.batch set.levelRows set.predicates
    (live.request (bus := 17) (message := [c 105]) (by decide))
  have facts := header_of_shape set .direct live (large := true) rfl
    (by rw [show cell r.cur 50 = 1 + cell r.cur 10 from live.column (rhs := k 1 +ₑ c 10) (by decide),
      succ_val small]; rfl) eliminator (.inl ⟨rfl, by rw [set.level]; exact pos, rfl⟩)
    (.inr ⟨rfl, .inl rfl⟩)
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, facts⟩

theorem block_of_prop (set : Setting key params pvs heights traces events d)
    (live : Active params events admProp r) :
    BlockAt params traces events d ⟨cell r.cur 8, cell r.cur 48, cell r.cur 32, cell r.cur 42, cell r.cur 72,
      cell r.cur 123, 1⟩ (cell r.cur 97) (cell r.cur 39) := by
  have small := count_small set live (by decide) (by decide)
  have ctors := list_of_live set.store live (id := 32) (start := 33) (by decide)
  have test := live.test (value := k (-1) +ₑ c 36) (bit := 104) (inverse := 105) (by decide)
  have zero := Levels.Predicates.zero_of_request set.store.batch set.levelRows set.predicates
    (live.request (bus := 16) (message := [c 107]) (by decide))
  have arity : cell r.cur 50 = cell r.cur 10 + cell r.cur 104 :=
    live.column (rhs := c 10 +ₑ c 104) (by decide)
  have shape := set.level_of_live live (id := 144) (start := 151) (by decide)
  have kind : cell r.cur 151 = cell r.cur 104 := live.column (rhs := c 104) (by decide)
  have index : cell r.cur (151 + 1) = 0 := live.poly (e := c 152) (by decide)
  have isK := live.poly (e := c 104 *ₑ (k 1 +ₑ (c 206 *ₑ k (-1))) -ₑ c 207) (by decide)
  have flag := bit_of_live live (col := 206) (by decide)
  simp only [total] at isK
  by_cases one : (Arrays.readArray d traces (cell r.cur 32)).length = 1
  · have single : -1 + cell r.cur 36 = 0 := by
      have : cell r.cur 36 = 1 := Fin.ext (ctors.1.symm.trans one)
      rw [this]; decide
    rw [ite_eq_left (show total params r (k (-1) +ₑ c 36) = 0 from single)] at test
    rw [test] at arity kind isK
    have facts := header_of_shape set .prop live (large := true)
      (by simp only [total, test]; rfl)
      (by rw [arity, show cell r.cur 10 + 1 = 1 + cell r.cur 10 by grind, succ_val small]; rfl)
      (by have param := shape.isParam kind; rw [index] at param; exact param)
      (.inr ⟨rfl, by rw [set.level]; exact zero, by simp [one]⟩)
      (by
        rcases flag with off | on
        · exact .inl ⟨by change cell r.cur 207 = 1; rw [off] at isK; grind, rfl, rfl, off⟩
        · exact .inr ⟨by change cell r.cur 207 = 0; rw [on] at isK; grind, .inr (.inr on)⟩)
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, facts⟩
  · have several : -1 + cell r.cur 36 ≠ 0 := by
      intro zero
      have : cell r.cur 36 = 1 := by grind
      exact one (ctors.1.trans (congrArg Fin.val this))
    rw [ite_eq_right (show ¬ total params r (k (-1) +ₑ c 36) = 0 from several)] at test
    rw [test] at arity kind isK
    have facts := header_of_shape set .prop live (large := false)
      (by simp only [total, test]; rfl)
      (by rw [arity]; simp)
      (shape.isZero kind)
      (.inr ⟨rfl, by rw [set.level]; exact zero, by simp [one]⟩)
      (.inr ⟨by change cell r.cur 207 = 0; grind, .inr (.inl rfl)⟩)
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, facts⟩

/-- Every request for the header of a direct block is answered by one of the
two admission rows. -/
theorem block_of_request (set : Setting key params pvs heights traces events d) {K : Key}
    {q first : F} {chain : List F}
    (sent : ((52, K.fields ++ [q, first] ++ chain), (1 : F)) ∈ events) :
    BlockAt params traces events d K q first := by
  obtain ⟨m, among, r, live, message⟩ := provider_of_request set.store.batch
    (bus_of_inventory set.checked (bus := 52) (members := blockMembers) (by simp [buses])) (by decide) sent
  obtain ⟨former, recursor, ctors, plain, head, major, prop⟩ := K
  simp only [blockMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl <;>
    simp only [admDirect, admProp, List.map_cons, total, Key.fields, List.cons_append, List.nil_append,
      List.cons.injEq] at message <;>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := message
  · exact block_of_direct set live
  · exact block_of_prop set live

/-- Two requests for the header at one key name the same rank and span. -/
theorem Header.agree (set : Setting key params pvs heights traces events d) {K : Key}
    {q first nu ty recTy q' first' nu' ty' recTy' : F} {name recName name' recName' : List F}
    {large large' : Bool} {l l' : Level}
    (left : Header traces events d K q first nu ty recTy name recName large l)
    (right : Header traces events d K q' first' nu' ty' recTy' name' recName' large' l') :
    q = q' ∧ first = first' ∧ nu = nu' ∧ ty = ty' ∧ recTy = recTy' ∧ name = name' ∧
      recName = recName' ∧ large = large' ∧ l = l' := by
  obtain ⟨_, nus, tys, _, ranks, names⟩ := left.former.agree set.store right.former
  obtain ⟨_, slot, value⟩ := left.recursor
  obtain ⟨_, slot', value'⟩ := right.recursor
  obtain ⟨_, arities, recTys, _, _, recNames⟩ := slot.agree set.store slot'
  subst nus tys ranks names arities recTys recNames
  have bounds := Spans.staged_bounds set.store.batch set.spans left.span
  have bounds' := Spans.staged_bounds set.store.batch set.spans right.span
  have firsts := (Spans.intersecting_agree set.store.batch set.spans left.span right.span
    ⟨by omega, by omega⟩).2.2.1
  have larges : large = large' := by
    rw [value] at value'
    cases large <;> cases large' <;> simp_all
  have levels := left.sort.symm.trans right.sort
  exact ⟨rfl, firsts, rfl, rfl, rfl, rfl, rfl, larges, by simpa using levels⟩

end VLean.K.Family.Constructors
