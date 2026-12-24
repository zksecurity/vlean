import Proof.K.GroupedExport.Nested
import Proof.K.GroupedExport.Names
import Proof.K.Arrays.Get
import Proof.J0.Game

/-! One Slot index for the recursor of a member of a nested block. A row
that computes a recursor head reads the name of an inductive type of
the block, derives the recursor's name from it by logged compressions,
and requests the recursor's Slot index under this name. The recursor of
an original member takes the name of the member's own type under a
fixed prefix. An auxiliary recursor takes the name of the first type and
the decimal digits of its position. Two head rows with the same block
and member index derive the same name when the log has one output for
each input, and then the name table gives them the same Slot index. -/

set_option autoImplicit false
namespace VLean.K.GroupedExport
open Swirl J0 Expressions ExportCore

/-- One output for each pair of inputs. -/
def Functional (log : Log) : Prop :=
  ∀ x ∈ log, ∀ y ∈ log, x.left = y.left → x.right = y.right → x.out = y.out

/-- The log of a permutation is a function of its inputs. -/
theorem functional_logOf (p : Equiv.Perm EndToEnd.Block) (seen : Finset EndToEnd.Block) :
    Functional (Encoding.logOf p seen) := by
  intro x hx y hy left right
  obtain ⟨u, _, rfl⟩ := (Encoding.mem_logOf p seen x).mp hx
  obtain ⟨v, _, rfl⟩ := (Encoding.mem_logOf p seen y).mp hy
  have unpacked {a b : EndToEnd.Digest} (e : Encoding.unpack a = Encoding.unpack b) : a = b := by
    rw [← Encoding.pack_unpack a, ← Encoding.pack_unpack b]
    congr 1
  have same : u = v := Prod.ext (unpacked left) (unpacked right)
  rw [same]

namespace Heads
open Nested Names

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The entry of a block at an index is a constant, and the name is in
the Slot record of this constant. -/
def SourceName (events : List Event) (block index : F) (name : Digest) : Prop :=
  ∃ (entry tag ind : F) (rest fields : List F),
    ((8, [block, index, entry]), (1 : F)) ∈ events ∧
    ((3, entry :: tag :: ind :: rest), (1 : F)) ∈ events ∧
    ((7, ind :: fields), (1 : F)) ∈ events ∧ (fields.drop 7).take 8 = name

/-- The number of original types of a block. -/
def BlockSize (events : List Event) (block len : F) : Prop :=
  ∃ (snoc prior last : F) (rest : List F),
    ((5, block :: snoc :: prior :: last :: len :: rest), (1 : F)) ∈ events

/-- The prefix of the name of a member's own recursor, from the setup. -/
def pre (params : Array F) : Digest := (List.range 8).map fun i => cell params (192 + 2 * i)

def shift (params : Array F) : Digest := (List.range 8).map fun i => cell params (193 + 2 * i)

/-- The digest in a logged output. The request states it as a sum with
the parameters of `shift`, relative to the prefix. -/
def recover (params : Array F) (out : Digest) : Digest :=
  List.zipWith (· - ·) (List.zipWith (· - ·) out (pre params)) (shift params)

/-- The recursor of an original member: its name is the logged
compression of the prefix with the name of the member's own type. -/
def Original (log : Log) (events : List Event) (params : Array F) (block member : F)
    (name : Digest) : Prop :=
  ∃ (source out : Digest) (len : F),
    SourceName events block member source ∧ BlockSize events block len ∧ member.val < len.val ∧
    (⟨pre params, source, out⟩ : Call) ∈ log ∧ name = recover params out

/-- The header of the name `rec_` with one or two decimal digits. -/
def suffix (two tens ones : F) : Digest :=
  [33, 5 + two, 114, 101, 99, 95, 48 + ones + two * (ones * -1 + tens), two * (48 + ones)]

/-- An auxiliary recursor: its position after the original types has
the decimal digits `tens` and `ones` without a leading zero, and its
name is the logged hash of these digits under the name of the first
type. -/
def Auxiliary (log : Log) (events : List Event) (block member : F) (name : Digest) : Prop :=
  ∃ (source state : Digest) (len two tens ones : F),
    SourceName events block 0 source ∧ BlockSize events block len ∧ len.val ≤ member.val ∧
    1 + len * -1 + member = ones + tens * 10 ∧ tens.val < 10 ∧ ones.val < 10 ∧
    (two = 0 ∧ tens = 0 ∨ two = 1 ∧ tens ≠ 0) ∧
    (⟨zero, suffix two tens ones, state⟩ : Call) ∈ log ∧ (⟨state, source, name⟩ : Call) ∈ log

/-- The name that a block gives to the recursor at a member index. -/
def RecName (log : Log) (events : List Event) (params : Array F) (block member : F)
    (name : Digest) : Prop :=
  Original log events params block member name ∨ Auxiliary log events block member name

/-- The registers that read the name of the type at an index of the
block in column 67, and the size of the block. -/
def sourceShape (a : Air) (gate : Nat) (index : Swirl.Expr) (entry : Nat) : Bool :=
  a.interactions.contains ⟨8, [c 67, index, c entry], c gate, 1⟩ &&
  a.interactions.contains
    ⟨3, [c entry, c (entry + 1), c (entry + 2)] ++ (List.range' (entry + 3) 6).map c, c gate, 1⟩ &&
  a.zeros.contains (.mul (c gate) (.sub (c (entry + 2)) (c 74))) &&
  a.interactions.contains ⟨7, c 74 :: (List.range' 75 23).map c, c gate, 1⟩ &&
  a.interactions.contains ⟨5, [c 67, c 68, c 69, c 70, c 71, c 72, c 73], c gate, 1⟩

def originalName : Interaction :=
  ⟨2, (Limbs.params 192).exprs ++ (Limbs.row 82).exprs ++
    (List.range 8).map (fun i => .add (.param (193 + 2 * i)) (c (331 + i))), c 52, 1⟩

/-- Selector 52 of AIR 242: the member index in column 121 is below the
block size, and the name in the recursor's Slot record is the computed
one. -/
def originalShape (a : Air) : Bool :=
  sourceShape a 52 (c 121) 109 &&
  Range.splitMatches a (c 52) (c 121) (c 122) (c 123) &&
  Range.splitMatches a (c 52) (.add (.add (k (-1)) (c 71)) (minus (c 121))) (c 249) (c 250) &&
  a.interactions.contains originalName &&
  Address.tied a (c 52) (Limbs.row 192).exprs (Limbs.row 331).exprs &&
  a.interactions.contains ⟨75, c 67 :: c 184 :: (Limbs.row 192).exprs, c 52, 1⟩

/-- The flag of two digits, the absent leading zero, the decimal value
and the two last characters of the name. -/
def digitZeros : List Swirl.Expr :=
  [.mul (c 53) (.mul (c 206) (.add (k (-1)) (c 206))),
   .mul (.mul (c 53) (.add (k 1) (minus (c 206)))) (c 200),
   .mul (c 53) (.sub (.mul (c 206) (.add (k (-1)) (c 200))) (c 313)),
   .mul (c 53) (.sub (.add (.add (k 1) (minus (c 71))) (c 110))
     (.add (c 173) (.mul (c 200) (k 10)))),
   .mul (c 53) (.sub (.mul (c 206) (.add (minus (c 173)) (c 200))) (c 314)),
   .mul (c 53) (.sub (.mul (c 206) (.add (k 48) (c 173))) (c 315))]

def digitLookups : List Interaction :=
  [⟨0, [c 200], c 53, 1⟩, ⟨0, [.add (k 65526) (c 200)], c 53, 1⟩,
   ⟨0, [c 173], c 53, 1⟩, ⟨0, [.add (k 65526) (c 173)], c 53, 1⟩, ⟨0, [c 313], c 53, 1⟩]

def auxiliaryHeader : Interaction :=
  ⟨2, List.replicate 8 (k 0) ++
    [k 33, .add (k 5) (c 206), k 114, k 101, k 99, k 95, .add (.add (k 48) (c 173)) (c 314),
      c 315] ++ (Limbs.row 316).exprs, c 53, 1⟩

/-- Selector 53 of AIR 242: the member index in column 110 is not below
the block size. -/
def auxiliaryShape (a : Air) : Bool :=
  sourceShape a 53 (k 0) 98 &&
  Range.splitMatches a (c 53) (c 110) (c 111) (c 112) &&
  Range.splitMatches a (c 53) (.add (minus (c 71)) (c 110)) (c 247) (c 248) &&
  digitZeros.all a.zeros.contains && digitLookups.all a.interactions.contains &&
  a.interactions.contains auxiliaryHeader &&
  a.interactions.contains (compressStep 53 316 82 324) &&
  Address.tied a (c 53) (Limbs.row 184).exprs (Limbs.row 324).exprs &&
  a.interactions.contains ⟨75, c 67 :: c 176 :: (Limbs.row 184).exprs, c 53, 1⟩

def checkInventory (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => a.id != 242 || (originalShape a && auxiliaryShape a)

/- Executable check against the decoded production fixture. -/
#guard Generated.candidateCircuit.any fun key =>
  checkInventory key && Arrays.checkGet key

/- The two selectors are those of the head rows, with the member index
and the Slot index in the columns that bus 413 and the export use. -/
example : starts.map (fun s => (s.gate, s.member, s.slot)) = [(52, 121, 184), (53, 110, 176)] := by
  decide

/-- The provider row of a nested recursor is a head row with the route's
selector and Slot index, and with the coordinates of its request. -/
private theorem start_of_ending : routes.all (fun route =>
    match ending route.air route.register with
    | none => true
    | some e => starts.any fun s => s.gate == route.gateCol && s.slot == route.occurrence &&
        (e.request.message.take 3 ++ (e.request.message.drop 4).take 1 ==
          [c 67, c s.family, c s.member, c s.rules])) = true := by decide

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {a : Air} {r : Frame} {out : List Event} {block index member : F} {name name' : Digest}

private theorem indexed_get {arr : List F} {i : Nat} {x : F} (h : Arrays.Indexed arr i x) :
    arr[i]? = some x := by
  induction h with
  | last p x i len =>
    have at_end : i = p.length := by simpa using len.symm
    subst at_end
    simp
  | prev p x tail i before _ ih =>
    have inside : i < p.length := by simpa using before
    rw [List.getElem?_append_left inside]
    exact ih

theorem SourceName.unique (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) (gets : Arrays.checkGet key = true)
    (left : SourceName events block index name) (right : SourceName events block index name') :
    name = name' := by
  obtain ⟨entry, tag, ind, rest, fields, get, expr, slot, rfl⟩ := left
  obtain ⟨entry', tag', ind', rest', fields', get', expr', slot', rfl⟩ := right
  have same := (indexed_get (Arrays.indexed (b := .expr) batch arrays gets get)).symm.trans
    (indexed_get (Arrays.indexed (b := .expr) batch arrays gets get'))
  cases Option.some.inj same
  obtain ⟨_, balance, onlyBus⟩ := batch.balance
  have record := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance onlyBus
    (by decide) expr expr'
  simp only [List.cons.injEq] at record
  obtain ⟨-, rfl, -⟩ := record
  rw [Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance onlyBus
    (by decide) slot slot']

theorem BlockSize.unique {len len' : F} (batch : Batch key params pvs heights traces events)
    (left : BlockSize events block len) (right : BlockSize events block len') : len = len' := by
  obtain ⟨snoc, prior, last, rest, sent⟩ := left
  obtain ⟨snoc', prior', last', rest', sent'⟩ := right
  obtain ⟨_, balance, onlyBus⟩ := batch.balance
  have record := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance onlyBus
    (by decide) sent sent'
  simp only [List.cons.injEq] at record
  exact record.2.2.2.1

theorem BlockSize.bound {len : F} (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) (size : BlockSize events block len) :
    len.val < 2 ^ 28 := by
  obtain ⟨snoc, prior, last, rest, sent⟩ := size
  exact (Arrays.view (b := .expr) batch arrays sent).bound

private theorem decimal {tens ones : F} (ht : tens.val < 10) (ho : ones.val < 10) :
    (ones + tens * 10).val = ones.val + 10 * tens.val := by
  rw [Fin.val_add, Fin.val_mul]
  change (ones.val + tens.val * 10 % 2013265921) % 2013265921 = _
  rw [Nat.mod_eq_of_lt (a := tens.val * 10) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- A block gives one name to the recursor at a member index. -/
theorem RecName.unique (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) (gets : Arrays.checkGet key = true)
    (functional : Functional log)
    (left : RecName log events params block member name)
    (right : RecName log events params block member name') : name = name' := by
  rcases left with ⟨source, out, len, named, size, below, call, rfl⟩ |
    ⟨source, state, len, two, tens, ones, named, size, above, value, ht, ho, flag, first, second⟩
  · rcases right with ⟨source', out', len', named', size', below', call', rfl⟩ |
      ⟨source', state', len', two', tens', ones', named', size', above', _⟩
    · cases SourceName.unique batch arrays gets named named'
      have same : out = out' := functional _ call _ call' rfl rfl
      rw [same]
    · cases size.unique batch size'
      omega
  · rcases right with ⟨source', out', len', named', size', below', _⟩ |
      ⟨source', state', len', two', tens', ones', named', size', above', value', ht', ho', flag',
        first', second'⟩
    · cases size.unique batch size'
      omega
    · cases SourceName.unique batch arrays gets named named'
      cases size.unique batch size'
      have digits := congrArg Fin.val (value.symm.trans value')
      rw [decimal ht ho, decimal ht' ho'] at digits
      have sameTens : tens = tens' := Fin.ext (by omega)
      have sameOnes : ones = ones' := Fin.ext (by omega)
      subst sameTens sameOnes
      have sameTwo : two = two' := by
        rcases flag with ⟨rfl, none⟩ | ⟨rfl, some⟩ <;> rcases flag' with ⟨rfl, none'⟩ | ⟨rfl, some'⟩
        · rfl
        · exact (some' none).elim
        · exact (some none').elim
        · rfl
      subst sameTwo
      cases functional _ first _ first' rfl rfl
      exact functional _ second _ second' rfl rfl

private theorem source_of_row {gate entry : Nat} {index : Swirl.Expr}
    (shape : sourceShape a gate index entry = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur gate = 1) :
    SourceName events (cell r.cur 67) (total params r index) (rowDigest r 82) ∧
      BlockSize events (cell r.cur 67) (cell r.cur 71) := by
  simp only [sourceShape, Bool.and_eq_true, List.contains_iff_mem] at shape
  obtain ⟨⟨⟨⟨get, expr⟩, tie⟩, slot⟩, size⟩ := shape
  have send {it : Interaction} (mem : it ∈ a.interactions) : emit params r it ∈ events :=
    included _ (L.row_emit accepted mem)
  have got := send get
  have read := send expr
  have stored := send slot
  have sized := send size
  simp only [emit, List.map_cons, List.map_nil, List.cons_append, List.nil_append, total, live]
    at got read stored sized
  have const : cell r.cur (entry + 2) = cell r.cur 74 := by
    have z := (row_total accepted).1 _ tie
    simp only [total, live] at z
    grind
  rw [const] at read
  exact ⟨⟨_, _, _, _, _, got, read, stored, rfl⟩, ⟨_, _, _, _, sized⟩⟩

private theorem original_of_row (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) (shape : originalShape a = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur 52 = 1) (compress : UnitCompressLogged log events) :
    Original log events params (cell r.cur 67) (cell r.cur 121) (rowDigest r 192) ∧
      ((75, cell r.cur 67 :: cell r.cur 184 :: rowDigest r 192), (1 : F)) ∈ events := by
  simp only [originalShape, Bool.and_eq_true, List.contains_iff_mem] at shape
  obtain ⟨⟨⟨⟨⟨source, memberSplit⟩, below⟩, named⟩, tied⟩, lookup⟩ := shape
  obtain ⟨sourced, size⟩ := source_of_row source accepted included live
  have send {it : Interaction} (mem : it ∈ a.interactions) : emit params r it ∈ events :=
    included _ (L.row_emit accepted mem)
  have small := (Range.split_of_row batch.bounds accepted included memberSplit live).2
  have diff := (Range.split_of_row batch.bounds accepted included below live).2
  have less := (Range.lt28 small (size.bound batch arrays) diff
    (by simp only [total, minus]; grind)).1
  let raw := (List.range 8).map (fun i => cell params (193 + 2 * i) + cell r.cur (331 + i))
  have event : ((2, pre params ++ rowDigest r 82 ++ raw), (1 : F)) ∈ events := by
    simpa only [emit, originalName, List.map_append, Limbs.exprs, List.map_map,
      Function.comp_def, total, rowDigest, pre, raw, live] using send named
  have call := compress _ _ _ (by simp [pre]) (by simp [rowDigest]) (by simp [raw]) event
  have computed : rowDigest r 331 = recover params (List.zipWith (· + ·) raw (pre params)) := by
    apply List.ext_getElem (by simp [recover, raw, pre, shift, rowDigest])
    intro j _ _
    simp only [recover, raw, pre, shift, rowDigest, List.getElem_zipWith, List.getElem_map,
      List.getElem_range]
    grind
  refine ⟨⟨_, _, _, sourced, size, less, call, ?_⟩, ?_⟩
  · rw [tied_digest tied accepted live]
    exact computed
  · simpa only [emit, List.map_cons, total, live, Limbs.exprs, rowDigest, List.map_map,
      Function.comp_def] using send lookup

private theorem digit {x : F} (small : x.val < 2 ^ 16)
    (cap : ((65526 : F) + x).val < 2 ^ 16) : x.val < 10 := by
  rw [Fin.val_add] at cap
  change (65526 + x.val) % 2013265921 < 2 ^ 16 at cap
  rw [Nat.mod_eq_of_lt (by omega)] at cap
  omega

private theorem auxiliary_of_row (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) (shape : auxiliaryShape a = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur 53 = 1) (compress : UnitCompressLogged log events) :
    Auxiliary log events (cell r.cur 67) (cell r.cur 110) (rowDigest r 184) ∧
      ((75, cell r.cur 67 :: cell r.cur 176 :: rowDigest r 184), (1 : F)) ∈ events := by
  simp only [auxiliaryShape, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true]
    at shape
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨source, memberSplit⟩, above⟩, zeros⟩, lookups⟩, header⟩, step⟩, tied⟩,
    lookup⟩ := shape
  obtain ⟨sourced, size⟩ := source_of_row source accepted included live
  have send {it : Interaction} (mem : it ∈ a.interactions) : emit params r it ∈ events :=
    included _ (L.row_emit accepted mem)
  have vanish {z : Swirl.Expr} (mem : z ∈ digitZeros) : total params r z = 0 :=
    (row_total accepted).1 _ (zeros z mem)
  have range {msg : Swirl.Expr} (mem : (⟨0, [msg], c 53, 1⟩ : Interaction) ∈ digitLookups) :
      (total params r msg).val < 2 ^ 16 := by
    have sent := send (lookups _ mem)
    simp only [emit, List.map_cons, List.map_nil, total, live] at sent
    exact batch.bounds.1 _ sent
  have diff := (Range.split_of_row batch.bounds accepted included above live).2
  have notBelow := le28 (size.bound batch arrays) diff
    (show total params r (.add (minus (c 71)) (c 110)) = cell r.cur 110 - cell r.cur 71 by
      simp only [total, minus]; grind)
  have tens := digit (range (msg := c 200) (by simp [digitLookups]))
    (range (msg := .add (k 65526) (c 200)) (by simp [digitLookups]))
  have ones := digit (range (msg := c 173) (by simp [digitLookups]))
    (range (msg := .add (k 65526) (c 173)) (by simp [digitLookups]))
  have leading := range (msg := c 313) (by simp [digitLookups])
  have bit := vanish (z := .mul (c 53) (.mul (c 206) (.add (k (-1)) (c 206))))
    (by simp [digitZeros])
  have single := vanish (z := .mul (.mul (c 53) (.add (k 1) (minus (c 206)))) (c 200))
    (by simp [digitZeros])
  have lead := vanish (z := .mul (c 53) (.sub (.mul (c 206) (.add (k (-1)) (c 200))) (c 313)))
    (by simp [digitZeros])
  have value := vanish (z := .mul (c 53) (.sub (.add (.add (k 1) (minus (c 71))) (c 110))
    (.add (c 173) (.mul (c 200) (k 10))))) (by simp [digitZeros])
  have firstChar := vanish (z := .mul (c 53) (.sub (.mul (c 206)
    (.add (minus (c 173)) (c 200))) (c 314))) (by simp [digitZeros])
  have secondChar := vanish (z := .mul (c 53) (.sub (.mul (c 206) (.add (k 48) (c 173)))
    (c 315))) (by simp [digitZeros])
  simp only [total, minus, live] at tens ones leading bit single lead value firstChar secondChar
  have flag : cell r.cur 206 = 0 ∧ cell r.cur 200 = 0 ∨
      cell r.cur 206 = 1 ∧ cell r.cur 200 ≠ 0 := by
    rcases babyBear_bit (cell r.cur 206) (by grind) with off | on
    · rw [off] at single
      exact .inl ⟨off, by grind⟩
    · refine .inr ⟨on, ?_⟩
      intro none
      have wrapped : cell r.cur 313 = -1 := by
        rw [on, none] at lead
        grind
      rw [wrapped] at leading
      exact absurd leading (by decide)
  have sent : ((2, zero ++ suffix (cell r.cur 206) (cell r.cur 200) (cell r.cur 173) ++
      rowDigest r 316), (1 : F)) ∈ events := by
    have e := send header
    simp only [emit, auxiliaryHeader, List.map_append, List.map_replicate, List.map_cons,
      List.map_nil, total, live, Limbs.exprs, List.map_map, Function.comp_def] at e
    have first : cell r.cur 314 = cell r.cur 206 * (cell r.cur 173 * -1 + cell r.cur 200) := by
      grind
    have second : cell r.cur 315 = cell r.cur 206 * (48 + cell r.cur 173) := by grind
    rw [first, second] at e
    exact e
  have opened := compress _ _ _ (by decide) (by simp [suffix]) (by simp [rowDigest]) sent
  have plain : List.zipWith (· + ·) (rowDigest r 316) zero = rowDigest r 316 := by
    apply List.ext_getElem (by simp [rowDigest, zero])
    intro i _ _
    simp only [zero, List.getElem_zipWith, List.getElem_replicate, Fin.add_zero]
  rw [plain] at opened
  have closed := logged_compressStep compress live (send step)
  rw [← tied_digest tied accepted live] at closed
  refine ⟨⟨_, _, _, _, _, _, sourced, size, notBelow, by grind, tens, ones, flag, opened,
    closed⟩, ?_⟩
  simpa only [emit, List.map_cons, total, live, Limbs.exprs, rowDigest, List.map_map,
    Function.comp_def] using send lookup

/-- A head row names its recursor from its block and member index, and
requests the recursor's Slot index under this name. -/
theorem named_of_row {s : Start} (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) (inv : checkInventory key = true)
    (known : s ∈ starts) (airMem : a ∈ key.circuit.airs) (airId : a.id = 242)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur s.gate = 1) (compress : UnitCompressLogged log events) :
    RecName log events params (cell r.cur 67) (cell r.cur s.member) (rowDigest r (s.slot + 8)) ∧
      ((75, cell r.cur 67 :: cell r.cur s.slot :: rowDigest r (s.slot + 8)), (1 : F)) ∈ events := by
  have shapes := List.all_eq_true.mp inv a airMem
  simp only [airId, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at shapes
  simp only [starts, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl
  · obtain ⟨named, lookup⟩ :=
      original_of_row batch arrays shapes.1 accepted included live compress
    exact ⟨.inl named, lookup⟩
  · obtain ⟨named, lookup⟩ :=
      auxiliary_of_row batch arrays shapes.2 accepted included live compress
    exact ⟨.inr named, lookup⟩

variable {route : Route} {bus : Nat} {occurrence : F} {core : Digest} {e : Ending}

/-- One row per member computes a recursor head: a row with the
coordinates of the provider row reads the provider row's Slot index. -/
theorem oneHead (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) (gets : Arrays.checkGet key = true)
    (inv : checkInventory key = true) (names : Names.checkInventory key = true)
    (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (ended : ending route.air route.register = some e)
    (compress : UnitCompressLogged log events) (functional : Functional log) :
    OneHead key log events params route e r := by
  intro s known r0 source
  obtain ⟨a0, out0, answer⟩ := source.row
  have kind := List.all_eq_true.mp start_of_ending route provider.listed
  simp only [ended, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at kind
  obtain ⟨sr, knownR, ⟨gateEq, slotEq⟩, keyEq⟩ := kind
  have coordinates := source.coordinates
  have mine : fixed (e.request.message.map (total params r)) = sr.key r := by
    simp only [fixed, ← List.map_take, ← List.map_drop, ← List.map_append]
    rw [keyEq]
    rfl
  rw [mine] at coordinates
  simp only [Start.key, List.cons.injEq, and_true] at coordinates
  obtain ⟨block, -, member, -⟩ := coordinates
  have nested : route.air = 242 := by
    unfold ending at ended
    split at ended <;> first | contradiction | assumption
  obtain ⟨name0, request0⟩ := named_of_row batch arrays inv known answer.member answer.airId
    answer.accepted answer.included answer.live compress
  obtain ⟨nameR, requestR⟩ := named_of_row batch arrays inv knownR airMem
    (provider.airId.trans nested) provider.accepted provider.included
    (gateEq ▸ provider.live) compress
  rw [block, member] at name0
  rw [block] at request0
  rw [RecName.unique batch arrays gets functional name0 nameR] at request0
  rw [Names.unique batch names request0 requestR, slotEq]

end Heads
end VLean.K.GroupedExport
