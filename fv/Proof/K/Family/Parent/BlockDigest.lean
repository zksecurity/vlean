import Proof.K.Family.Parent.ExprDigest
import Proof.K.Family.Parent.Interface
import Proof.K.Family.Direct.Commitment

/-! One digest for each type relative to a block.

Bus 55 gives the digest of an expression inside a block of slots. The digest
replaces a constant of the block by its index in the block, which bus 56
gives. AIR 231 provides both buses. Bus 56 walks the slot array of the block,
and bus 55 walks the expression, so the block and the expression determine
the digest. -/

set_option autoImplicit false
namespace VLean.K.Family.Parent.BlockDigest
open Swirl J0 Expressions ExportCore GroupedExport
open LevelNorm (Member on eq need)
open Judgment.Normal (Active checkBus tagTests provider_of_request)
open Nested.Publication (digest digest_total headerCall logged_header record_agree)
open Direct (setupStep Header open_setup)
open Slot.CtorPositions (absorb_functional)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-! ## The inventory -/

private def rule (selector bus mult : Nat) (message zeros : List Swirl.Expr) (reads : List Interaction) : Member :=
  ⟨selector, bus, message, zeros, reads, [], 231, mult, true⟩

/-- The array of the block, with its identifier in column 14. -/
private def array (sel : Nat) : Interaction := need sel 5 (c 14 :: (List.range' 39 6).map c)

/-- The empty array has no slot. -/
def indexNil : Member := rule 12 56 104 [c 14, c 15, k 0, k 0] [on 12 (c 39)] [array 12]

/-- An array with one more entry. The first constant equal to the slot in
column 15 gives the hit. -/
def indexSnoc : Member :=
  rule 13 56 105 [c 14, c 15, c 45 +ₑ c 60, c 46 +ₑ c 61]
    ([eq 13 39 (k 1)] ++ tagTests 13 (k (-3) +ₑ c 47) 55 56 ++ tagTests 13 (c 15 *ₑ k (-1) +ₑ c 48) 57 58 ++
      [on 13 (c 55 *ₑ c 57 -ₑ c 59), on 13 ((k 1 +ₑ c 45 *ₑ k (-1)) *ₑ c 59 -ₑ c 60),
        on 13 (c 60 *ₑ (k (-1) +ₑ c 42) -ₑ c 61)])
    [array 13, need 13 56 [c 40, c 15, c 45, c 46], need 13 3 (c 41 :: (List.range' 47 8).map c)]

private def expr (sel : Nat) : Interaction := need sel 3 (c 14 :: (List.range' 16 8).map c)

/-- The provider of a row on bus 55 whose digest is at `out`. -/
private def hash (sel mult out : Nat) (tag : F) (reads : List Interaction) : Member :=
  rule sel 55 mult ([c 15, c 14] ++ digest out) [if tag = 0 then on sel (c 16) else eq sel 16 (k tag)]
    (expr sel :: reads)

private def child (sel id at_ : Nat) : Interaction := need sel 55 ([c 15, c id] ++ digest at_)

/-- A leaf has its closed digest. -/
def leaf (sel mult : Nat) (tag : F) : Member := hash sel mult 24 tag [need sel 29 (c 14 :: digest 24)]

/-- A constant outside the block. -/
def outside : Member :=
  hash 3 87 24 3 [need 3 56 [c 15, c 17, k 0, k 0], need 3 29 (c 14 :: digest 24)]

/-- A constant of the block, by its index in the block. -/
def inside : Member :=
  hash 11 103 41 3 [need 11 56 [c 15, c 17, k 1, c 24], need 11 31 (c 18 :: digest 25),
    headerCall 11 [k 26, c 24, k 0, k 0, k 0, k 0, k 0, k 0] 33, compressStep 11 33 25 41]

/-- An application, a lambda or a pi, with the header in setup slot `slot`. -/
def binary (sel mult slot : Nat) (tag : F) : Member :=
  hash sel mult 51 tag [child sel 17 24, child sel 18 33, setupStep (c sel) slot (digest 24) 43,
    compressStep sel 43 33 51]

def letE : Member :=
  hash 7 95 68 7 [child 7 17 24, child 7 18 33, child 7 19 42, setupStep (c 7) 9 (digest 24) 52,
    compressStep 7 52 33 60, compressStep 7 60 42 68]

def proj : Member :=
  hash 8 97 57 8 [need 8 28 (c 17 :: digest 24), child 8 19 32,
    headerCall 8 [k 23, c 18, k 0, k 0, k 0, k 0, k 0, k 0] 41, compressStep 8 41 24 49,
    compressStep 8 49 32 57]

def leaves : List Member := [leaf 1 83 0, leaf 2 85 2, leaf 9 99 9, leaf 10 101 10]
def binaries : List Member := [binary 4 89 6 4, binary 5 91 7 5, binary 6 93 8 6]

def hashes : List Member := leaves ++ binaries ++ [outside, inside, letE, proj]

def checkInventory (key : OracleCircuit) : Bool :=
  checkBus key 56 [indexNil, indexSnoc] && checkBus key 55 hashes

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {arena : Nat → Vector F 8} {r r' : Frame}

/-! ## The index of a slot in a block -/

/-- A slot has one hit flag and one index in a block. -/
theorem index_unique (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (arrays : Arrays.checkInventory key = true)
    {b s hit index hit' index' : F} (left : ((56, [b, s, hit, index]), (1 : F)) ∈ events)
    (right : ((56, [b, s, hit', index']), (1 : F)) ∈ events) : hit = hit' ∧ index = index' := by
  have routes := (Bool.and_eq_true_iff.mp checked).1
  induction rank : b.val using Nat.strong_induction_on generalizing b hit index hit' index' with
  | ind n ih =>
  have provided : ∀ {hit index : F}, ((56, [b, s, hit, index]), (1 : F)) ∈ events → ∃ r : Frame,
      ((5, b :: (List.range' 39 6).map (cell r.cur)), (1 : F)) ∈ events ∧
      ((cell r.cur 39 = 0 ∧ hit = 0 ∧ index = 0) ∨ (cell r.cur 39 = 1 ∧ ∃ old at_ : F, ∃ tail,
        ((56, [cell r.cur 40, s, old, at_]), (1 : F)) ∈ events ∧
        ((3, cell r.cur 41 :: cell r.cur 47 :: cell r.cur 48 :: tail), (1 : F)) ∈ events ∧
        let found : F := (1 - old) *
          ((if cell r.cur 47 = 3 then 1 else 0) * if cell r.cur 48 = s then 1 else 0)
        hit = old + found ∧ index = at_ + found * (cell r.cur 42 - 1))) := by
    intro hit index sent
    obtain ⟨m, among, r, live, msg⟩ := provider_of_request batch routes (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · simp only [indexNil, rule, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl⟩ := msg
      have own := live.request (bus := 5) (message := c 14 :: (List.range' 39 6).map c)
        (by simp [indexNil, rule, array])
      have nil := live.poly (e := c 39) (by simp [indexNil, rule])
      refine ⟨r, ?_, .inl ⟨nil, rfl, rfl⟩⟩
      simpa only [List.map_cons, List.map_map, Function.comp_def, total] using own
    · simp only [indexSnoc, rule, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl⟩ := msg
      have own := live.request (bus := 5) (message := c 14 :: (List.range' 39 6).map c)
        (by simp [indexSnoc, rule, array])
      have snoc := live.column (col := 39) (rhs := k 1) (by simp [indexSnoc, rule])
      have prior := live.request (bus := 56) (message := [c 40, c 15, c 45, c 46]) (by simp [indexSnoc, rule])
      have entry := live.request (bus := 3) (message := c 41 :: (List.range' 47 8).map c)
        (by simp [indexSnoc, rule])
      have const := live.test (value := k (-3) +ₑ c 47) (bit := 55) (inverse := 56) (by
        intro e he
        simp only [indexSnoc, rule, List.mem_append]
        exact .inl (.inl (.inr he)))
      have own_ := live.test (value := c 15 *ₑ k (-1) +ₑ c 48) (bit := 57) (inverse := 58) (by
        intro e he
        simp only [indexSnoc, rule, List.mem_append]
        exact .inl (.inr he))
      have both := live.poly (e := c 55 *ₑ c 57 -ₑ c 59) (by simp [indexSnoc, rule])
      have first := live.poly (e := (k 1 +ₑ c 45 *ₑ k (-1)) *ₑ c 59 -ₑ c 60) (by simp [indexSnoc, rule])
      have moved := live.poly (e := c 60 *ₑ (k (-1) +ₑ c 42) -ₑ c 61) (by simp [indexSnoc, rule])
      simp only [total] at const own_ both first moved snoc
      have const : cell r.cur 55 = if cell r.cur 47 = 3 then 1 else 0 := by
        rw [const]
        exact if_congr ⟨fun h => by grind, fun h => by grind⟩ rfl rfl
      have own_ : cell r.cur 57 = if cell r.cur 48 = cell r.cur 15 then 1 else 0 := by
        rw [own_]
        exact if_congr ⟨fun h => by grind, fun h => by grind⟩ rfl rfl
      refine ⟨r, by simpa only [List.map_cons, List.map_map, Function.comp_def, total] using own,
        .inr ⟨snoc, cell r.cur 45, cell r.cur 46, _, prior, entry, ?_⟩⟩
      simp only [← const, ← own_]
      constructor <;> grind
  obtain ⟨r, own, cases⟩ := provided left
  obtain ⟨r', own', cases'⟩ := provided right
  have same := record_agree batch (by decide) own own'
  simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.cons.injEq, and_true,
    Nat.reduceAdd] at same
  obtain ⟨tag, prior, entry, len, _⟩ := same
  have view := Arrays.view (b := .expr) batch arrays own
  rcases cases with ⟨nil, rfl, rfl⟩ | ⟨snoc, old, at_, _, before, read, rfl, rfl⟩
  · rcases cases' with ⟨_, rfl, rfl⟩ | ⟨snoc, _⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd (nil.symm.trans (tag.trans snoc)) (by decide)
  · rcases cases' with ⟨nil, _⟩ | ⟨_, old', at', _, before', read', rfl, rfl⟩
    · exact absurd (nil.symm.trans (tag.symm.trans snoc)) (by decide)
    · have less : (cell r.cur 40).val < b.val := by
        rcases view.cases with ⟨nil, _⟩ | ⟨_, less, _⟩
        · exact absurd (snoc.symm.trans nil) (by decide)
        · exact less
      rw [← prior] at before'
      rw [← entry] at read'
      obtain ⟨rfl, rfl⟩ := ih _ (rank ▸ less) before before' rfl
      have fields := record_agree batch (by decide) read read'
      simp only [List.cons.injEq] at fields
      rw [fields.1, fields.2.1, len]
      exact ⟨rfl, rfl⟩

/-! ## The digest of an expression in a block -/

/-- What a row of bus 55 has requested and compressed for the digest `d` of the
expression `id` with this record, in the block `b`. -/
inductive Form (log : Log) (events : List Event) (b id : F) (d : Digest) : (tag x y z : F) → Prop
  | leaf {tag x y z : F} : tag ∈ ([0, 2, 9, 10] : List F) → ((29, id :: d), (1 : F)) ∈ events →
      Form log events b id d tag x y z
  | outside {x y z : F} : ((56, [b, x, 0, 0]), (1 : F)) ∈ events → ((29, id :: d), (1 : F)) ∈ events →
      Form log events b id d 3 x y z
  | inside {x y z index : F} {levels : Digest} : ((56, [b, x, 1, index]), (1 : F)) ∈ events →
      ((31, y :: levels), (1 : F)) ∈ events →
      Absorb log zero [[26, index, 0, 0, 0, 0, 0, 0], levels] d → Form log events b id d 3 x y z
  | binary {tag x y z : F} {left right : Digest} : tag ∈ ([4, 5, 6] : List F) →
      ((55, b :: x :: left), (1 : F)) ∈ events → ((55, b :: y :: right), (1 : F)) ∈ events →
      Absorb log zero [header (15 + tag), left, right] d → Form log events b id d tag x y z
  | letE {x y z : F} {type value body : Digest} : ((55, b :: x :: type), (1 : F)) ∈ events →
      ((55, b :: y :: value), (1 : F)) ∈ events → ((55, b :: z :: body), (1 : F)) ∈ events →
      Absorb log zero [header 22, type, value, body] d → Form log events b id d 7 x y z
  | proj {x y z : F} {owner value : Digest} : ((28, x :: owner), (1 : F)) ∈ events →
      ((55, b :: z :: value), (1 : F)) ∈ events →
      Absorb log zero [[23, y, 0, 0, 0, 0, 0, 0], owner, value] d → Form log events b id d 8 x y z

private theorem seed_header (replay : SetupReplay arena params log) (i : ClosedExpr.SeedIndex) :
    Header params log (4 + i.val) (header (ClosedExpr.seedTag i)) := by
  have seed := ClosedExpr.seeds_of_replay replay i
  exact ⟨seed.start, fun n hn => by
    simpa only [ClosedExpr.seedSlot, show 16 * (4 + i.val) + (2 * n + 1) = 16 * (4 + i.val) + 1 + 2 * n by omega]
      using seed.negative n hn⟩

/-- The two parts that every row of bus 55 has. -/
private theorem hash_row {sel mult out : Nat} {tag b id : F} {d : Digest} {reads : List Interaction}
    (live : Active params events (hash sel mult out tag reads) r)
    (msg : (hash sel mult out tag reads).message.map (total params r) = b :: id :: d) :
    cell r.cur 15 = b ∧ cell r.cur 14 = id ∧ rowDigest r out = d ∧
      ((3, id :: tag :: cell r.cur 17 :: cell r.cur 18 :: cell r.cur 19 :: (List.range' 20 4).map (cell r.cur)),
        (1 : F)) ∈ events := by
  simp only [hash, rule, List.map_cons, digest_total, total, List.cons_append, List.nil_append,
    List.cons.injEq] at msg
  obtain ⟨rfl, rfl, rfl⟩ := msg
  have own := live.request (bus := 3) (message := c 14 :: (List.range' 16 8).map c) List.mem_cons_self
  have kind : cell r.cur 16 = tag := by
    by_cases zero : tag = 0
    · subst zero
      exact live.poly (e := c 16) (by simp [hash, rule])
    · exact live.column (col := 16) (rhs := k tag) (by simp [hash, rule, zero])
  simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, total, kind, Nat.reduceAdd] at own ⊢
  exact ⟨trivial, trivial, trivial, own⟩

private theorem child_row {m : Member} (live : Active params events m r) {id at_ : Nat} {b : F}
    (mem : child m.selector id at_ ∈ m.reads) (block : cell r.cur 15 = b) :
    ((55, b :: cell r.cur id :: rowDigest r at_), (1 : F)) ∈ events := by
  have sent := live.request (bus := 55) (message := [c 15, c id] ++ digest at_) mem
  simpa only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, List.cons_append,
    List.nil_append] using sent

private theorem step_row {m : Member} (live : Active params events m r) (compress : UnitCompressLogged log events)
    {left right out : Nat} (mem : compressStep m.selector left right out ∈ m.reads) :
    (⟨rowDigest r left, rowDigest r right, rowDigest r out⟩ : Call) ∈ log :=
  Nested.Publication.compressed live compress mem

/-- A request on bus 55 has the form of the requested expression. -/
theorem form_of_request (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) {b id : F} {d : Digest}
    (sent : ((55, b :: id :: d), (1 : F)) ∈ events) :
    ∃ tag x y z tail, ((3, id :: tag :: x :: y :: z :: tail), (1 : F)) ∈ events ∧
      Form log events b id d tag x y z := by
  obtain ⟨m, among, r, live, msg⟩ :=
    provider_of_request batch (Bool.and_eq_true_iff.mp checked).2 (by decide) sent
  have closed : ∀ {m : Member}, Active params events m r → need m.selector 29 (c 14 :: digest 24) ∈ m.reads →
      cell r.cur 14 = id → rowDigest r 24 = d → ((29, id :: d), (1 : F)) ∈ events := by
    rintro m live mem rfl rfl
    simpa only [List.map_cons, digest_total, total] using live.request mem
  simp only [hashes, leaves, binaries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl)
  iterate 4
    · obtain ⟨_, own, out, record⟩ := hash_row live msg
      exact ⟨_, _, _, _, _, record, .leaf (by decide) (closed live (by simp [leaf, hash, rule]) own out)⟩
  case inl.inr.inl | inl.inr.inr.inl | inl.inr.inr.inr =>
    obtain ⟨block, own, out, record⟩ := hash_row live msg
    have left := child_row live (id := 17) (at_ := 24) (by simp [binary, hash, rule]) block
    have right := child_row live (id := 18) (at_ := 33) (by simp [binary, hash, rule]) block
    refine ⟨_, _, _, _, _, record, .binary (by decide) left right ?_⟩
    first
    | have first := open_setup (count := c 4) (seed_header replay 2) compress (by simp [digest, Limbs.exprs]) live.live
        (live.send (it := setupStep (c 4) 6 (digest 24) 43) (by simp [binary, hash, rule]))
      have last := step_row live compress (left := 43) (right := 33) (out := 51) (by simp [binary, hash, rule])
      rw [digest_total] at first
      rw [← out]
      exact Literals.absorb_snoc first last
    | have first := open_setup (count := c 5) (seed_header replay 3) compress (by simp [digest, Limbs.exprs]) live.live
        (live.send (it := setupStep (c 5) 7 (digest 24) 43) (by simp [binary, hash, rule]))
      have last := step_row live compress (left := 43) (right := 33) (out := 51) (by simp [binary, hash, rule])
      rw [digest_total] at first
      rw [← out]
      exact Literals.absorb_snoc first last
    | have first := open_setup (count := c 6) (seed_header replay 4) compress (by simp [digest, Limbs.exprs]) live.live
        (live.send (it := setupStep (c 6) 8 (digest 24) 43) (by simp [binary, hash, rule]))
      have last := step_row live compress (left := 43) (right := 33) (out := 51) (by simp [binary, hash, rule])
      rw [digest_total] at first
      rw [← out]
      exact Literals.absorb_snoc first last
  · obtain ⟨block, own, out, record⟩ := hash_row live msg
    have index := live.request (bus := 56) (message := [c 15, c 17, k 0, k 0]) (by simp [outside, hash, rule])
    simp only [List.map_cons, List.map_nil, total, block] at index
    exact ⟨_, _, _, _, _, record, .outside index (closed live (by simp [outside, hash, rule]) own out)⟩
  · obtain ⟨block, own, out, record⟩ := hash_row live msg
    have index := live.request (bus := 56) (message := [c 15, c 17, k 1, c 24]) (by simp [inside, hash, rule])
    have levels := live.request (bus := 31) (message := c 18 :: digest 25) (by simp [inside, hash, rule])
    simp only [List.map_cons, List.map_nil, total, block, digest_total] at index levels
    have head := Nested.Publication.opened live (state := 33) compress
      (fields := [k 26, c 24, k 0, k 0, k 0, k 0, k 0, k 0]) rfl (by simp [inside, hash, rule])
    have last := step_row live compress (left := 33) (right := 25) (out := 41) (by simp [inside, hash, rule])
    rw [← out]
    exact ⟨_, _, _, _, _, record, .inside index levels (.step head (.step last .done))⟩
  · obtain ⟨block, own, out, record⟩ := hash_row live msg
    have type := child_row live (id := 17) (at_ := 24) (by simp [letE, hash, rule]) block
    have value := child_row live (id := 18) (at_ := 33) (by simp [letE, hash, rule]) block
    have body := child_row live (id := 19) (at_ := 42) (by simp [letE, hash, rule]) block
    have first := open_setup (count := c 7) (seed_header replay 5) compress (by simp [digest, Limbs.exprs]) live.live
      (live.send (it := setupStep (c 7) 9 (digest 24) 52) (by simp [letE, hash, rule]))
    have next := step_row live compress (left := 52) (right := 33) (out := 60) (by simp [letE, hash, rule])
    have last := step_row live compress (left := 60) (right := 42) (out := 68) (by simp [letE, hash, rule])
    rw [digest_total] at first
    rw [← out]
    exact ⟨_, _, _, _, _, record, .letE type value body
      (Literals.absorb_snoc (Literals.absorb_snoc first next) last)⟩
  · obtain ⟨block, own, out, record⟩ := hash_row live msg
    have owner := live.request (bus := 28) (message := c 17 :: digest 24) (by simp [proj, hash, rule])
    simp only [List.map_cons, total, digest_total] at owner
    have value := child_row live (id := 19) (at_ := 32) (by simp [proj, hash, rule]) block
    have head := Nested.Publication.opened live (state := 41) compress
      (fields := [k 23, c 18, k 0, k 0, k 0, k 0, k 0, k 0]) rfl (by simp [proj, hash, rule])
    have next := step_row live compress (left := 41) (right := 24) (out := 49) (by simp [proj, hash, rule])
    have last := step_row live compress (left := 49) (right := 32) (out := 57) (by simp [proj, hash, rule])
    rw [← out]
    exact ⟨_, _, _, _, _, record, .proj owner value (.step head (.step next (.step last .done)))⟩

/-- An expression has one digest in a block. -/
theorem block_unique (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (inv : Judgment.Inventory key)
    (replay : SetupReplay arena params log) (functional : Functional log)
    (compress : UnitCompressLogged log events) {b id : F} {d d' : Digest}
    (left : ((55, b :: id :: d), (1 : F)) ∈ events) (right : ((55, b :: id :: d'), (1 : F)) ∈ events) : d = d' := by
  obtain ⟨_, balance, onlyBus⟩ := batch.balance
  have interprets := Levels.read_interprets batch.decoded batch.stores inv.levels batch.evaluation balance onlyBus
  have arrays := LevelHash.arrayStore_of_batch batch inv.levels inv.arrays
  have closed : ∀ {id : F} {d d' : Digest}, ((29, id :: d), (1 : F)) ∈ events →
      ((29, id :: d'), (1 : F)) ∈ events → d = d' :=
    ClosedExpr.expr_unique batch inv replay functional compress
  induction rank : id.val using Nat.strong_induction_on generalizing id d d' with
  | ind n ih =>
  obtain ⟨tag, x, y, z, tail, record, form⟩ := form_of_request batch checked replay compress left
  obtain ⟨tag', x', y', z', tail', record', form'⟩ := form_of_request batch checked replay compress right
  have same := record_agree batch (by decide) record record'
  simp only [List.cons.injEq] at same
  obtain ⟨rfl, rfl, rfl, rfl, _⟩ := same
  have descent {kind : OpenExpr.Kind} {col : Nat} := ClosedExpr.record_descent batch inv.expressions record
    (shape := kind) (col := col)
  cases form with
  | leaf low sent =>
    cases form' with
    | leaf _ sent' => exact closed sent sent'
    | binary high => simp only [List.mem_cons, List.not_mem_nil, or_false] at low high; grind
    | outside | inside | letE | proj => exact absurd low (by decide)
  | outside index sent =>
    cases form' with
    | outside _ sent' => exact closed sent sent'
    | inside index' => exact absurd (index_unique batch checked inv.arrays index index').1 (by decide)
    | leaf low | binary low => exact absurd low (by decide)
  | inside index levels opened =>
    cases form' with
    | outside index' => exact absurd (index_unique batch checked inv.arrays index index').1 (by decide)
    | inside index' levels' opened' =>
      obtain ⟨_, rfl⟩ := index_unique batch checked inv.arrays index index'
      obtain rfl := LevelHash.levels_unique batch inv.levelHashes interprets arrays
        (LevelHash.seeds_of_replay replay) functional compress levels levels'
      exact absorb_functional functional opened opened'
    | leaf low | binary low => exact absurd low (by decide)
  | binary high one two opened =>
    cases form' with
    | leaf low => simp only [List.mem_cons, List.not_mem_nil, or_false] at low high; grind
    | binary _ one' two' opened' =>
      have less : x.val < id.val ∧ y.val < id.val := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at high
        rcases high with rfl | rfl | rfl
        · exact ⟨(descent (kind := 4) (col := 3) (by decide) (by decide)).1 rfl,
            (descent (kind := 4) (col := 4) (by decide) (by decide)).2.1 rfl⟩
        · exact ⟨(descent (kind := 5) (col := 3) (by decide) (by decide)).1 rfl,
            (descent (kind := 5) (col := 4) (by decide) (by decide)).2.1 rfl⟩
        · exact ⟨(descent (kind := 6) (col := 3) (by decide) (by decide)).1 rfl,
            (descent (kind := 6) (col := 4) (by decide) (by decide)).2.1 rfl⟩
      obtain rfl := ih _ (rank ▸ less.1) one one' rfl
      obtain rfl := ih _ (rank ▸ less.2) two two' rfl
      exact absorb_functional functional opened opened'
    | outside | inside | letE | proj => exact absurd high (by decide)
  | letE one two three opened =>
    cases form' with
    | leaf low | binary low => exact absurd low (by decide)
    | letE one' two' three' opened' =>
      obtain rfl := ih _ (rank ▸ (descent (kind := 7) (col := 3) (by decide) (by decide)).1 rfl) one one' rfl
      obtain rfl := ih _ (rank ▸ (descent (kind := 7) (col := 4) (by decide) (by decide)).2.1 rfl) two two' rfl
      obtain rfl := ih _ (rank ▸ (descent (kind := 7) (col := 5) (by decide) (by decide)).2.2 rfl) three three' rfl
      exact absorb_functional functional opened opened'
  | proj owner value opened =>
    cases form' with
    | leaf low | binary low => exact absurd low (by decide)
    | proj owner' value' opened' =>
      obtain rfl := (Address.read_address batch inv.addresses owner).symm.trans
        (Address.read_address batch inv.addresses owner')
      obtain rfl := ih _ (rank ▸ (descent (kind := 8) (col := 5) (by decide) (by decide)).2.2 rfl) value value' rfl
      exact absorb_functional functional opened opened'

end VLean.K.Family.Parent.BlockDigest
