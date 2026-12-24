import Proof.K.Judgment.StringRules.Iota
import Proof.K.Judgment.StringRules.Pairs
import Proof.K.Judgment.StringRules.Peel
import Proof.K.Judgment.Equality.Premises
import Proof.K.Arrays.Equality

/-! The IotaCertificate providers, AIRs 190 and 191,
`Rule::iota_certificate` of `crates/vlean-circuit/src/rule/constructor.rs`.
A request on bus 160 carries the recursor slot, its universe arguments, the
arguments before the major, the constructor slot, the family slot, the
constructor's universe arguments, its parameters, all its arguments, the
indices, the rank of the constructor's ConstType premise and the rank of
the certificate. AIR 190 provides it when there are no indices and AIR 191
when there are some.

Every premise of a row is a request that this directory or `Proof/K`
interprets, at a rank below the rank of the row where it carries one. So
`readsCertificate` proves the premise `ReadsCertificate` of
`red_iota_string_row` from the rows of the batch. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StringRules
open Swirl Core Expressions JudgmentRouting
open Core.Families (Context)
open Application (Store)
open LevelNorm (Member Split on eq need natural)
open Normal (Active record tagTests)
open Stuck (child complement)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- A certificate row. Both rows have the same columns up to 181: the
arguments before the major 1, all the constructor's arguments 8, the
instance 15 of the constructor's type, the constructor's universe arguments
24, its parameters 30, the domain 37 of the major, the arguments 46 of the
domain, their head 53, the indices 62 of the domain, the family slot 69,
the indices 93, the constructor slot 100 with its type 103, the peeled
instance 124 of the recursor's type, the parameters 133 of the domain, the
recursor slot 140 with its type 143, the instance 164 of that type and the
residual 173 of the constructor's type.

The remaining columns start at `us`, the record of the recursor's universe
arguments: the universe arguments `us + 6` of the family in the domain with
their count `us + 10`, the rank `us + 12`, the rank `us + 17` of the walk
over the recursor's type, the indicator `us + 20` that the two universe
arrays are the same stored array, the gate `us + 22` of their comparison
and its rank `us + 23`, the rank `us + 26` of the parameter pairs, the rank
`us + 29` of the ConstType premise and the rank `us + 32` of the checked
walk over the constructor's type. The indexed row stores the arguments 182
of the residual, their head 189, the residual indices 198 and the residual
parameters 205 before `us`, and the rank `us + 35` of the index pairs. -/
structure Certificate where
  air : Nat
  us : Nat
  indexed : Bool
  deriving DecidableEq

namespace Certificate

def vs (q : Certificate) : Nat := q.us + 6

def rank (q : Certificate) : Nat := q.us + 12

def gate (q : Certificate) : Nat := q.us + 22

/-- The difference of the two universe arrays. -/
def difference (q : Certificate) : Swirl.Expr := c 24 +ₑ c q.vs *ₑ k (-1)

def shape (q : Certificate) : List Swirl.Expr :=
  [eq 0 125 (k 6), eq 0 126 (c 37), eq 0 54 (k 3), eq 0 55 (c 69), eq 0 56 (c q.vs),
    c 0 *ₑ complement (q.us + 20) -ₑ c q.gate]

def zeros (q : Certificate) : List Swirl.Expr :=
  q.shape ++ tagTests 0 q.difference (q.us + 20) (q.us + 21) ++
    if q.indexed then [eq 0 94 (k 1), eq 0 34 (c 209)] else [on 0 (c 94)]

def requests (q : Certificate) : List Interaction :=
  [record 0 5 30 7, record 0 3 53 9, record 0 5 93 7, record 0 7 100 24, record 0 3 124 9,
    record 0 7 140 24, record 0 6 q.vs 6, need 0 12 [c 143, c q.us, c 164],
    need 0 161 [k 0, c 164, c 1, c 124, c (q.us + 17)], need 0 15 [c 37, c 53, c 46],
    need 0 60 [c 133, c 62, c 46], need q.gate 23 [c 24, c q.vs, c (q.us + 23)],
    need 0 156 [c 30, c 133, c (q.us + 26)],
    need 0 24 [c 100, c (q.vs + 4), c 103, c (q.us + 29)], need 0 12 [c 103, c q.vs, c 15],
    need 0 161 [k 1, c 15, c 8, c 173, c (q.us + 32)]]

def reads (q : Certificate) : List Interaction :=
  q.requests ++ if q.indexed then [record 0 5 205 7, need 0 15 [c 173, c 189, c 182],
    need 0 60 [c 205, c 198, c 182], need 0 156 [c 198, c 93, c (q.us + 35)]] else []

def ranks (q : Certificate) : List Split :=
  [child (c 0) q.rank (q.us + 17), child (c q.gate) q.rank (q.us + 23),
    child (c 0) q.rank (q.us + 26), child (c 0) q.rank (q.us + 29),
    child (c 0) q.rank (q.us + 32)]

def splits (q : Certificate) : List Split :=
  (natural 0 q.rank :: q.ranks) ++ if q.indexed then [child (c 0) q.rank (q.us + 35)] else []

def member (q : Certificate) : Member where
  air := q.air
  selector := 0
  mult := q.us + if q.indexed then 38 else 35
  grouped := false
  bus := 160
  message := [c 140, c q.us, c 1, c 100, c 69, c 24, c 30, c 8, c 93, c (q.us + 29), c q.rank]
  zeros := q.zeros
  reads := q.reads
  splits := q.splits

end Certificate

/-- `iota-certificate`, AIR 190: there are no indices. -/
def certificate : Certificate := ⟨190, 182, false⟩

/-- `iota-certificate-indexed`, AIR 191. -/
def certificateIndexed : Certificate := ⟨191, 212, true⟩

/-- Every interaction on bus 160 is a request with a bit count or the
provider of one of the two rows, and both rows have the listed layout. -/
def checkCertificate (key : OracleCircuit) : Bool :=
  Normal.checkBus key 160 [certificate.member, certificateIndexed.member]

#guard Generated.candidateCircuit.any checkCertificate

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {q : Certificate}

local notation "v" => cell r.cur
local notation "term" => readExpr d traces
local notation "list" => Arrays.readArray d traces

namespace Certificate

theorem shape_mem {e : Swirl.Expr} (mem : e ∈ q.shape) : e ∈ q.member.zeros :=
  List.mem_append_left _ (List.mem_append_left _ mem)

theorem read_mem {it : Interaction} (mem : it ∈ q.requests) : it ∈ q.member.reads :=
  List.mem_append_left _ mem

theorem record_mem {bus start width : Nat} (mem : record 0 bus start width ∈ q.requests) :
    record q.member.selector bus start width ∈ q.member.reads :=
  read_mem mem

theorem column (h : Active params events q.member r) {col : Nat} {rhs : Swirl.Expr}
    (mem : eq 0 col rhs ∈ q.shape) : v col = total params r rhs :=
  h.column (shape_mem mem)

theorem request (h : Active params events q.member r) {bus : Nat} {message : List Swirl.Expr}
    (mem : need 0 bus message ∈ q.requests) :
    ((bus, message.map (total params r)), (1 : F)) ∈ events :=
  h.request (read_mem mem)

/-- A premise whose rank the row bounds lies below the rank of the row. -/
theorem smaller (h : Active params events q.member r) {gate : Swirl.Expr} {rank : Nat}
    (mem : child gate q.rank rank ∈ q.ranks) (enabled : total params r gate = 1)
    (bound : (v rank).val < 2 ^ 28) : (v rank).val < (v q.rank).val :=
  Stuck.smaller h (gate := gate) (parent := q.rank) (rank := rank)
    (List.mem_append_left _ (.head _)) (List.mem_append_left _ (.tail _ mem)) enabled bound

/-- The universe arguments of the family in the domain are as many as the
row sends to the ConstType premise. -/
theorem levels_length (h : Active params events q.member r)
    (store : Store key params pvs heights traces events d)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel) :
    (d.readLevels (v q.vs)).length = (v (q.vs + 4)).val := by
  have sent : ((6, [v q.vs, v (q.vs + 1), v (q.vs + 2), v (q.vs + 3), v (q.vs + 4),
      v (q.vs + 5)]), (1 : F)) ∈ events :=
    h.record (bus := 6) (start := q.vs) (width := 6) (record_mem (by simp [requests]))
  have view := Arrays.view (b := .level) store.batch store.arrays sent
  have length : (Arrays.Kind.level.read traces (v q.vs)).length = (v (q.vs + 4)).val :=
    view.length
  rw [arrays, List.length_map, length]

/-- The two universe arrays are the same stored array, or the row requests
their comparison. -/
theorem levels_eq (h : Active params events q.member r)
    (store : Store key params pvs heights traces events d)
    (levelEq : Arrays.Equality.checkInventory key = true)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (norms : Equality.LevelNorms (d.reading traces) events) :
    d.readLevels (v 24) = d.readLevels (v q.vs) ∨
      LevelEqArray (d.readLevels (v 24)) (d.readLevels (v q.vs)) := by
  by_cases same : v 24 = v q.vs
  · exact .inl (congrArg d.readLevels same)
  have live : v 0 = 1 := h.live
  have nz : total params r q.difference ≠ 0 := by
    simp only [difference, total]
    grind
  have indicator := h.test (value := q.difference) (bit := q.us + 20) (inverse := q.us + 21)
    (fun _ mem => List.mem_append_left _ (List.mem_append_right _ mem))
  rw [ite_eq_right nz] at indicator
  have gate : v q.gate = 1 := by
    have z := h.zero (e := c 0 *ₑ complement (q.us + 20) -ₑ c q.gate)
      (shape_mem (by simp [shape]))
    simp only [complement, total, live, indicator] at z
    grind
  have sent : ((23, [v 24, v q.vs, v (q.us + 23)]), (1 : F)) ∈ events := by
    simpa only [need, emit, List.map_cons, List.map_nil, total, gate] using
      h.send (it := need q.gate 23 [c 24, c q.vs, c (q.us + 23)])
        (read_mem (by simp [requests]))
  refine .inr ?_
  rw [arrays, arrays]
  exact Arrays.Equality.eq_of_request store.batch store.arrays levelEq d.readLevel norms sent

/-- The clauses that both rows check, for the terms and arrays they store. -/
theorem clauses {limit : Nat} (h : Active params events q.member r)
    (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (inst : Application.ReadsInst d traces events)
    (linst : Projection.ReadsLInst d traces events)
    (spines : Spine.ReadsSpine d traces events) (concat : Stuck.ReadsConcat d traces events)
    (pairs : checkPairs key = true) (peel : checkPeel key = true)
    (levelEq : Arrays.Equality.checkInventory key = true)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (norms : Equality.LevelNorms (d.reading traces) events)
    (ranks : Constants.checkDeclarationRanks key = true)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ limit)
    (lt : (v q.rank).val < limit)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (v q.rank).val) :
    LInst (term (v 143)) (d.readLevels (v q.us)) (term (v 164)) ∧
    Recursive.PeelArgs (fun _ _ => True) (term (v 164)) (list (v 1))
      (.pi (term (v 37)) (term (v 127))) ∧
    Spine (term (v 37)) (.const (d.slot (v 69)) (d.readLevels (v q.vs)))
      (list (v 133) ++ list (v 62)) ∧
    (list (v 133)).length = (list (v 30)).length ∧
    (d.readLevels (v 24) = d.readLevels (v q.vs) ∨
      LevelEqArray (d.readLevels (v 24)) (d.readLevels (v q.vs))) ∧
    Recursive.ParameterPairs (fun x y => ∃ mode, DefEq Γ.1 Γ.2 x y mode) (list (v 30))
      (list (v 133)) ∧
    Γ.1.constType (d.slot (v 100)) (d.readLevels (v q.vs)).length (term (v 103))
      (v (q.us + 29)).val ∧
    LInst (term (v 103)) (d.readLevels (v q.vs)) (term (v 15)) ∧
    Recursive.PeelArgs (fun x a => ∃ ty, Check Γ.1 Γ.2 x ty ∧
      (ty ≠ a → ∃ mode, DefEq Γ.1 Γ.2 ty a mode)) (term (v 15)) (list (v 8))
      (term (v 173)) := by
  have live : total params r (c 0) = 1 := h.live
  have recInstance : ((12, [v 143, v q.us, v 164]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      request h (bus := 12) (message := [c 143, c q.us, c 164]) (by simp [requests])
  have walkSent : ((161, [0, v 164, v 1, v 124, v (q.us + 17)]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      request h (bus := 161) (message := [k 0, c 164, c 1, c 124, c (q.us + 17)])
        (by simp [requests])
  have walkLt := smaller h (gate := c 0) (rank := q.us + 17) (by simp [Certificate.ranks]) live
    (peelRank store.batch peel walkSent)
  have walk := (peel_of_request peel store routing inst ih walkSent walkLt.le).1 rfl
  have pi : term (v 124) = .pi (term (v 126)) (term (v 127)) :=
    store.pi (h.expr (start := 124) (record_mem (by simp [requests]))).fields
      (column h (col := 125) (rhs := k 6) (by simp [shape]))
  rw [show v 126 = v 37 from column h (rhs := c 37) (by simp [shape])] at pi
  rw [pi] at walk
  have spineSent : ((15, [v 37, v 53, v 46]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      request h (bus := 15) (message := [c 37, c 53, c 46]) (by simp [requests])
  have spine := spines spineSent
  have head : term (v 53) = .const (d.slot (v 55)) (d.readLevels (v 56)) :=
    Normal.const_read store (h.expr (start := 53) (record_mem (by simp [requests])))
      (column h (col := 54) (rhs := k 3) (by simp [shape]))
  rw [show v 55 = v 69 from column h (rhs := c 69) (by simp [shape]),
    show v 56 = v q.vs from column h (rhs := c q.vs) (by simp [shape])] at head
  have concatSent : ((60, [v 133, v 62, v 46]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      request h (bus := 60) (message := [c 133, c 62, c 46]) (by simp [requests])
  rw [head, concat concatSent] at spine
  have pairsSent : ((156, [v 30, v 133, v (q.us + 26)]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      request h (bus := 156) (message := [c 30, c 133, c (q.us + 26)]) (by simp [requests])
  have pairsLt := smaller h (gate := c 0) (rank := q.us + 26) (by simp [Certificate.ranks]) live
    (pairsRank store.batch pairs pairsSent)
  have parameters := pairs_of_request pairs store routing ih pairsSent pairsLt.le
  have typeSent : ((24, [v 100, v (q.vs + 4), v 103, v (q.us + 29)]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      request h (bus := 24) (message := [c 100, c (q.vs + 4), c 103, c (q.us + 29)])
        (by simp [requests])
  have slot : ((7, v 100 :: L.cols r.cur 101 23), (1 : F)) ∈ events :=
    h.record (bus := 7) (start := 100) (width := 24) (record_mem (by simp [requests]))
  obtain ⟨_, _, found⟩ := LiteralTyping.slotRow store.batch slot
  obtain ⟨bound, provider⟩ := Constants.declaration_rank store.batch ranks typeSent
  have typeLt := smaller h (gate := c 0) (rank := q.us + 29) (by simp [Certificate.ranks]) live
    bound
  have available := decl typeSent found provider (typeLt.trans lt) (below_mono ih typeLt.le)
  rw [← levels_length h store arrays] at available
  have ctorInstance : ((12, [v 103, v q.vs, v 15]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      request h (bus := 12) (message := [c 103, c q.vs, c 15]) (by simp [requests])
  have checkedSent : ((161, [1, v 15, v 8, v 173, v (q.us + 32)]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      request h (bus := 161) (message := [k 1, c 15, c 8, c 173, c (q.us + 32)])
        (by simp [requests])
  have checkedLt := smaller h (gate := c 0) (rank := q.us + 32) (by simp [Certificate.ranks])
    live (peelRank store.batch peel checkedSent)
  have checked := (peel_of_request peel store routing inst ih checkedSent checkedLt.le).2 rfl
  exact ⟨linst recInstance, walk, spine, (pairs_length parameters).symm,
    levels_eq h store levelEq arrays norms, parameters, available, linst ctorInstance, checked⟩

/-- The slot record of the recursor, whose fourth field is its type. -/
theorem recursor_slot (h : Active params events q.member r) :
    ∃ (kind u : F) (tail : List F),
      ((7, v 140 :: kind :: u :: v 143 :: tail), (1 : F)) ∈ events :=
  ⟨v 141, v 142, L.cols r.cur 144 20,
    h.record (bus := 7) (start := 140) (width := 24) (record_mem (by simp [requests]))⟩

end Certificate

/-- A certificate row below the limit means `Certified` for its request,
given the judgments below its rank. -/
theorem certified_row {limit : Nat}
    (listed : q = certificate ∨ q = certificateIndexed)
    (h : Active params events q.member r)
    (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (inst : Application.ReadsInst d traces events)
    (linst : Projection.ReadsLInst d traces events)
    (spines : Spine.ReadsSpine d traces events) (concat : Stuck.ReadsConcat d traces events)
    (pairs : checkPairs key = true) (peel : checkPeel key = true)
    (levelEq : Arrays.Equality.checkInventory key = true)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (norms : Equality.LevelNorms (d.reading traces) events)
    (ranks : Constants.checkDeclarationRanks key = true)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ limit)
    (lt : (v q.rank).val < limit)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (v q.rank).val) :
    Certified Γ d traces events (v 140) (v q.us) (v 1) (v 100) (v 69) (v 24) (v 30) (v 8)
      (v 93) (v (q.us + 29)) := by
  obtain ⟨recInstance, walk, spine, length, levels, parameters, available, ctorInstance,
    checked⟩ := Certificate.clauses h store routing inst linst spines concat pairs peel levelEq
      arrays norms ranks decl lt ih
  refine ⟨v 143, term (v 164), term (v 37), term (v 127), term (v 103), term (v 15),
    term (v 173), term (v 189), d.readLevels (v q.vs), list (v 133), list (v 62),
    list (v 205), list (v 198), Certificate.recursor_slot h, recInstance, walk, spine, length,
    levels, parameters, available, ctorInstance, checked, ?_⟩
  rcases listed with rfl | rfl
  · intro nonempty
    exact absurd (Stuck.array_nil h store (start := 93) (by decide)
      (h.poly (e := c 94) (by decide))) nonempty
  · intro _
    have live : total params r (c 0) = 1 := h.live
    have spineSent : ((15, [v 173, v 189, v 182]), (1 : F)) ∈ events := by
      simpa only [List.map_cons, List.map_nil, total] using
        h.request (bus := 15) (message := [c 173, c 189, c 182]) (by decide)
    have residual := spines spineSent
    have concatSent : ((60, [v 205, v 198, v 182]), (1 : F)) ∈ events := by
      simpa only [List.map_cons, List.map_nil, total] using
        h.request (bus := 60) (message := [c 205, c 198, c 182]) (by decide)
    rw [concat concatSent] at residual
    obtain ⟨residualLength, _⟩ := h.arrayLength store (start := 205) (by decide)
    obtain ⟨prefixLength, _⟩ := h.arrayLength store (start := 30) (by decide)
    have same : v 34 = v 209 := h.column (rhs := c 209) (by decide)
    have pairsSent : ((156, [v 198, v 93, v 247]), (1 : F)) ∈ events := by
      simpa only [List.map_cons, List.map_nil, total] using
        h.request (bus := 156) (message := [c 198, c 93, c 247]) (by decide)
    have pairsLt : (v 247).val < (v 224).val :=
      Stuck.smaller h (gate := c 0) (parent := 224) (rank := 247) (by decide) (by decide) live
        (pairsRank store.batch pairs pairsSent)
    exact ⟨residual, by rw [residualLength, prefixLength, same],
      pairs_of_request pairs store routing ih pairsSent pairsLt.le⟩

/-- The IotaCertificate requests of the batch mean what `red_iota_string_row`
reads from them. -/
theorem readsCertificate {limit : Nat} (inventory : checkCertificate key = true)
    (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (inst : Application.ReadsInst d traces events)
    (linst : Projection.ReadsLInst d traces events)
    (spines : Spine.ReadsSpine d traces events) (concat : Stuck.ReadsConcat d traces events)
    (pairs : checkPairs key = true) (peel : checkPeel key = true)
    (levelEq : Arrays.Equality.checkInventory key = true)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (norms : Equality.LevelNorms (d.reading traces) events)
    (ranks : Constants.checkDeclarationRanks key = true)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ limit) :
    ReadsCertificate key params pvs traces events d Γ limit := by
  intro recursor us before ctor family ctorLevels ctorPrefix ctorArgs indices rankOfType rank sent
  obtain ⟨m, hm, r, h, payload⟩ :=
    Normal.provider_of_request store.batch inventory (by decide) sent
  obtain ⟨q, listed, rfl⟩ : ∃ q : Certificate,
      (q = certificate ∨ q = certificateIndexed) ∧ m = q.member := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨_, .inl rfl, rfl⟩
    · exact ⟨_, .inr rfl, rfl⟩
  simp only [Certificate.member, List.map_cons, List.map_nil, total, List.cons.injEq,
    and_true] at payload
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  exact ⟨h.natBound (col := q.rank) (List.mem_append_left _ (.head _)), fun lt below =>
    certified_row listed h store routing inst linst spines concat pairs peel levelEq arrays
      norms ranks decl lt below⟩

end VLean.K.Judgment.StringRules
