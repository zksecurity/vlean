import Proof.K.Judgment.Iota.Former
import Proof.K.Judgment.Iota.Peel
import Proof.K.Judgment.Equality.Premises
import Proof.K.Arrays.Equality

/-! The two iota certificates, AIRs 190 and 191, from
`Rule::iota_certificate` in `crates/vlean-circuit/src/rule/constructor.rs`.

A certificate row reads its own record of the recursor slot. The slot
store holds one record at an identifier, so the type field of that
record is the one the iota row reads. The row instantiates this type,
peels the binders in front of the major premise and takes the major's
domain apart. It then reads the constructor's type, instantiates it and
peels the checked constructor arguments. The indexed form also compares
the indices of the constructor's result with those given to the
recursor.

PeelArgs, ParameterPairs and the constructor's type are read at ranks
below the certificate's. The instantiation of a declared type, bus 12,
is the premise `ReadsLInst`. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Iota
open Swirl Core Core.Families Expressions
open Application (Store)
open LevelNorm (on eq need natural)
open Normal (Active record tagTests)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The fields shared by the two forms. `us` is the column of the
recursor's level arguments. The family's level arguments are at `us + 6`
with their count at `us + 10`. The rank is at `us + 12`, followed by the
ranks of the binder walk at `us + 17`, of the parameter pairs at
`us + 26`, of the constructor's type at `us + 29` and of the argument
walk at `us + 32`. Column `us + 20` tests that the constructor's level
arguments are the family's, and column `us + 22` gates their comparison.

The other fields: before 1, constructor args 8, constructor instance 15,
constructor levels 24, prefix 30, domain 37, domain args 46, domain head
53, domain indices 62, family 69, indices 93, constructor 100 with its
type 103, major pi 124, params 133, recursor 140 with its type 143,
recursor instance 164, residual 173. -/
private def row (air mult us : Nat) (zeros : List Swirl.Expr) (reads : List Interaction)
    (splits : List LevelNorm.Split) : LevelNorm.Member where
  air := air
  selector := 0
  mult := mult
  grouped := false
  bus := 160
  message := [c 140, c us, c 1, c 100, c 69, c 24, c 30, c 8, c 93, c (us+29), c (us+12)]
  zeros := [eq 0 125 (k 6), eq 0 126 (c 37), eq 0 54 (k 3), eq 0 55 (c 69), eq 0 56 (c (us+6))] ++
    tagTests 0 (c 24 +ₑ c (us+6) *ₑ k (-1)) (us+20) (us+20+1) ++
    [on 0 (Stuck.complement (us+20)) -ₑ c (us+22)] ++ zeros
  reads := [record 0 3 53 9, record 0 7 100 24, record 0 3 124 9, record 0 7 140 24,
    record 0 6 (us+6) 6, need 0 12 [c 143, c us, c 164],
    need 0 161 [k 0, c 164, c 1, c 124, c (us+17)], need 0 15 [c 37, c 53, c 46],
    need 0 60 [c 133, c 62, c 46], ⟨23, [c 24, c (us+6), c (us+23)], c (us+22), 1⟩,
    need 0 156 [c 30, c 133, c (us+26)], need 0 24 [c 100, c (us+10), c 103, c (us+29)],
    need 0 12 [c 103, c (us+6), c 15], need 0 161 [k 1, c 15, c 8, c 173, c (us+32)]] ++ reads
  splits := [natural 0 (us+12), Stuck.child (c 0) (us+12) (us+17),
    Stuck.child (c 0) (us+12) (us+26), Stuck.child (c 0) (us+12) (us+29),
    Stuck.child (c 0) (us+12) (us+32)] ++ splits

/-- `iota-certificate`. The recursor's level arguments are at 182 and the
array of indices is empty. -/
private def certificate : LevelNorm.Member :=
  row 190 217 182 [on 0 (c 94)] [record 0 5 93 7] []

/-- `iota-certificate-indexed`. The recursor's level arguments are at 212.
Further fields: residual args 182, residual head 189, residual indices
198, residual params 205, and the rank 247 of the index pairs. The prefix
and the residual params have the same length. -/
private def indexedCertificate : LevelNorm.Member :=
  row 191 250 212 [eq 0 34 (c 209)]
    [record 0 5 30 7, record 0 5 205 7, need 0 15 [c 173, c 189, c 182],
      need 0 60 [c 205, c 198, c 182], need 0 156 [c 198, c 93, c 247]]
    [Stuck.child (c 0) 224 247]

def checkCertificate (key : OracleCircuit) : Bool :=
  Normal.checkBus key 160 [certificate, indexedCertificate]

variable {limit : Nat} {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {m : LevelNorm.Member}

/-- The count field of a level array record. -/
private theorem levelCount (h : Active params events m r)
    (store : Store key params pvs heights traces events d)
    (levelArrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    {start : Nat} (mem : record m.selector 6 start 6 ∈ m.reads) :
    (d.readLevels (cell r.cur start)).length = (cell r.cur (start+4)).val := by
  have sent : ((6, [cell r.cur start, cell r.cur (start+1), cell r.cur (start+2),
      cell r.cur (start+3), cell r.cur (start+4), cell r.cur (start+5)]), (1 : F)) ∈ events :=
    h.record mem
  have array := Arrays.view (b := .level) store.batch store.arrays sent
  simpa [levelArrays] using array.length

/-- The rank in a certificate message is a range-checked natural. -/
theorem certificateRank (batch : Batch key params pvs heights traces events)
    (checked : checkCertificate key = true)
    {recursor us before ctor family ctorLevels ctorPrefix ctorArgs indices q rank : F}
    (sent : ((160, [recursor, us, before, ctor, family, ctorLevels, ctorPrefix, ctorArgs, indices,
      q, rank]), (1 : F)) ∈ events) : rank.val < 2 ^ 28 := by
  obtain ⟨m, hm, r, h, payload⟩ := Normal.provider_of_request batch checked (by decide) sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;>
    simp only [certificate, indexedCertificate, row, List.map_cons, List.map_nil, total,
      List.cons.injEq, and_true] at payload <;>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := payload <;>
    exact h.natBound (by decide)

/-- What a certificate row establishes. `rest` is the comparison of the
indices, which only the indexed form makes. -/
private theorem certified {air mult us : Nat} {zs : List Swirl.Expr} {rs : List Interaction}
    {ss : List LevelNorm.Split} (h : Active params events (row air mult us zs rs ss) r)
    (store : Store key params pvs heights traces events d)
    (ranks : Constants.checkDeclarationRanks key = true)
    (levelArrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (spines : Spine.ReadsSpine d traces events) (concat : Stuck.ReadsConcat d traces events)
    (linst : ReadsLInst d traces events)
    (constType : Constants.ReadsConstType key params pvs traces events d Γ limit)
    (peel : ReadsPeelArgs key params pvs traces events d Γ)
    (pairs : ReadsParameterPairs key params pvs traces events d Γ)
    (equal : Arrays.Equality.checkInventory key = true)
    (norms : Equality.LevelNorms (d.reading traces) events)
    {kind u ty : F} {tail : List F}
    (slot : ((7, cell r.cur 140 :: kind :: u :: ty :: tail), (1 : F)) ∈ events)
    (le : (cell r.cur (us+12)).val ≤ limit)
    (below : Point.Below key params pvs traces events (d.reading traces) Γ
      (cell r.cur (us+12)).val)
    (rest : ∃ (residualParams residualIndices : List VLean.Expr) (head : VLean.Expr),
      Arrays.readArray d traces (cell r.cur 93) ≠ [] →
        Spine (readExpr d traces (cell r.cur 173)) head (residualParams ++ residualIndices) ∧
        residualParams.length = (Arrays.readArray d traces (cell r.cur 30)).length ∧
        Recursive.ParameterPairs (fun x y => ∃ mode, DefEq Γ.1 Γ.2 x y mode) residualIndices
          (Arrays.readArray d traces (cell r.cur 93))) :
    Certified Γ (readExpr d traces ty) (d.readLevels (cell r.cur us))
      (Arrays.readArray d traces (cell r.cur 1)) (d.slot (cell r.cur 100)) (d.slot (cell r.cur 69))
      (d.readLevels (cell r.cur 24)) (Arrays.readArray d traces (cell r.cur 30))
      (Arrays.readArray d traces (cell r.cur 8)) (Arrays.readArray d traces (cell r.cur 93))
      (cell r.cur (us+29)).val := by
  have lower {n : Nat} (lt : n < (cell r.cur (us+12)).val) :
      Point.Below key params pvs traces events (d.reading traces) Γ n :=
    ⟨fun s => below.check (s.trans lt), fun s => below.infer (s.trans lt),
      fun s => below.red (s.trans lt), fun s => below.defeq (s.trans lt)⟩
  -- The recursor's type is the type field of the row's own slot record.
  have own : ((7, cell r.cur 140 :: cell r.cur 141 :: cell r.cur 142 :: cell r.cur 143 ::
      L.cols r.cur 144 20), (1 : F)) ∈ events :=
    h.record (bus := 7) (start := 140) (width := 24) (by simp [row])
  obtain ⟨_, _, left⟩ := LiteralTyping.slotRow store.batch slot
  obtain ⟨_, _, right⟩ := LiteralTyping.slotRow store.batch own
  have same := (left.unique store.batch.stores store.batch.evaluation store.batch.bounds rfl
    right).2.2.2
  obtain rfl : ty = cell r.cur 143 := (List.cons.inj (List.cons.inj (List.cons.inj same).2).2).1
  have recInstance : LInst (readExpr d traces (cell r.cur 143)) (d.readLevels (cell r.cur us))
      (readExpr d traces (cell r.cur 164)) :=
    linst (h.request (message := [c 143, c us, c 164]) (by simp [row]))
  -- The binders in front of the major premise, and the major's binder.
  have walkReq : ((161, [0, cell r.cur 164, cell r.cur 1, cell r.cur 124, cell r.cur (us+17)]),
      (1 : F)) ∈ events :=
    h.request (message := [k 0, c 164, c 1, c 124, c (us+17)]) (by simp [row])
  obtain ⟨walkBound, walk⟩ := peel walkReq
  have binders := (walk (lower (Stuck.smaller h (gate := c 0) (parent := us+12) (rank := us+17)
    (by simp [row]) (by simp [row]) h.live walkBound))).1 rfl
  have shape : readExpr d traces (cell r.cur 124) =
      .pi (readExpr d traces (cell r.cur 126)) (readExpr d traces (cell r.cur 127)) :=
    store.pi (h.expr (start := 124) (by simp [row])).fields (h.column (rhs := k 6) (by simp [row]))
  have domain : cell r.cur 126 = cell r.cur 37 := h.column (rhs := c 37) (by simp [row])
  rw [shape, domain] at binders
  -- The domain is the family applied to parameters and indices.
  have spine := h.spine spines (e := 37) (head := 53) (args := 46) (by simp [row])
  have headRead : readExpr d traces (cell r.cur 53) =
      .const (d.slot (cell r.cur 55)) (d.readLevels (cell r.cur 56)) :=
    Normal.const_read store (h.expr (start := 53) (by simp [row]))
      (h.column (rhs := k 3) (by simp [row]))
  have family : cell r.cur 55 = cell r.cur 69 := h.column (rhs := c 69) (by simp [row])
  have levels : cell r.cur 56 = cell r.cur (us+6) := h.column (rhs := c (us+6)) (by simp [row])
  have joined : Arrays.readArray d traces (cell r.cur 46) =
      Arrays.readArray d traces (cell r.cur 133) ++ Arrays.readArray d traces (cell r.cur 62) :=
    concat (h.request (message := [c 133, c 62, c 46]) (by simp [row]))
  rw [headRead, family, levels, joined] at spine
  -- The constructor's level arguments are the family's, or equal to them.
  have sameLevels : d.readLevels (cell r.cur 24) = d.readLevels (cell r.cur (us+6)) ∨
      LevelEqArray (d.readLevels (cell r.cur 24)) (d.readLevels (cell r.cur (us+6))) := by
    by_cases agree : cell r.cur 24 = cell r.cur (us+6)
    · exact .inl (congrArg d.readLevels agree)
    · have active : cell r.cur (us+22) = 1 :=
        enabled h (left := 24) (right := us+6) (bit := us+20) (gate := us+22)
          (fun _ mem =>
            List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem)))
          (by simp [row]) agree
      have sent : ((23, [cell r.cur 24, cell r.cur (us+6), cell r.cur (us+23)]), (1 : F)) ∈
          events := by
        have out := h.send (show (⟨23, [c 24, c (us+6), c (us+23)], c (us+22), 1⟩ : Interaction) ∈
          (row air mult us zs rs ss).reads from by simp [row])
        simpa only [emit, List.map_cons, List.map_nil, total, active] using out
      refine .inr ?_
      rw [levelArrays, levelArrays]
      exact Arrays.Equality.eq_of_request store.batch store.arrays equal d.readLevel norms sent
  -- The constructor's prefix against the parameters of the domain.
  have pairsReq : ((156, [cell r.cur 30, cell r.cur 133, cell r.cur (us+26)]), (1 : F)) ∈
      events := h.request (message := [c 30, c 133, c (us+26)]) (by simp [row])
  obtain ⟨pairsBound, paired⟩ := pairs pairsReq
  have parameters := paired (lower (Stuck.smaller h (gate := c 0) (parent := us+12)
    (rank := us+26) (by simp [row]) (by simp [row]) h.live pairsBound))
  -- The constructor's type at the family's level arguments.
  have typeReq : ((24, [cell r.cur 100, cell r.cur (us+10), cell r.cur 103, cell r.cur (us+29)]),
      (1 : F)) ∈ events :=
    h.request (message := [c 100, c (us+10), c 103, c (us+29)]) (by simp [row])
  obtain ⟨typeBound, provider⟩ := Constants.declaration_rank store.batch ranks typeReq
  have ctorSlot : ((7, cell r.cur 100 :: L.cols r.cur 101 23), (1 : F)) ∈ events :=
    h.record (bus := 7) (start := 100) (width := 24) (by simp [row])
  obtain ⟨_, _, found⟩ := LiteralTyping.slotRow store.batch ctorSlot
  have earlier := Stuck.smaller h (gate := c 0)
    (parent := us+12) (rank := us+29) (by simp [row]) (by simp [row]) h.live typeBound
  have ctorType := constType typeReq found provider (earlier.trans_le le) (lower earlier)
  have arity : (d.readLevels (cell r.cur (us+6))).length = (cell r.cur (us+10)).val :=
    levelCount h store levelArrays (start := us+6) (by simp [row])
  rw [← arity] at ctorType
  have ctorInstance : LInst (readExpr d traces (cell r.cur 103))
      (d.readLevels (cell r.cur (us+6))) (readExpr d traces (cell r.cur 15)) :=
    linst (h.request (message := [c 103, c (us+6), c 15]) (by simp [row]))
  -- The checked constructor arguments.
  have argsReq : ((161, [1, cell r.cur 15, cell r.cur 8, cell r.cur 173, cell r.cur (us+32)]),
      (1 : F)) ∈ events :=
    h.request (message := [k 1, c 15, c 8, c 173, c (us+32)]) (by simp [row])
  obtain ⟨argsBound, checkedWalk⟩ := peel argsReq
  have arguments := (checkedWalk (lower (Stuck.smaller h (gate := c 0) (parent := us+12)
    (rank := us+32) (by simp [row]) (by simp [row]) h.live argsBound))).2 rfl
  obtain ⟨residualParams, residualIndices, head, indexed⟩ := rest
  unfold Certified
  exact ⟨_, _, _, _, _, _, _, _, _, residualParams, residualIndices, head, recInstance, binders,
    spine, (pairs_length parameters).symm, sameLevels, parameters, ctorType, ctorInstance,
    arguments, indexed⟩

/-- The meaning of a certificate below its rank, from its provider row
and the slot record that the iota row reads. -/
theorem readsCertificate (store : Store key params pvs heights traces events d)
    (ranks : Constants.checkDeclarationRanks key = true)
    (levelArrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (spines : Spine.ReadsSpine d traces events) (concat : Stuck.ReadsConcat d traces events)
    (linst : ReadsLInst d traces events)
    (constType : Constants.ReadsConstType key params pvs traces events d Γ limit)
    (peel : ReadsPeelArgs key params pvs traces events d Γ)
    (pairs : ReadsParameterPairs key params pvs traces events d Γ)
    (equal : Arrays.Equality.checkInventory key = true)
    (norms : Equality.LevelNorms (d.reading traces) events)
    (checked : checkCertificate key = true) :
    ReadsCertificate key params pvs traces events d Γ limit := by
  intro recursor us before ctor family ctorLevels ctorPrefix ctorArgs indices q rank kind u ty tail
    sent slot le below
  obtain ⟨m, hm, r, h, payload⟩ := Normal.provider_of_request store.batch checked (by decide) sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;>
    simp only [certificate, indexedCertificate, row, List.map_cons, List.map_nil, total,
      List.cons.injEq, and_true] at payload <;>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  · exact certified h store ranks levelArrays spines concat linst constType peel pairs equal norms
      slot le below ⟨[], [], readExpr d traces 0, fun nonempty =>
        absurd (Stuck.array_nil h store (start := 93) (by decide)
          (h.poly (e := c 94) (by decide))) nonempty⟩
  · have spine := h.spine spines (e := 173) (head := 189) (args := 182) (by decide)
    have joined : Arrays.readArray d traces (cell r.cur 182) =
        Arrays.readArray d traces (cell r.cur 205) ++ Arrays.readArray d traces (cell r.cur 198) :=
      concat (h.request (message := [c 205, c 198, c 182]) (by decide))
    have lengths : (Arrays.readArray d traces (cell r.cur 205)).length =
        (Arrays.readArray d traces (cell r.cur 30)).length := by
      rw [(h.arrayLength store (start := 205) (by decide)).1,
        (h.arrayLength store (start := 30) (by decide)).1]
      exact congrArg Fin.val (h.column (col := 34) (rhs := c 209) (by decide)).symm
    have pairsReq : ((156, [cell r.cur 198, cell r.cur 93, cell r.cur 247]), (1 : F)) ∈ events :=
      h.request (message := [c 198, c 93, c 247]) (by decide)
    obtain ⟨bound, paired⟩ := pairs pairsReq
    have lt := Stuck.smaller h (gate := c 0) (parent := 224) (rank := 247) (by decide) (by decide)
      h.live bound
    rw [joined] at spine
    exact certified h store ranks levelArrays spines concat linst constType peel pairs equal norms
      slot le below ⟨_, _, _, fun _ => ⟨spine, lengths, paired
        ⟨fun s => below.check (s.trans lt), fun s => below.infer (s.trans lt),
          fun s => below.red (s.trans lt), fun s => below.defeq (s.trans lt)⟩⟩⟩

/-- The ranked premises of the firing case, from their provider rows. -/
theorem readsFiring (store : Store key params pvs heights traces events d)
    (ranks : Constants.checkDeclarationRanks key = true)
    (constType : Constants.ReadsConstType key params pvs traces events d Γ limit)
    (piTail : ReadsPiTail d traces events)
    (level : Levels.checkAir key = true) (predicates : Levels.Predicates.checkInventory key = true)
    (reader : d.readLevel = Levels.read traces) (formers : checkFormer key = true)
    (certificates : checkCertificate key = true)
    (certified : ReadsCertificate key params pvs traces events d Γ limit) :
    ReadsFiring key params pvs traces events d Γ limit :=
  ⟨fun sent => formerPositive store ranks constType piTail level predicates reader formers sent,
    fun sent slot => ⟨certificateRank store.batch certificates sent, certified sent slot⟩⟩

end VLean.K.Judgment.Iota
