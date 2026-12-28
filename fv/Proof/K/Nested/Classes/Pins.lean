import Proof.K.Nested.Classes.Members

/-! The pins of the outside classes (`NpPins`, bus 345, over `NpPinsDs`, bus 346): the
parameters of an outside class are typed, and its former's type accepts them, at the
former view. A member's class has nothing to pin. -/

set_option autoImplicit false
namespace VLean.K.Nested.Classes
open Swirl Expressions Core Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open CoreSoundness (term level declarationNames)
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (on eq need natural)
open Shift (readTerm readTerms)
open Tables (blockNames)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness} {rows : ClassRows}
  {slotClass : Nat → Nat} {before : Context} {groups : List SourceGroup}

/-- What a unit NpPinsDs request says: the parameters of the class from `j` on are typed at
the former view, under the block's parameters. -/
def PinsDsMeaning (roles : Roles) (src : Sources before groups) (p : PublicBlock)
    (rows : ClassRows) (cls j : Nat) : Prop :=
  ∀ i e, j ≤ i → (rows.ds cls)[i]? = some e →
    ∃ ty, (formerBundle roles src p).infer before.1 p.original.numParams
      (term (blockNames p.original.large) id e) ty

theorem npPinsDs_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (roles : Roles) (src : Sources before groups)
    (reads : HeaderReads events (Arrays.withLevels d traces) traces b first p w rows slotClass)
    (infers : Infer.Reads events d traces b first 1 (formerInfer roles src p)) {cls j : F}
    (sent : ((346, [b, first, cls, j]), (1 : F)) ∈ events) :
    PinsDsMeaning roles src p rows cls.val j.val := by
  induction rank : 2 ^ 28 - j.val using Nat.strong_induction_on generalizing j with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
      (checkedBus checked (bus := 346) (rows := [pinsdsNil, pinsdsStep]) (by simp [buses]))
      (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
    · obtain ⟨_, _, ds, _⟩ := reads.classes (live.request (bus := 232)
        (message := [c 65, c 82, c 72, c 94, c 121, c 75, c 133, c 130, k 0,
          c 127, c 85]) (by decide))
      have size := (Occur.array_length store live (start := 75) (by decide)).1
      rw [show cell r.cur 79 = cell r.cur 118 from
        live.column (col := 79) (rhs := c 118) (by decide)] at size
      simp only [total] at ds
      intro i e le found
      rw [ds] at found
      have := (List.getElem?_eq_some_iff.mp found).1
      omega
    · have counts : p.original.numParams = (cell r.cur 130).val := (reads.counts
        (live.request (bus := 222) (message := header 83 100 112) (by decide))).1
      obtain ⟨_, _, ds, _⟩ := reads.classes (live.request (bus := 232)
        (message := [c 83, c 100, c 90, c 167, c 194, c 93, c 206, c 203, k 0,
          c 200, c 103]) (by decide))
      have entry := Occur.getTermAt store helpers.infer.get (blockNames p.original.large)
        (live.request (bus := 8) (message := [c 93, c 191, c 65]) (by decide))
      have typed := Infer.npInfer_of_request store helpers.infer helpers.inference infers
        (live.request (bus := 253) (message := [c 83, c 100, k 1, c 164, c 130, c 65,
          c 74]) (by decide))
      have small := live.natBound (col := 191) (by decide)
      have next := valAddOne small
      have rest := ih _ (rank ▸ (by simp only [total, next]; omega)) (live.request (bus := 346)
        (message := [c 83, c 100, c 90, k 1 +ₑ c 191]) (by decide)) rfl
      simp only [total, next] at rest ds entry typed
      intro i e le found
      rcases Nat.eq_or_lt_of_le le with rfl | after
      · rw [readTerms, List.getElem?_map, ← ds, found, Option.map_some, Option.some.injEq] at entry
        exact ⟨_, by rw [entry, counts]; exact typed⟩
      · exact rest i e after found

theorem npPins_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (roles : Roles) (src : Sources before groups)
    (reads : HeaderReads events (Arrays.withLevels d traces) traces b first p w rows slotClass)
    (source : SourceReads events (Arrays.withLevels d traces) traces b first src.environment)
    (infers : Infer.Reads events d traces b first 1 (formerInfer roles src p)) {cls : F}
    (sent : ((345, [b, first, cls]), (1 : F)) ∈ events) :
    PinsAt before.1 (formerBundle roles src p) (ConLeche.mkFEnv src.environment)
      p.original.numParams
      (rows.major p.original.large src.environment (shape p w.sort) w.params cls.val) := by
  let names := blockNames p.original.large
  let D := Arrays.withLevels d traces
  obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
    (checkedBus checked (bus := 345) (rows := [pinsMember, pinsOutside]) (by simp [buses]))
    (by decide) sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    change [_, _, _] = _ at message
    simp only [total, List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
  · obtain ⟨_, _, _, _, _, member, _⟩ := reads.classes (live.request (bus := 232)
      (message := [c 65, c 82, c 72, c 94, c 118, c 75, c 133, c 130, c 124,
        c 127, c 85]) (by decide))
    have some := nonzero_row live (value := c 124) (flag := 136) (inverse := 137)
      (by decide) (by decide)
    simp only [total] at member some
    intro none
    exfalso
    have positive : (cell r.cur 124).val ≠ 0 := fun zero => some (Fin.ext zero)
    obtain ⟨t, at_t⟩ := Nat.exists_eq_succ_of_ne_zero positive
    simp only [ClassRows.major, member, at_t] at none
    cases none
  · have counts : p.original.numParams = (cell r.cur 129).val := (reads.counts
      (live.request (bus := 222) (message := header 75 99 111) (by decide))).1
    obtain ⟨ind, lvls, ds, _⟩ := reads.classes (live.request (bus := 232)
      (message := [c 75, c 99, c 82, c 163, c 187, c 92, c 199, c 196, k 0,
        c 193, c 102]) (by decide))
    have pins := npPinsDs_of_request store checked helpers roles src reads infers
      (live.request (bus := 346) (message := [c 75, c 99, c 82, k 0]) (by decide))
    obtain ⟨caps, stored, _, bound⟩ := source.ind (live.request (bus := 241) (message := [c 75,
      c 99, k 0, c 163, c 72, c 239, c 202, c 236, c 65, c 85])
      (by decide))
    have telescope := (Tele.npPiAll_of_request store helpers.piAll helpers.infer.concat
      (declarationNames indexNames (formals (cell r.cur 72).val))
      (live.request (bus := 201) (message := [c 239, c 212, c 205, c 215]) (by decide))).1
    obtain ⟨u, sorted⟩ := sort_row store
      (declarationNames indexNames (formals (cell r.cur 72).val))
      live (start := 215) (by decide) (by decide)
    have levels : (Arrays.readLevels traces (cell r.cur 187)).length =
        (cell r.cur 72).val := by
      rw [← show cell r.cur 191 = cell r.cur 72 from
        live.column (col := 191) (rhs := c 72) (by decide)]
      simpa [Arrays.readLevels] using
        (Infer.levelView store live (start := 187) (by decide)).length
    have inst := formerType_of_request store helpers p.original.large
      (n := (cell r.cur 72).val) (by simp only [total, levels]; exact le_refl _) bound
      (live.request (bus := 174) (message := [c 239, c 187, c 227]) (by decide))
    have spine := Infer.npSpine_of_request store helpers.infer helpers.inference infers
      (live.request (bus := 254) (message := [c 75, c 99, k 1, c 224, c 129, c 227,
        c 92, k 0]) (by decide))
    simp only [total] at ind lvls ds pins stored telescope inst spine
    intro _
    refine ⟨?_, _, caps, by rw [ConLeche.mkFEnv_find?]; simpa only [ClassRows.major, ind] using stored,
      ?_, ?_, ?_⟩
    · intro a mem
      obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
      obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp inside
      exact pins i e (Nat.zero_le _) found
    · simp only [ClassRows.major, lvls, List.length_map, levels]
      simp [formals]
    · rw [ConLeche.formerDefHeaded, ConLeche.formerResSort, piResult_eq]
      change (match (readTerm (declarationNames indexNames (formals (cell r.cur 72).val)) D traces
        (cell r.cur 239)).piBinders.2 with | .sort s => some s | _ => none).isNone = false
      rw [telescope, sorted]
      rfl
    · have moved : readTerm names D traces (cell r.cur 227) = _ := inst
      simp only [ClassRows.major, lvls, ds]
      rw [← moved, counts]
      exact spine

end VLean.K.Nested.Classes
