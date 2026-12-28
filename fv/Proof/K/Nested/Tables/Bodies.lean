import Proof.K.Nested.Tables.Resolve

set_option autoImplicit false
namespace VLean.K.Nested.Tables
open Swirl Expressions Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (provider_of_request Active)
open CoreSoundness (Names term)
open Shift (readTerm readTerms)
open Occur (kind_of_live)
open scoped Occur

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {p : PublicBlock} {rows : TableRows} {b first : F}

theorem range_drop {n i : Nat} (inside : i < n) :
    (List.range n).drop i = i :: (List.range n).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using inside), List.getElem_range]

/-- A unit NpProjBodies request computes con-leche's projection bodies of the
remaining constructor telescope. They are the entries of the table from body
`i` on, and they exhaust the table's field count. -/
theorem npProjBodies_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (reads : TableReads events d traces b first p rows)
    {owner vs count i rest tb : F}
    (sent : ((396, [b, first, owner, vs, count, i, rest, tb]), (1 : F)) ∈ events) :
    i.val + count.val = rows.fields tb.val ∧
    ConLeche.structProjBodiesGo (indexNames.constant (d.slot owner))
        (readTerms (blockNames p.original.large) d traces vs) count.val i.val
        (readTerm (blockNames p.original.large) d traces rest) =
      some (((List.range (rows.fields tb.val)).drop i.val).map (rows.bodyTerm p tb.val)) := by
  induction size : count.val using Nat.strong_induction_on generalizing vs count i rest with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch (checkedBus checked (bus := 396) (rows := bodiesMembers)
        (by simp [buses])) (by decide) sent
    simp only [bodiesMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _, _, _, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    · subst size
      have gap := live.bound (s := ⟨c 29, k (-1) +ₑ c 94, 170, 171⟩) (by decide) live.live
      have algebra : (-1 : F) + cell r.cur 94 = cell r.cur 94 - 1 := by grind
      have positive := le28 (by decide : (1 : F).val < 2 ^ 28) gap
        (by simpa only [total] using algebra)
      have pred : ((-1 : F) + cell r.cur 94).val = (cell r.cur 94).val - 1 := by
        rw [algebra, Fin.sub_val_of_le positive]
        rfl
      change 1 ≤ (cell r.cur 94).val at positive
      have next := valAddOne (live.natBound (col := 91) (by decide))
      have tail := ih _ (by simp only [total]; rw [pred]; omega)
        (live.request (bus := 396) (message := [c 63, c 88, c 129, c 163, k (-1) +ₑ c 94,
          k 1 +ₑ c 91, c 70, c 153]) (by decide)) rfl
      simp only [total] at tail
      rw [pred, next] at tail
      have binder := Infer.forall_at (blockNames p.original.large) store live
        (start := 120) (dom := 79) (body := 70) (by decide) (by decide) (by decide) (by decide)
      have values := Tele.cons_terms_at (blockNames p.original.large) store
        (Judgment.Stuck.readsConcat store helpers.concat) live
        (nil := 97) (single := 104) (head := 111) (tail := 156) (out := 163)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have arg : readTerm (blockNames p.original.large) d traces (cell r.cur 111) =
          ConLeche.structProjArgP (indexNames.constant (d.slot (cell r.cur 129)))
            (cell r.cur 91).val := by
        read_node 8 at 111 with store, live as node
        read_node 0 at 45 with store, live as zero
        rw [show cell r.cur 113 = cell r.cur 129 from live.column (col := 113) (rhs := c 129) (by decide),
          show cell r.cur 114 = cell r.cur 91 from live.column (col := 114) (rhs := c 91) (by decide),
          show cell r.cur 115 = cell r.cur 45 from live.column (col := 115) (rhs := c 45) (by decide)] at node
        rw [show cell r.cur 47 = 0 from live.poly (e := c 47) (by decide)] at zero
        simp only [readTerm, node, zero, term]
        rfl
      have body := Lift.npInstLift_of_request store helpers.lift helpers.instLift helpers.get
        (blockNames p.original.large)
        (live.request (bus := 168) (message := [c 79, c 156, k 0, c 54]) (by decide))
      have entry := reads.bodies (live.request (bus := 237)
        (message := [c 63, c 88, c 153, c 91, c 54]) (by decide))
      simp only [total] at body entry
      have inside : (cell r.cur 91).val < rows.fields (cell r.cur 153).val := by omega
      refine ⟨by omega, ?_⟩
      obtain ⟨n, count⟩ : ∃ n, (cell r.cur 94).val = n + 1 := ⟨(cell r.cur 94).val - 1, by omega⟩
      rw [count, Nat.add_sub_cancel, values, arg] at tail
      rw [count, binder, ConLeche.structProjBodiesGo, tail.2, range_drop inside]
      simp only [Option.map_some, List.map_cons, TableRows.bodyTerm, entry]
      rw [show term (blockNames p.original.large) id (readExpr d traces (cell r.cur 54)) = _ from body]
      rfl
    · have fields := (reads.entries (live.request (bus := 236)
        (message := [c 45, c 76, c 118, c 82, c 52, c 79]) (by decide))).2.2
      simp only [total] at fields
      have stop : (0 : F).val = 0 := rfl
      rw [← size, stop, fields]
      refine ⟨by omega, ?_⟩
      rw [List.drop_eq_nil_of_le (by simp)]
      rfl

/-- The scope conditions that `ProjectionAt` places on one projection body. -/
def BodyScoped (source : Core.Environment) (view : ConLeche.Env) (p : PublicBlock)
    (body : ConLeche.Expr) : Prop :=
  body.hasFvar = false ∧
    body.allLevelParamsDefined (formals p.original.numUniverses) = true ∧
    body.looseBVarsBounded (p.original.numParams + 1) = true ∧ ResolvesAt source view body

/-- A unit NpProjBody request establishes the scope conditions of every
earlier body of its table. -/
theorem npProjBody_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (levels : Occur.LevelRangeReads d traces events)
    {w : RelaxedWitness} (block : View.BlockTables events d traces b first p w)
    (reads : TableReads events d traces b first p rows)
    {source : Core.Environment} {view : ConLeche.Env}
    (resolve : ResolveReads events d b first source view 2)
    {tb i : F} (sent : ((398, [b, first, tb, i]), (1 : F)) ∈ events) :
    ∀ j < i.val, BodyScoped source view p (rows.bodyTerm p tb.val j) := by
  induction size : i.val using Nat.strong_induction_on generalizing i with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch (checkedBus checked (bus := 398) (rows := bodyMembers)
        (by simp [buses])) (by decide) sent
    simp only [bodyMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      subst size
    · intro j lt
      exact (Nat.not_lt_zero j lt).elim
    · have next := valAddOne (live.natBound (col := 116) (by decide))
      have earlier := ih _ (by omega : (cell r.cur 116).val < _)
        (live.request (bus := 398) (message := [c 45, c 61, c 119, c 116]) (by decide)) rfl
      have header := block.header (live.request (bus := 222)
        (message := [c 45, c 61, c 100, c 97, c 82, c 70, c 67, c 85, c 73, c 91, c 76, c 79, c 88,
          c 94, c 103, c 109, c 64, c 106]) (by decide))
      have entry := reads.bodies (live.request (bus := 237)
        (message := [c 45, c 61, c 119, c 116, c 52]) (by decide))
      have closed := Occur.npNoFv_of_request store helpers.noFvar (blockNames p.original.large)
        (live.request (bus := 195) (message := [c 52]) (by decide))
      have formalsIn := Occur.npLpIn_of_request store helpers.levels helpers.levelConcat helpers.levelIn
        helpers.levelsIn helpers.levelRange levels (blockNames p.original.large)
        (live.request (bus := 190) (message := [c 52, c 70, c 70 +ₑ c 97]) (by decide))
      have bound := Occur.npLBB_of_request store helpers.bound (blockNames p.original.large)
        (live.request (bus := 194) (message := [c 52, k 1 +ₑ c 82]) (by decide))
      have resolved := npRes_of_request store checked (blockNames p.original.large) rfl resolve
        (level := 2) (live.request (bus := 399) (message := [c 45, c 61, k 2, c 52]) (by decide))
      simp only [total] at header entry closed formalsIn bound resolved
      have sum : (cell r.cur 70 + cell r.cur 97).val = (cell r.cur 70).val + (cell r.cur 97).val := by
        have large := live.natBound (col := 70) (by decide)
        have arity := live.natBound (col := 97) (by decide)
        rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
      rw [sum, ← header.1, ← header.2.2, paramNames_block] at formalsIn
      rw [valAddOne (live.natBound (col := 82) (by decide)), ← header.2.1] at bound
      intro j lt
      rw [next] at lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with before | rfl
      · exact earlier j before
      · unfold TableRows.bodyTerm
        rw [entry]
        exact ⟨closed, formalsIn, bound, resolved⟩

/-- A unit NpProj request establishes the projection property of the table
recorded by the header entries. -/
theorem npProj_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (levels : Occur.LevelRangeReads d traces events)
    {w : RelaxedWitness} (block : View.BlockTables events d traces b first p w)
    (reads : TableReads events d traces b first p rows)
    {source : Core.Environment} {view : ConLeche.Env}
    (resolve : ResolveReads events d b first source view 2)
    {tb : F} (sent : ((397, [b, first, tb]), (1 : F)) ∈ events) :
    ProjectionAt source view (rows.table p tb.val) := by
  obtain ⟨m, among, r, live, message⟩ :=
    provider_of_request store.batch (checkedBus checked (bus := 397) (rows := projMembers)
      (by simp [buses])) (by decide) sent
  have same : m = proj := List.mem_singleton.mp among
  subst m
  change [_, _, _] = _ at message
  simp only [total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl⟩ := message
  obtain ⟨member, _, fields⟩ := reads.entries (live.request (bus := 236)
    (message := [c 48, c 79, c 136, c 130, c 55, c 133]) (by decide))
  obtain ⟨m, atMember, slot, _⟩ := block.members (live.request (bus := 226)
    (message := [c 48, c 79, c 130, c 88, c 85, c 82, c 112, c 121]) (by decide))
  have scopes := npProjBody_of_request store checked helpers levels block reads resolve
    (live.request (bus := 398) (message := [c 48, c 79, c 136, c 133]) (by decide))
  have diff := live.bound (s := ⟨c 31, k 2 +ₑ c 139 *ₑ k (-1), 151, 152⟩) (by decide) live.live
  have le := le28 (live.natBound (col := 139) (by decide)) diff (right := 2)
    (by simp only [total]; grind)
  obtain ⟨ci, stored⟩ := resolve.viewAny (live.request (bus := 240)
    (message := [c 48, c 79, c 139, c 88, c 45, c 142]) (by decide)) le
  simp only [total] at member fields atMember slot scopes stored
  refine ⟨by simp [TableRows.table], ?_, ?_⟩
  · intro body mem
    obtain ⟨i, lt, rfl⟩ := by simpa [TableRows.table] using mem
    exact scopes i (fields ▸ lt)
  · simp [TableRows.table, member, atMember, slot, stored]

/-- A unit NpProjAll request covers every table below its bound. -/
theorem npProjAll_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (levels : Occur.LevelRangeReads d traces events)
    {w : RelaxedWitness} (block : View.BlockTables events d traces b first p w)
    (reads : TableReads events d traces b first p rows)
    {source : Core.Environment} {view : ConLeche.Env}
    (resolve : ResolveReads events d b first source view 2)
    {tb : F} (sent : ((401, [b, first, tb]), (1 : F)) ∈ events) :
    ∀ t < tb.val, ProjectionAt source view (rows.table p t) := by
  induction size : tb.val using Nat.strong_induction_on generalizing tb with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch (checkedBus checked (bus := 401) (rows := allMembers)
        (by simp [buses])) (by decide) sent
    simp only [allMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      subst size
    · intro t lt
      exact (Nat.not_lt_zero t lt).elim
    · have next := valAddOne (live.natBound (col := 55) (by decide))
      have earlier := ih _ (by omega : (cell r.cur 55).val < _)
        (live.request (bus := 401) (message := [c 45, c 52, c 55]) (by decide)) rfl
      have last := npProj_of_request store checked helpers levels block reads resolve
        (live.request (bus := 397) (message := [c 45, c 52, c 55]) (by decide))
      intro t lt
      rw [next] at lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with before | rfl
      · exact earlier t before
      · exact last

end VLean.K.Nested.Tables
