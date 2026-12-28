import Proof.K.Judgment.AtCut
import Proof.K.Judgment.CheckLeaves
import Proof.K.Judgment.InferCheck
import Proof.K.Judgment.Equality
import Proof.K.Judgment.Application
import Proof.K.Judgment.CheckLet
import Proof.K.Judgment.Binders
import Proof.K.Judgment.Constants
import Proof.K.Judgment.Delta
import Proof.K.Judgment.LiteralTyping.Masked
import Proof.K.Judgment.Conversion
import Proof.K.Judgment.Stuck
import Proof.K.Judgment.Quotient
import Proof.K.Judgment.NatAdd
import Proof.K.Judgment.RedProj
import Proof.K.Judgment.Projection
import Proof.K.Judgment.StructureEq
import Proof.K.Judgment.Iota
import Proof.K.Judgment.Arithmetic
import Proof.K.Judgment.StringRules
import Proof.K.Judgment.Grouped

/-! Simultaneous induction on the ranks of judgments and of Normal and
Stuck requests. Conversion reads Normal, which can read Stuck, which
can in turn use a reduction. Every edge must decrease the rank. -/

set_option autoImplicit false
namespace VLean.K
open Swirl Core Core.Families JudgmentRouting
open Point (Reading Below)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {traces : List (Option Trace)} {events : List Event} {d : Reading}
  {Γ : Context} {n m : Nat}

theorem Point.Below.mono (h : Below key params pvs traces events d Γ n) (le : m ≤ n) :
    Below key params pvs traces events d Γ m where
  check lt := h.check (lt.trans_le le)
  infer lt := h.infer (lt.trans_le le)
  red lt := h.red (lt.trans_le le)
  defeq lt := h.defeq (lt.trans_le le)

namespace Judgment

/-- The two typing buses have a finite, exhaustive list of providers. -/
private theorem typing_routes {route : Route} {a : Air} {trace : Trace} {pv : Array F}
    {j bus : Nat} {out : List Event} {msg : List F}
    (h : ProviderRow key route a params pvs traces trace pv j out events bus msg) :
    (bus = 18 → route.air ∈ [36,133,134,135,136,137,138,139,140,141,142,153]) ∧
    (bus = 19 → route.air ∈ [38,143,144,145,146,147,148,149,150,151,152,154]) := by
  obtain ⟨_, _, _, sent⟩ := h.received
  have eq : route.bus = bus := congrArg (fun e : Event => e.1.1) sent
  have all : routes.all (fun r => decide
      ((r.bus = 18 → r.air ∈ [36,133,134,135,136,137,138,139,140,141,142,153]) ∧
       (r.bus = 19 → r.air ∈ [38,143,144,145,146,147,148,149,150,151,152,154]))) = true := by decide
  rw [← eq]
  exact of_decide_eq_true (List.all_eq_true.mp all route h.listed)

/-- The remaining alternatives in each dispatch are determined by the
finite inventory of registers, including strict and non-strict providers. -/
private theorem last_route {route : Route} {a : Air} {trace : Trace} {pv : Array F}
    {j bus : Nat} {out : List Event} {msg : List F}
    (h : ProviderRow key route a params pvs traces trace pv j out events bus msg) :
    (bus = 20 → route.air ∉ [40,161,162,163,164,165,166,167,168,169,170,211,221,222,223,233] →
      route.air = 234) ∧
    (bus = 21 → route.air ≠ 42 → route.air ∉ Equality.solved → route.air ∉ Conversion.solved →
      route.air ∉ StructureEq.solved → route.air ≠ 233 → route.air = 234) := by
  obtain ⟨_, _, _, sent⟩ := h.received
  have eq : route.bus = bus := congrArg (fun e : Event => e.1.1) sent
  have all : routes.all (fun r => decide
      ((r.bus = 20 → r.air ∈ [40,161,162,163,164,165,166,167,168,169,170,211,221,222,223,233,234]) ∧
       (r.bus = 21 → r.air ∈ [42,233,234] ++ Equality.solved ++ Conversion.solved ++ StructureEq.solved))) =
      true := by decide
  obtain ⟨red, defeq⟩ := of_decide_eq_true (List.all_eq_true.mp all route h.listed)
  rw [← eq]
  constructor
  · intro bus absent
    have mem := red bus
    change route.air ∈ [40,161,162,163,164,165,166,167,168,169,170,211,221,222,223,233] ++ [234] at mem
    exact List.mem_singleton.mp ((List.mem_append.mp mem).resolve_left absent)
  · intro bus imported basic conversion structureEq strings
    simpa [imported, basic, conversion, structureEq, strings] using defeq bus

theorem below_of_rows {limit : Nat} {allow : Nat → Bool} {log : J0.Log} {valid : Entry → Prop}
    {read : J0.Digest → VLean.Expr} {dec : Expressions.Decoders}
    {refs : Expressions.References} {arena : Nat → Vector F 8}
    (boundary : checkBoundary key = true)
    (setup : Setup params log) (compress : UnitCompressLogged log events)
    (good : ¬J0.Bad log) (prior : ImportsBacked log valid events)
    (operands : ReadsOperands (dec.reading traces) read events)
    (history : ∀ e, valid e → J0.Hash log 73 [] e.info → Meaning (masked Γ allow) read log e)
    (inferRule : checkInferFromCheck key = true)
    (routing : Routing key params pvs traces events)
    (inventory : checkLeaves key = true) (store : ReadsLeaves (dec.reading traces) events)
    {heights : List (Option Nat)}
    (buses : JudgmentRouting.checkInventory key = true)
    (apps : Application.checkInventory key = true) (simple : Rule.checkSingle key = true)
    (reductions : Rule.checkReduction key = true) (lets : Rule.checkLet.matches key = true)
    (binders : Binders.checkInventory key = true)
    (localStore : Application.Store key params pvs heights traces events dec)
    (inst : Application.ReadsInst dec traces events)
    (abs : Binders.ReadsAbs dec traces events) (imax : Binders.ReadsLIMaxS dec events)
    (eager : Application.ReadsEagerAddress params dec refs (masked Γ allow).1 events)
    (replay : ExportCore.SetupReplay arena params log)
    (equalities : Equality.checkEquality key = true) (terms : Equality.ReadsTerms (dec.reading traces) events)
    (guards : Equality.ShapeGuards (dec.reading traces) (masked Γ allow) events) (norms : Equality.LevelNorms (dec.reading traces) events)
    (levelEq : Arrays.Equality.checkInventory key = true)
    (arrays : ∀ i, dec.readLevels i = (Arrays.Kind.level.read traces i).map dec.readLevel)
    (kinds : Equality.SlotKinds (masked Γ allow).1 dec events)
    (conversion : Conversion.checkInventory key = true)
    (normalRows : Normal.checkInventory key = true)
    (consumerRanks : Normal.checkConsumerRanks key = true)
    (stuckRanks : Normal.checkStuckRanks key = true)
    (stuckRows : Stuck.checkInventory key = true)
    (concat : Stuck.checkConcat key = true)
    (ranks : Ranks.checkProviderInventory key = true)
    (declarationReads : Stuck.RankedDeclarations (masked Γ allow) dec events limit)
    (redProj : RedProj.checkInventory key = true)
    (get : Arrays.checkGet key = true)
    (universes : RedProj.ReadsUniverseCount (masked Γ allow).2.toDeclarations dec events)
    (ctor : ∀ {i kind tail}, ((7, i :: kind :: tail), (1 : F)) ∈ events →
      (masked Γ allow).1.kind (dec.slot i) = .ctorSlot → kind = 5)
    (spines : Spine.checkInventory key = true)
    (levels : Levels.checkAir key = true) (reader : dec.readLevel = Levels.read traces)
    (arrayReader : dec.readLevels = Arrays.readLevels traces)
    (projection : Projection.checkInventory key = true)
    (constants : Constants.checkInventory key = true)
    (literalRows : LiteralTyping.checkInventory key = true)
    (literalReads : LiteralTyping.Reads params dec Γ.1 traces events)
    (levelInst : Constants.ReadsLInstS dec traces events)
    (declarations : Constants.ReadsConstType key params pvs traces events dec (masked Γ allow) limit)
    (delta : Delta.checkInventory key = true)
    (natOp : Shape.ReadsNatOp dec (masked Γ allow).1 events)
    (values : Delta.ReadsConstValue key params pvs traces events dec (masked Γ allow) limit)
    (natAdd : NatAdd.checkInventory key = true)
    (literals : Literals.checkInventory key = true)
    (bounded : Literals.Bounded.checkInventory key = true)
    (commit : ClosedExpr.checkCommitInventory key = true)
    (canonical : ∃ base, dec = Literals.decoders key params events base)
    (arithmetic : Arithmetic.checkInventory key = true)
    (arithReads : Arithmetic.Reads params dec Γ.1 traces events)
    (quotient : Quotient.checkInventory key = true)
    (quotPins : Quotient.ReadsPins params dec (masked Γ allow).1 events)
    (mkKind : Quotient.ReadsMkKind (masked Γ allow).1)
    (structures : StructureEq.checkInventory key = true)
    (iota : Iota.Checks key) (recursors : Iota.RankedRules (masked Γ allow) dec traces events limit)
    (stringRows : StringRules.Group key params pvs heights traces events dec (masked Γ allow) limit)
    (eligible : Eligible params events dec allow limit)
    (empty : LiteralTyping.checkEmptySets key = true)
    (arithmeticPins : Arithmetic.checkImplicit key = true)
    (types : Slot.checkTypes key = true)
    (grouped : Grouped.Checks key) (classes : Grouped.ReadsPrimitive dec (masked Γ allow).1 events) :
    Below key params pvs traces events (dec.reading traces) (masked Γ allow) limit := by
  have plain : Projection.ReadsLInst dec traces events :=
    Projection.readsLInst localStore (Bool.and_eq_true_iff.mp projection).2 levels reader arrays
  have certified : Iota.ReadsCertificate key params pvs traces events dec (masked Γ allow) limit :=
    Iota.readsCertificate localStore iota.ranks arrays
    (Spine.readsSpine localStore iota.spines) (Stuck.readsConcat localStore iota.concat) plain
    declarations (Iota.readsPeelArgs localStore routing inst iota.peel)
    (Iota.readsParameterPairs localStore routing iota.pairs) iota.equal norms iota.certificates
  have firing := Iota.readsFiring localStore iota.ranks declarations
    (Projection.readsPiTail localStore iota.piTail) iota.levels iota.predicates reader
    iota.formers iota.certificates certified
  have tables : Projection.Lookups key params pvs traces events dec (masked Γ allow) limit :=
    ⟨fun slot family => universes slot family, fun sent => declarationReads.ctorOf sent,
      fun sent _ _ => (declarationReads.indData sent).2,
      fun sent _ _ => (declarationReads.ctorData sent).2⟩
  have slots : Normal.ReadsSlots (masked Γ allow).1 dec events :=
    ⟨fun req eq => declarationReads.kind req (by rw [eq]; rfl),
     fun req eq => declarationReads.kind req (by rw [eq]; rfl),
     fun req eq => declarationReads.kind req (by rw [eq]; rfl), ctor⟩
  suffices ∀ n ≤ limit, Below key params pvs traces events (dec.reading traces) (masked Γ allow) n ∧
      Normal.Below (dec.reading traces) (masked Γ allow) events n ∧
      Normal.StuckBelow (dec.reading traces) (masked Γ allow) events n from (this limit le_rfl).1
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun lt _ => (Nat.not_lt_zero _ lt).elim,
      fun lt _ => (Nat.not_lt_zero _ lt).elim⟩ <;> intros <;> omega
  | succ n ih =>
    intro le
    obtain ⟨earlier, normals, stuck⟩ := ih (Nat.le_of_succ_le le)
    have stuckAt {k : F} (lt : k.val < n.succ) :
        Normal.StuckBelow (dec.reading traces) (masked Γ allow) events k.val :=
      fun less req => stuck (less.trans_le (Nat.le_of_lt_succ lt)) req
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro x y k lt ⟨route, a, trace, pv, j, out, provider⟩
      by_cases imported : route.air = 36
      · exact (import_of_provider boundary provider (by simp [imported]) setup compress
          good prior).check operands history
      by_cases leaf : route.air = 133 ∨ route.air = 136
      · exact check_of_leaf inventory store provider leaf (masked Γ allow)
      have ih := earlier.mono (Nat.le_of_lt_succ lt)
      by_cases literal : route.air = 134 ∨ route.air = 135
      · exact LiteralTyping.check_literal_masked (Γ := Γ) literalRows empty types (Bool.and_eq_true_iff.mp constants).2
          routing localStore arrays literalReads (eligible.mono (lt.trans_le le).le)
          (declarations.mono (lt.trans_le le).le) provider literal ih
      by_cases constant : route.air = 137
      · exact Constants.check_const_row constants routing localStore arrays levelInst
          (declarations.mono (lt.trans_le le).le) provider constant ih
      by_cases supported : route.air ∈ [138,139,140,141,142]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at supported
        rcases supported with app | openApp | lam | letRule | pi
        · exact Application.check_app_row apps routing localStore inst provider app ih
        · exact Application.check_app_open_row apps routing localStore inst eager replay provider openApp ih
        · exact Binders.check_lam_row binders routing localStore inst abs provider lam ih
        · exact Rule.check_let lets routing localStore inst provider letRule ih
        · exact Binders.check_pi_row binders routing localStore inst imax provider pi ih
      have proj : route.air = 153 := by
        have all := (typing_routes provider).1 rfl
        simp at all supported
        tauto
      exact Projection.check_proj_row projection routing localStore arrays levelInst
        (declarations.mono (lt.trans_le le).le) inst levels reader
        (tables.mono (lt.trans_le le).le) provider proj ih
    · rintro x y k lt ⟨route, a, trace, pv, j, out, provider⟩
      by_cases imported : route.air = 38
      · exact (import_of_provider boundary provider (by simp [imported]) setup compress
          good prior).infer operands history
      by_cases leaf : route.air = 143 ∨ route.air = 146
      · exact (typing_of_leaf inventory store provider (by simp; tauto) (masked Γ allow)).2
      have ih := earlier.mono (Nat.le_of_lt_succ lt)
      by_cases literal : route.air = 144 ∨ route.air = 145
      · exact LiteralTyping.infer_literal_masked (Γ := Γ) literalRows empty types (Bool.and_eq_true_iff.mp constants).2
          routing localStore arrays literalReads (eligible.mono (lt.trans_le le).le)
          (declarations.mono (lt.trans_le le).le) provider literal ih
      by_cases constant : route.air = 147
      · exact Constants.infer_const_row constants routing localStore arrays levelInst
          (declarations.mono (lt.trans_le le).le) provider constant ih
      by_cases fromCheck : route.air = 152
      · exact infer_of_check_row inferRule routing provider fromCheck ih
      by_cases app : route.air = 148
      · exact Application.infer_app_row apps routing localStore inst provider app ih
      by_cases lam : route.air = 149
      · exact Binders.infer_lam_row binders routing localStore inst abs provider lam ih
      by_cases pi : route.air = 151
      · exact Binders.infer_pi_row binders routing localStore inst imax provider pi ih
      by_cases letRule : route.air = 150
      · exact Rule.infer_let simple routing localStore inst provider letRule ih
      have proj : route.air = 154 := by
        have all := (typing_routes provider).2 rfl
        simp at all
        tauto
      exact Projection.infer_proj_row projection routing localStore arrays levelInst
        (declarations.mono (lt.trans_le le).le) inst levels reader
        (tables.mono (lt.trans_le le).le) provider proj ih
    · rintro x y k lt ⟨route, a, trace, pv, j, out, provider⟩
      by_cases imported : route.air = 40
      · exact (import_of_provider boundary provider (by simp [imported]) setup compress
          good prior).red operands history
      have ih := earlier.mono (Nat.le_of_lt_succ lt)
      by_cases add : route.air = 161
      · obtain ⟨base, rfl⟩ := canonical
        exact NatAdd.red_nat_add_row natAdd routing localStore literals bounded commit
          compress good arrays ⟨(arithReads.operator (cls := 0) rfl).read⟩
          (declarations.mono (lt.trans_le le).le) provider add ih
      by_cases proj : route.air = 162
      · exact RedProj.red_proj_row redProj routing localStore spines get arrays
          (declarationReads.mono (lt.trans_le le).le) universes ih provider proj
      by_cases supported : route.air ∈ [163,164,165,169,170]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at supported
        rcases supported with beta | zeta | unfoldDef | app | trans
        · exact Rule.red_beta (Γ := masked Γ allow) simple routing localStore inst provider beta
        · exact Rule.red_zeta (Γ := masked Γ allow) simple routing localStore inst provider zeta
        · exact Delta.red_delta_row delta routing localStore arrays natOp levelInst
            (declarations.mono (lt.trans_le le).le) (values.mono (lt.trans_le le).le) provider unfoldDef ih
        · exact Rule.red_app reductions routing localStore provider app ih
        · exact Rule.red_trans reductions routing localStore provider trans ih
      by_cases quot : route.air = 211
      · exact Quotient.red_quotient_row quotient routing localStore arrays reader norms
          (declarations.mono (lt.trans_le le).le) literalReads.types quotPins
          (declarationReads.mono (lt.trans_le le).le) mkKind ih provider quot
      by_cases recursor : route.air ∈ [166,167,168]
      · exact Iota.red_of_checks iota localStore routing arrays reader inst norms
          ⟨declarationReads.mono (lt.trans_le le).le, levelInst, plain,
            declarations.mono (lt.trans_le le).le, natOp, recursors.mono (lt.trans_le le).le⟩ ih (stuckAt lt) provider recursor
      by_cases arith : route.air = 221 ∨ route.air = 222 ∨ route.air = 223
      · exact Arithmetic.red_arithmetic_masked (Γ := Γ) localStore literals (Bool.and_eq_true_iff.mp constants).2
          arrays arithReads arithmetic routing (declarations.mono (lt.trans_le le).le) provider arith ih
          (eligible.mono (lt.trans_le le).le) types arithmeticPins
      by_cases stringRule : route.air = 233
      · exact stringRows.red (lt.trans_le le) ih provider stringRule
      apply Grouped.red grouped.rows grouped.major grouped.data grouped.fields grouped.ranks
        iota.piTail grouped.apps localStore buses ranks stuckRanks concat spines delta levels reader
        arrayReader declarationReads tables.universes recursors classes levelInst declarations values
        firing (lt.trans_le le) ih (stuckAt lt) provider
      apply (last_route provider).1 rfl
      · simp at recursor arith
        simpa [imported, add, proj, quot, recursor.1, recursor.2.1, recursor.2.2,
          arith.1, arith.2.1, arith.2.2, stringRule] using supported
    · rintro x y k mode lt ⟨route, a, trace, pv, j, out, provider⟩
      by_cases imported : route.air = 42
      · exact (import_of_provider boundary provider (by simp [imported]) setup compress
          good prior).defeq operands history mode
      have ih := earlier.mono (Nat.le_of_lt_succ lt)
      by_cases supported : route.air ∈ Equality.solved
      · exact Equality.defeq_of_rule localStore inst buses routing equalities terms guards norms
          levelEq arrays kinds provider supported ih
      by_cases converted : route.air ∈ Conversion.solved
      · exact Conversion.defeq_of_rule conversion routing localStore terms normalRows
          consumerRanks (normals.mono (Nat.le_of_lt_succ lt)) kinds spines inst levels reader
          provider converted ih
      by_cases structured : route.air ∈ StructureEq.solved
      · exact StructureEq.defeq_of_rule structures routing localStore terms normalRows
          (normals.mono (Nat.le_of_lt_succ lt)) kinds spines concat levelEq arrays norms
          (tables.mono (lt.trans_le le).le) provider structured ih
      by_cases stringRule : route.air = 233
      · exact stringRows.defeq (lt.trans_le le) ih provider stringRule
      exact Grouped.defeq grouped.rows grouped.safe grouped.apps localStore buses ranks
        normalRows stuckRanks levels reader arrayReader delta classes natOp levelInst declarations
        values (lt.trans_le le) ih (normals.mono (Nat.le_of_lt_succ lt)) (stuckAt lt) provider
        ((last_route provider).2 rfl imported supported converted structured stringRule)
    · intro i stage k lt sent
      exact Normal.step localStore normalRows stuckRanks (Spine.readsSpine localStore spines)
        guards slots declarationReads.publicSlot
        (Normal.RankedRecData.mono declarationReads.recData (lt.trans_le le).le) sent
        (normals.mono (Nat.le_of_lt_succ lt)) (stuckAt lt)
    · intro i k neutral lt sent
      exact Stuck.step localStore stuckRows stuckRanks spines concat buses ranks levels reader
        arrayReader (declarationReads.mono (lt.trans_le le).le) sent
        (earlier.mono (Nat.le_of_lt_succ lt)) (stuckAt lt)

end Judgment
end VLean.K
