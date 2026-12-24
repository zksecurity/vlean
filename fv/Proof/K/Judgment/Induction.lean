import Proof.K.Judgment.CheckLeaves
import Proof.K.Judgment.InferCheck
import Proof.K.Judgment.Equality
import Proof.K.Judgment.Application
import Proof.K.Judgment.CheckLet
import Proof.K.Judgment.Binders
import Proof.K.Judgment.Constants
import Proof.K.Judgment.LiteralTyping
import Proof.K.Judgment.Conversion

/-! Simultaneous induction on the natural rank carried in four K
judgment messages. The induction hypothesis is the one used directly
by the theorem-admission proof. -/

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

/-- The non-import rules may only use judgments at strictly smaller
ranks. The induction handles imports, Check and Infer leaves,
literals, constants, applications, binders, lets, Check-to-Infer, four reductions and the conversion
rules listed in Equality.solved and Conversion.solved. -/
structure Remaining (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Reading) (Γ : Context)
    (limit : Nat) : Prop where
  check : ∀ {x y k : F} {route a trace pv j out},
    k.val < limit → Below key params pvs traces events d Γ k.val →
    ProviderRow key route a params pvs traces trace pv j out events 18 [x, y, k] →
    route.air ∉ [36,133,134,135,136,137,138,139,140,141,142] → Check Γ.1 Γ.2 (d.expr x) (d.expr y)
  infer : ∀ {x y k : F} {route a trace pv j out},
    k.val < limit → Below key params pvs traces events d Γ k.val →
    ProviderRow key route a params pvs traces trace pv j out events 19 [x, y, k] →
    route.air ∉ [38,143,144,145,146,147,148,149,150,151,152] →
    Infer Γ.1 Γ.2 (d.expr x) (d.expr y)
  red : ∀ {x y k : F} {route a trace pv j out},
    k.val < limit → Below key params pvs traces events d Γ k.val →
    ProviderRow key route a params pvs traces trace pv j out events 20 [x, y, k] →
    route.air ∉ [40,163,164,169,170] → Red Γ.1 Γ.2 (d.expr x) (d.expr y)
  defeq : ∀ {x y k : F} {mode : Bool} {route a trace pv j out},
    k.val < limit → Below key params pvs traces events d Γ k.val →
    ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, k] →
    route.air ≠ 42 → route.air ∉ Equality.solved → route.air ∉ Conversion.solved →
    DefEq Γ.1 Γ.2 (d.expr x) (d.expr y) mode

theorem below_of_rows {limit : Nat} {log : J0.Log} {valid : Entry → Prop}
    {read : J0.Digest → VLean.Expr} {dec : Expressions.Decoders}
    {refs : Expressions.References} {arena : Nat → Vector F 8}
    (boundary : checkBoundary key = true)
    (setup : Setup params log) (compress : UnitCompressLogged log events)
    (good : ¬J0.Bad log) (prior : ImportsBacked log valid events)
    (operands : ReadsOperands (dec.reading traces) read events)
    (history : ∀ e, valid e → Meaning Γ read log e)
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
    (eager : Application.ReadsEagerAddress params dec refs Γ.1 events)
    (replay : ExportCore.SetupReplay arena params log)
    (equalities : Equality.checkEquality key = true) (terms : Equality.ReadsTerms (dec.reading traces) events)
    (guards : Equality.ShapeGuards (dec.reading traces) Γ events) (norms : Equality.LevelNorms (dec.reading traces) events)
    (levelEq : Arrays.Equality.checkInventory key = true)
    (arrays : ∀ i, dec.readLevels i = (Arrays.Kind.level.read traces i).map dec.readLevel)
    (kinds : Equality.SlotKinds Γ.1 dec events)
    (conversion : Conversion.checkInventory key = true)
    (normal : Conversion.ReadsNormal (dec.reading traces) Γ events)
    (spines : Spine.checkInventory key = true)
    (levels : Levels.checkAir key = true) (reader : dec.readLevel = Levels.read traces)
    (constants : Constants.checkInventory key = true)
    (literalRows : LiteralTyping.checkInventory key = true)
    (literalReads : LiteralTyping.Reads params dec Γ.1 traces events)
    (levelInst : Constants.ReadsLInstS dec traces events)
    (declarations : Constants.ReadsConstType key params pvs traces events dec Γ)
    (steps : Remaining key params pvs traces events (dec.reading traces) Γ limit) :
    Below key params pvs traces events (dec.reading traces) Γ limit := by
  suffices ∀ n ≤ limit, Below key params pvs traces events (dec.reading traces) Γ n from this limit le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    constructor <;> intros <;> omega
  | succ n ih =>
    intro le
    have earlier := ih (Nat.le_of_succ_le le)
    constructor
    · rintro x y k lt ⟨route, a, trace, pv, j, out, provider⟩
      by_cases imported : route.air = 36
      · exact (import_of_provider boundary provider (by simp [imported]) setup compress
          good prior).check operands history
      by_cases leaf : route.air = 133 ∨ route.air = 136
      · exact check_of_leaf inventory store provider leaf Γ
      have ih := earlier.mono (Nat.le_of_lt_succ lt)
      by_cases literal : route.air = 134 ∨ route.air = 135
      · exact LiteralTyping.check_literal_row literalRows (Bool.and_eq_true_iff.mp constants).2
          routing localStore arrays literalReads declarations provider literal ih
      by_cases constant : route.air = 137
      · exact Constants.check_const_row constants routing localStore arrays levelInst declarations
          provider constant ih
      by_cases supported : route.air ∈ [138,139,140,141,142]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at supported
        rcases supported with app | openApp | lam | letRule | pi
        · exact Application.check_app_row apps routing localStore inst provider app ih
        · exact Application.check_app_open_row apps routing localStore inst eager replay provider openApp ih
        · exact Binders.check_lam_row binders routing localStore inst abs provider lam ih
        · exact Rule.check_let lets routing localStore inst provider letRule ih
        · exact Binders.check_pi_row binders routing localStore inst imax provider pi ih
      exact steps.check (lt.trans_le le) ih provider (by simp at supported ⊢; tauto)
    · rintro x y k lt ⟨route, a, trace, pv, j, out, provider⟩
      by_cases imported : route.air = 38
      · exact (import_of_provider boundary provider (by simp [imported]) setup compress
          good prior).infer operands history
      by_cases leaf : route.air = 143 ∨ route.air = 146
      · exact (typing_of_leaf inventory store provider (by simp; tauto) Γ).2
      have ih := earlier.mono (Nat.le_of_lt_succ lt)
      by_cases literal : route.air = 144 ∨ route.air = 145
      · exact LiteralTyping.infer_literal_row literalRows (Bool.and_eq_true_iff.mp constants).2
          routing localStore arrays literalReads declarations provider literal ih
      by_cases constant : route.air = 147
      · exact Constants.infer_const_row constants routing localStore arrays levelInst declarations
          provider constant ih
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
      exact steps.infer (lt.trans_le le) ih provider (by simp; tauto)
    · rintro x y k lt ⟨route, a, trace, pv, j, out, provider⟩
      by_cases imported : route.air = 40
      · exact (import_of_provider boundary provider (by simp [imported]) setup compress
          good prior).red operands history
      have ih := earlier.mono (Nat.le_of_lt_succ lt)
      by_cases supported : route.air ∈ [163,164,169,170]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at supported
        rcases supported with beta | zeta | app | trans
        · exact Rule.red_beta (Γ := Γ) simple routing localStore inst provider beta
        · exact Rule.red_zeta (Γ := Γ) simple routing localStore inst provider zeta
        · exact Rule.red_app reductions routing localStore provider app ih
        · exact Rule.red_trans reductions routing localStore provider trans ih
      exact steps.red (lt.trans_le le) ih provider (by simp [imported, supported])
    · rintro x y k mode lt ⟨route, a, trace, pv, j, out, provider⟩
      by_cases imported : route.air = 42
      · exact (import_of_provider boundary provider (by simp [imported]) setup compress
          good prior).defeq operands history mode
      have ih := earlier.mono (Nat.le_of_lt_succ lt)
      by_cases supported : route.air ∈ Equality.solved
      · exact Equality.defeq_of_rule localStore inst buses routing equalities terms guards norms
          levelEq arrays kinds provider supported ih
      by_cases converted : route.air ∈ Conversion.solved
      · exact Conversion.defeq_of_rule conversion routing localStore terms normal kinds spines
          inst levels reader provider converted ih
      exact steps.defeq (lt.trans_le le) ih provider imported supported converted

end Judgment
end VLean.K
