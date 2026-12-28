import Proof.K.Privacy.Propagation
import Proof.K.Judgment.Iota.Premises
import Proof.K.Judgment.Normal.Premises

/-! Interpretation of public slot and expression requests in a checked K
batch. The structural expression read uses the same constructors and
strict descent as the expression store's decoder. -/

set_option autoImplicit false
namespace VLean.K.Privacy
open Swirl Stores Expressions Core Core.Families
local notation "c" => Swirl.Expr.cur

/-- Only the public flag of an allocated slot needs to be interpreted in
the semantic environment. The row identity and public flag are recovered
from the actual bus request. -/
def PublicSlots (env : Environment) (slot : F → Nat) (traces : List (Option Trace)) : Prop :=
  ∀ {i : F} {trace : Trace} {j : Nat} {fields : List F},
    ReadAt traces .slot trace j i fields →
    cell (frameAt trace #[] j).cur (Source.slot.flag) = 0 →
    env.slotPrivate (slot i) = false

/-- The structural interpretation of privacy, including an fvar's type and
both the owner and target of a projection. -/
def mentionsPrivate (slotPrivate : Nat → Bool) : VLean.Expr → Bool
  | .const slot _ => slotPrivate slot
  | .fvar _ type => mentionsPrivate slotPrivate type
  | .app a b | .lam a b | .pi a b =>
    mentionsPrivate slotPrivate a || mentionsPrivate slotPrivate b
  | .letE type value body =>
    mentionsPrivate slotPrivate type || mentionsPrivate slotPrivate value ||
      mentionsPrivate slotPrivate body
  | .proj owner _ target => slotPrivate owner || mentionsPrivate slotPrivate target
  | _ => false

/-- The declarations component has an independent `Expr → Bool` field.
This is the public direction of its structural interpretation. -/
def ExprPrivacy (Γ : Context) : Prop :=
  ∀ e : VLean.Expr, mentionsPrivate Γ.1.slotPrivate e = false → Γ.2.exprPrivate e = false

theorem exprPrivacy_of_structural (Γ : Context)
    (h : Γ.2.exprPrivate = mentionsPrivate Γ.1.slotPrivate) : ExprPrivacy Γ :=
  fun e hp => (congrFun h e).trans hp

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {env : Environment}

theorem readsPublic (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (slots : PublicSlots env d.slot traces) :
    Judgment.Normal.ReadsPublic env d events := by
  intro i sent
  obtain ⟨s, trace, j, bus, found, flag⟩ := lookup batch checked (.inl rfl) sent
  cases s with
  | slot => exact slots found flag
  | expr _ => simp [Source.bus] at bus

set_option maxHeartbeats 1000000 in
/-- Every public expression request reads a term with only public slot
references. This result uses no assumptions about level or literal
payloads, whose values do not affect the privacy computation. -/
theorem publicExpr_structural (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (exprs : Expressions.checkInventory key = true)
    (slots : PublicSlots env d.slot traces) {id : F} (sent : ((128, [id, 0]), (1 : F)) ∈ events) :
    mentionsPrivate env.slotPrivate (readExpr d traces id) = false := by
  induction rank : id.val using Nat.strong_induction_on generalizing id with
  | ind n ih =>
    have child {e : F} (lt : e.val < id.val) (sent : ((128, [e, 0]), (1 : F)) ∈ events) :=
      ih e.val (rank ▸ lt) sent rfl
    obtain ⟨s, trace, j, bus, found, zero⟩ := lookup batch checked (.inr rfl) sent
    cases s with
    | slot => simp [Source.bus] at bus
    | expr arity =>
      let a := (frameAt trace #[] j).cur
      have step := batch.read_at d found
      have h := batch.checkedRow exprs found
      have p := (Source.expr arity).checkedRow batch checked found
      rw [step]
      change mentionsPrivate env.slotPrivate
        (construct d (fun e => if e.val < id.val then readExpr d traces e else .bvar 0) id a) = false
      fin_cases arity
      · have kind : (cell a 9).val = 0 := congrArg Fin.val h.kind0
        simp only [construct, kind, mentionsPrivate]
      · rcases h.kind1 with sort | nat | string
        · have kind : (cell a 9).val = 2 := congrArg Fin.val sort
          simp only [construct, kind, mentionsPrivate]
        · have kind : (cell a 9).val = 9 := congrArg Fin.val nat
          simp only [construct, kind, Primitive.Literal.expr, mentionsPrivate]
        · have kind : (cell a 9).val = 10 := congrArg Fin.val string
          simp only [construct, kind, mentionsPrivate]
      · rcases h.kind2 with fvar | const | bin
        · have kind : (cell a 9).val = 1 := congrArg Fin.val fvar
          have sent := fvar_request h p fvar zero
          have lt := (batch.childAt exprs found h (gate := c 25)
            (col := 11) (start := 30) (lo := 28) (hi := 29) (by decide)
            (requirements_subset (by decide)) (h.gate1.1 fvar)).1
          change (cell a 11).val < id.val at lt
          have hp := child lt sent
          simpa only [construct, kind, ite_eq_left lt, mentionsPrivate]
            using hp
        · have kind : (cell a 9).val = 3 := congrArg Fin.val const
          have hp := readsPublic batch checked slots (const_request h p const zero)
          simpa only [construct, kind, mentionsPrivate] using hp
        · obtain ⟨sx, sy⟩ := binary_requests batch checked h p bin zero
          have on := (h.binaryGates bin).1
          have dx := (batch.childAt exprs found h (gate := binaryGate)
            (col := 10) (start := 124) (lo := 120) (hi := 121) (by decide)
            (requirements_subset (by decide)) on).1
          have dy := (batch.childAt exprs found h (gate := binaryGate)
            (col := 11) (start := 132) (lo := 122) (hi := 123) (by decide)
            (requirements_subset (by decide)) on).1
          change (cell a 10).val < id.val at dx
          change (cell a 11).val < id.val at dy
          have hx := child dx sx
          have hy := child dy sy
          rcases bin with app | lam | pi
          · have kind : (cell a 9).val = 4 := congrArg Fin.val app
            simp only [construct, kind, ite_eq_left dx, ite_eq_left dy, mentionsPrivate, hx, hy, Bool.false_or]
          · have kind : (cell a 9).val = 5 := congrArg Fin.val lam
            simp only [construct, kind, ite_eq_left dx, ite_eq_left dy, mentionsPrivate, hx, hy, Bool.false_or]
          · have kind : (cell a 9).val = 6 := congrArg Fin.val pi
            simp only [construct, kind, ite_eq_left dx, ite_eq_left dy, mentionsPrivate, hx, hy, Bool.false_or]
      · rcases h.kind3 with letE | proj
        · have kind : (cell a 9).val = 7 := congrArg Fin.val letE
          obtain ⟨sx, sy, sz⟩ := let_requests batch checked h p letE zero
          have on := h.gate7.1 letE
          have dx := (batch.childAt exprs found h (gate := c 25)
            (col := 10) (start := 30) (lo := 26) (hi := 27) (by decide)
            (requirements_subset (by decide)) on).1
          have dy := (batch.childAt exprs found h (gate := c 25)
            (col := 11) (start := 38) (lo := 28) (hi := 29) (by decide)
            (requirements_subset (by decide)) on).1
          have dz := (batch.childAt exprs found h (gate := c 25)
            (col := 12) (start := 48) (lo := 46) (hi := 47) (by decide)
            (requirements_subset (by decide)) on).1
          change (cell a 10).val < id.val at dx
          change (cell a 11).val < id.val at dy
          change (cell a 12).val < id.val at dz
          have hx := child dx sx
          have hy := child dy sy
          have hz := child dz sz
          simp only [construct, kind, ite_eq_left dx, ite_eq_left dy, ite_eq_left dz,
            mentionsPrivate, hx, hy, hz, Bool.false_or]
        · have kind : (cell a 9).val = 8 := congrArg Fin.val proj
          obtain ⟨owner, target⟩ := proj_requests batch checked h p proj zero
          have dz := (batch.childAt exprs found h (gate := c 84)
            (col := 12) (start := 112) (lo := 110) (hi := 111) (by decide)
            (requirements_subset (by decide)) (h.gate8.1 proj)).1
          change (cell a 12).val < id.val at dz
          have hp : env.slotPrivate (d.slot (cell a 10)) = false :=
            readsPublic batch checked slots owner
          have ht := child dz target
          simp only [construct, kind, ite_eq_left dz, mentionsPrivate, hp, ht, Bool.false_or]

/-- The `publicExpr` field of `Judgment.Iota.ReadsRules`. The two semantic
premises concern the public flag of individual slots and the structural
interpretation of the context's expression observation. -/
theorem publicExpr (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (exprs : Expressions.checkInventory key = true)
    {Γ : Context} (slots : PublicSlots Γ.1 d.slot traces) (privacy : ExprPrivacy Γ)
    {e : F} (sent : ((128, [e, 0]), (1 : F)) ∈ events) :
    Γ.2.exprPrivate (readExpr d traces e) = false :=
  privacy _ (publicExpr_structural batch checked exprs slots sent)

#print axioms readsPublic
#print axioms publicExpr_structural
#print axioms publicExpr

end VLean.K.Privacy
