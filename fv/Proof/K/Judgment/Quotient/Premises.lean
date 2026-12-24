import Proof.K.Judgment.Quotient.Rows

/-! The declaration and recursive judgment requests of AIR 211. The
declaration observations are about slots at the unit requests of this batch. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Quotient
open Swirl Core Core.Families Expressions
open LevelNorm (on natural need)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- Interpret the three setup address requests at declarations with a
published ConstType fact. The fixed slot tags are read separately. -/
structure ReadsPins (params : Array F) (d : Decoders) (env : Environment)
    (events : List Event) : Prop where
  constructorPin : LiteralTyping.ReadsPin params d events env mkPin (fun i => env.quotAddress i = some .mk)
  lift : LiteralTyping.ReadsPin params d events env liftPin (fun i => env.quotAddress i = some .lift)
  ind : LiteralTyping.ReadsPin params d events env indPin (fun i => env.quotAddress i = some .ind)

/-- Use the same unit address observation as literal typing. The pins
are only needed when the corresponding declaration has published a type. -/
theorem ReadsPins.of_reference {params : Array F} {d : Decoders} {events : List Event}
    {env : Environment} {refs : References}
    (slot : ∀ {id : F} {address : J0.Digest}, ((28, id :: address), (1 : F)) ∈ events →
      refs.slot address = d.slot id)
    (mk : LiteralTyping.PublishedPin params refs env mkPin
      (fun i => env.quotAddress i = some .mk))
    (lift : LiteralTyping.PublishedPin params refs env liftPin
      (fun i => env.quotAddress i = some .lift))
    (ind : LiteralTyping.PublishedPin params refs env indPin
      (fun i => env.quotAddress i = some .ind)) : ReadsPins params d env events :=
  ⟨LiteralTyping.ReadsPin.of_reference slot mk, LiteralTyping.ReadsPin.of_reference slot lift,
    LiteralTyping.ReadsPin.of_reference slot ind⟩

/-- The published quotient constructor has the corresponding slot kind. -/
def ReadsMkKind (env : Environment) : Prop :=
  ∀ i, env.quotAddress i = some .mk → env.kind i = .quotMkSlot

structure Pins (params : Array F) (refs : References) (env : Environment) : Prop where
  mkAddr : LiteralTyping.PublishedPin params refs env mkPin fun i => env.quotAddress i = some .mk
  lift : LiteralTyping.PublishedPin params refs env liftPin fun i => env.quotAddress i = some .lift
  ind : LiteralTyping.PublishedPin params refs env indPin fun i => env.quotAddress i = some .ind

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {lift : Bool}
local notation "v" => cell r.cur

theorem optional_request (h : Normal.Active params events (member lift) r) (site : OptionalRead)
    {bus : Nat} {mode : List Swirl.Expr}
    (zeros : ∀ e ∈ site.zeros (columns lift).selector, e ∈ (member lift).zeros)
    (req : site.request (columns lift).selector bus mode ∈ (member lift).reads)
    (different : v site.input ≠ v site.output) :
    total params r site.gate = 1 ∧
      ((bus, [v site.input, v site.output] ++ mode.map (total params r) ++ [v site.rank]),
        (1 : F)) ∈ events := by
  have nz : total params r site.difference ≠ 0 := by
    intro z
    apply different
    unfold OptionalRead.difference at z
    split at z <;> simp only [total] at z <;> grind
  have indicator := h.test (value := site.difference) (bit := site.bit) (inverse := site.bit+1)
    (fun e mem => zeros e (List.mem_append_left _ mem))
  rw [ite_eq_right nz] at indicator
  have gate := h.poly (e := Stuck.complement site.bit -ₑ site.gate)
    (zeros _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have live : total params r site.gate = 1 := by
    simp only [Stuck.complement, total, indicator, Fin.zero_mul, Fin.add_zero] at gate
    grind
  refine ⟨live, ?_⟩
  simpa only [OptionalRead.request, List.map_append, List.map_cons, List.map_nil, total]
    using Stuck.gated_request h req live

theorem gated_smaller (h : Normal.Active params events (member lift) r)
    {gate : Swirl.Expr} {child : Nat}
    (mem : Stuck.child (c (columns lift).selector *ₑ gate) (columns lift).rank child ∈ (member lift).splits)
    (enabled : total params r gate = 1) (bound : (v child).val < 2 ^ 28) :
    (v child).val < (v (columns lift).rank).val :=
  Stuck.smaller h (by cases lift <;> decide) mem
    (by simp only [total, show v (columns lift).selector = 1 from h.live, enabled, Fin.one_mul]) bound

theorem optional_defeq (h : Normal.Active params events (member lift) r)
    (routing : Judgment.Routing key params pvs traces events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (v (columns lift).rank).val)
    (site : OptionalRead) (eager : Bool)
    (zeros : ∀ e ∈ site.zeros (columns lift).selector, e ∈ (member lift).zeros)
    (req : site.request (columns lift).selector 21 [k (if eager then 1 else 0)] ∈ (member lift).reads)
    (split : site.split (columns lift).selector (columns lift).rank ∈ (member lift).splits)
    (different : readExpr d traces (v site.input) ≠ readExpr d traces (v site.output)) :
    DefEq Γ.1 Γ.2 (readExpr d traces (v site.input)) (readExpr d traces (v site.output)) eager := by
  have ⟨enabled, sent⟩ := optional_request h site zeros req
    (fun same => different (congrArg (readExpr d traces) same))
  simp only [List.map_cons, List.map_nil, total, List.cons_append, List.nil_append] at sent
  obtain ⟨bound, provider⟩ := routing.ranked (bus := 21)
    (pre := [v site.input, v site.output, if eager then 1 else 0]) (by decide) sent
  exact ih.defeq (gated_smaller h split enabled bound) provider

theorem major_reduces (h : Normal.Active params events (member lift) r)
    (routing : Judgment.Routing key params pvs traces events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (v (columns lift).rank).val) :
    Reduces Γ (readExpr d traces (v (columns lift).major.input)) (readExpr d traces (v (columns lift).major.output)) := by
  by_cases same : v (columns lift).major.input = v (columns lift).major.output
  · exact .inl (congrArg (readExpr d traces) same)
  · obtain ⟨active, sent⟩ := optional_request h (columns lift).major
      (fun e mem => by
        cases lift <;> simp only [member, List.mem_append] <;> tauto)
      (by cases lift <;> decide :
        (columns lift).major.request (columns lift).selector 20 [] ∈ (member lift).reads) same
    obtain ⟨bound, provider⟩ := routing.ranked (bus := 20)
      (pre := [v (columns lift).major.input, v (columns lift).major.output]) (by decide) sent
    exact .inr (ih.red (gated_smaller h (by cases lift <;> decide :
      (columns lift).major.split (columns lift).selector (columns lift).rank ∈ (member lift).splits) active bound) provider)

theorem HeadSite.declaration {name : QuotPin} (site : HeadSite) (h : Normal.Active params events (member lift) r)
    (store : Application.Store key params pvs heights traces events d)
    (ranks : Constants.checkDeclarationRanks key = true)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (v (columns lift).rank).val)
    (types : LiteralTyping.ReadsSlotType Γ.1 d traces events)
    (pin : LiteralTyping.ReadsPin params d events Γ.1 site.pin
      (fun i => Γ.1.quotAddress i = some name))
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (v (columns lift).rank).val)
    (slotMem : Normal.record (columns lift).selector 7 site.slot 24 ∈ (member lift).reads)
    (typeMem : site.typeRequest (columns lift).selector ∈ (member lift).reads)
    (addrMem : site.address (columns lift).selector ∈ (member lift).reads)
    (splitMem : Stuck.child (c (columns lift).selector) (columns lift).rank site.rank ∈ (member lift).splits) :
    Γ.1.quotAddress (d.slot (v site.slot)) = some name ∧
    Γ.1.constType (d.slot (v site.slot)) site.arity.val (Γ.1.slotType (d.slot (v site.slot)))
      (v site.rank).val := by
  have slot : ((7, v site.slot :: v (site.slot+1) :: v (site.slot+2) :: v (site.slot+3) ::
      L.cols r.cur (site.slot+4) 20), (1 : F)) ∈ events := h.record slotMem
  obtain ⟨_, _, found⟩ := LiteralTyping.slotRow store.batch slot
  have sent : ((24, [v site.slot, site.arity, v (site.slot+3), v site.rank]), (1 : F)) ∈ events :=
    h.request typeMem
  obtain ⟨bound, provider⟩ := Constants.declaration_rank store.batch ranks sent
  have lt := Stuck.smaller h (by cases lift <;> decide) splitMem h.live bound
  have declared := decl sent found provider lt
    ⟨fun lower => ih.check (lower.trans lt), fun lower => ih.infer (lower.trans lt),
      fun lower => ih.red (lower.trans lt), fun lower => ih.defeq (lower.trans lt)⟩
  have addr : ((28, v site.slot :: ExportCore.paramDigest params site.pin), (1 : F)) ∈ events := by
    simpa only [HeadSite.address, List.map_cons, List.map_map, Function.comp_def, total,
      LiteralTyping.pinned, ExportCore.paramDigest] using h.request addrMem
  exact ⟨pin.read addr declared, (types slot declared).symm ▸ declared⟩

end VLean.K.Judgment.Quotient
