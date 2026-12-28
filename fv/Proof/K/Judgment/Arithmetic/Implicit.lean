import Proof.K.Judgment.Arithmetic.Operands
import Proof.K.AxiomSets.Rows

/-! The implicit primitive addresses of the natural arithmetic groups. The
constructor and Boolean cases read the declaration of an implicit primitive
through `Rule::implicit_pin` or `Rule::literal_member`: its slot record, an
AxiomSet record at the slot's axiom field, and eight polynomials that equate
the digest of that record with the signed digest of the empty set at
parameter 352 (`Rule::empty_pin_axioms` in `crates/vlean-circuit/src/rule.rs`).
The successor constant of `red-nat-succ-lit` has no AxiomSet request of its
own. That row reads the zero of the same family instead. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Arithmetic
open Swirl Core Core.Families Expressions JudgmentRouting
open LevelNorm (need natural)
open Normal (record)
open Stuck (child)
open LiteralTyping (pinned ReadsPin)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- One implicit primitive read by a member: the slot record at `slot`, the
first parameter of its address, the type and rank columns of its ConstType
premise, the rank column of the conclusion, and the ten columns after the
identifier of the AxiomSet record. -/
structure Site where
  member : LevelNorm.Member
  slot : Nat
  pin : Nat
  ty : Nat
  rank : Nat
  parent : Nat
  axioms : Nat

/-- The AxiomSet request and the empty digest polynomials of a site, as a
member of the same AIR with the same provider. -/
def Site.empty (s : Site) : LevelNorm.Member :=
  { s.member with
    zeros := AxiomSets.equalWords (c s.member.selector) (s.axioms + 2) fun i => .param (352 + 2 * i)
    reads := [need s.member.selector 34 (c (s.slot + 6) :: c s.axioms :: c (s.axioms + 1) ::
      AxiomSets.words (s.axioms + 2))]
    splits := [] }

def bleTrueSite : Site := ⟨bleTrue, 128, 624, 152, 222, 170, 212⟩
def bleFalseSite : Site := ⟨bleFalse, 128, 656, 152, 222, 170, 212⟩
def zeroSite : Site := ⟨zero, 5, 560, 47, 76, 56, 66⟩
def succSite : Site := ⟨succ, 5, 592, 74, 113, 83, 103⟩
/-- The implicit `Nat.zero` of `red-nat-succ-lit`. -/
def succLitSite : Site := ⟨succLit, 74, 560, 77, 170, 125, 160⟩
def beqTrueSite : Site := ⟨beqTrue, 126, 624, 150, 220, 168, 210⟩
def beqLessSite : Site := ⟨beqLess, 135, 656, 159, 229, 177, 219⟩
def beqGreaterSite : Site := ⟨beqGreater, 135, 656, 159, 229, 177, 219⟩

/-- Every implicit primitive of AIRs 221 and 222. AIR 223 reads none. -/
def sites : List Site :=
  [bleTrueSite, bleFalseSite, zeroSite, succSite, succLitSite, beqTrueSite, beqLessSite,
    beqGreaterSite]

/-- Every site has its AxiomSet request and its empty digest polynomials. -/
def checkImplicit (key : OracleCircuit) : Bool :=
  sites.all fun s => (key.circuit.airs[s.member.air]?).any s.empty.matches

/-- The columns of a site are those that its member already names. -/
structure Site.Listed (s : Site) : Prop where
  member : s.member ∈ members
  message : s.member.message[2]? = some (c s.parent)
  record : record s.member.selector 7 s.slot 24 ∈ s.member.reads
  address : need s.member.selector 28 (c s.slot :: pinned s.pin) ∈ s.member.reads
  premise : need s.member.selector 24 [c s.slot, k 0, c s.ty, c s.rank] ∈ s.member.reads
  own : natural s.member.selector s.parent ∈ s.member.splits
  descent : child (c s.member.selector) s.parent s.rank ∈ s.member.splits

theorem sites_listed : ∀ s ∈ sites, s.Listed := by
  intro s mem
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp [members, comparison, difference, bleTrueSite, bleFalseSite, zeroSite, succSite,
      succLitSite, beqTrueSite, beqLessSite, beqGreaterSite], by decide, by decide, by decide,
      by decide, by decide, by decide⟩

/-- The route selects the member of the site. -/
structure Site.At (s : Site) (route : Route) : Prop where
  air : route.air = s.member.air
  gate : route.gate = .grouped s.member.selector
  message : route.message = s.member.message

/-- The implicit addresses that the rows of a route may observe: the one
that a site reads, and the successor when the site reads the zero. -/
def Used (route : Route) (start : Nat) : Prop :=
  ∃ s ∈ sites, s.At route ∧ (s.pin = start ∨ s.pin = 560 ∧ start = 592)

/-- The address reads of the implicit primitives at the parameters in use. -/
structure ImplicitPins (params : Array F) (d : Decoders) (env : Environment) (events : List Event)
    (use : Nat → Prop) : Prop where
  zero : use 560 → ReadsPin params d events env 560 fun slot => env.natCtorAddress slot = some false
  succ : use 592 → ReadsPin params d events env 592 fun slot => env.natCtorAddress slot = some true
  boolTrue : use 624 →
    ReadsPin params d events env 624 fun slot => env.boolCtorAddress slot = some true
  boolFalse : use 656 →
    ReadsPin params d events env 656 fun slot => env.boolCtorAddress slot = some false

theorem Reads.implicit {params : Array F} {d : Decoders} {env : Environment}
    {traces : List (Option Trace)} {events : List Event}
    (reads : Reads params d env traces events) (use : Nat → Prop) :
    ImplicitPins params d env events use :=
  ⟨fun _ => reads.ctors.zero, fun _ => reads.ctors.succ, fun _ => reads.boolTrue,
    fun _ => reads.boolFalse⟩

end VLean.K.Judgment.Arithmetic
