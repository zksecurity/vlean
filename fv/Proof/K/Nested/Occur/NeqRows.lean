import Proof.K.Nested.Occur.NeqInventory
import Proof.K.Nested.Occur.Rows
import Proof.K.Nested.Levels

set_option autoImplicit false
namespace VLean.K.Nested.Occur
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active)
open CoreSoundness (Names level term)
open LevelNorm (Member eq on)
open Shift (readTerm)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- Literal digests are computed from the decoded literal at actual unit
ExprHash requests. The premise states functional agreement with a digest
function on literal payloads. -/
def LiteralHashReads (events : List Event) (read : F → ConLeche.Expr)
    (literalDigest : ConLeche.Literal → List F) : Prop :=
  ∀ {e : F} {words : List F} {l : ConLeche.Literal},
    ((29, e :: words), (1 : F)) ∈ events → read e = .lit l → words = literalDigest l

/-- The decoders' universe fields agree with the checked level store at
the pairs actually requested by structural inequality providers. -/
structure LevelNeqReads (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop where
  level : ∀ {a b : F}, ((217, [a, b]), (1 : F)) ∈ events →
    d.readLevel a = Levels.read traces a ∧ d.readLevel b = Levels.read traces b
  array : ∀ {a b : F}, ((218, [a, b]), (1 : F)) ∈ events →
    d.readLevels a = Arrays.readLevels traces a ∧ d.readLevels b = Arrays.readLevels traces b

theorem LevelNeqReads.production (d : Decoders) (traces : List (Option Trace)) (events : List Event) :
    LevelNeqReads { d with readLevel := Levels.read traces, readLevels := Arrays.readLevels traces } traces events :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

theorem LiteralHashReads.satisfiable :
    ∃ (events : List Event) (read : F → ConLeche.Expr) (digest : ConLeche.Literal → List F),
      ((29, 1 :: List.replicate 8 0), (1 : F)) ∈ events ∧
      ((29, 2 :: List.replicate 8 1), (1 : F)) ∈ events ∧
      LiteralHashReads events read digest := by
  refine ⟨[((29, 1 :: List.replicate 8 0), 1), ((29, 2 :: List.replicate 8 1), 1)],
    fun e => .lit (if e = 1 then .natVal 1 else .natVal 2),
    fun l => if l = .natVal 1 then List.replicate 8 0 else List.replicate 8 1,
    by decide, by decide, ?_⟩
  intro e words l sent value
  simp only [List.mem_cons, Prod.mk.injEq, List.cons.injEq, List.not_mem_nil, or_false] at sent
  rcases sent with ⟨⟨_, rfl, rfl⟩, _⟩ | ⟨⟨_, rfl, rfl⟩, _⟩
  · have eq : (.natVal 1 : ConLeche.Literal) = l := ConLeche.Expr.lit.inj (by simpa using value)
    subst l
    rfl
  · have eq : (.natVal 2 : ConLeche.Literal) = l := ConLeche.Expr.lit.inj (by simpa using value)
    subst l
    rfl

theorem level_injective (names : Names) (inj : Function.Injective names.levelParam) :
    Function.Injective (level names) := by
  intro x
  induction x with
  | zero => intro y h; cases y <;> simp_all [level]
  | param n =>
    intro y h
    cases y <;> simp_all [level]
    exact inj h
  | succ x ih =>
    intro y h
    cases y with
    | succ y => exact congrArg VLean.Level.succ (ih (ConLeche.Level.succ.inj h))
    | _ => cases h
  | max a b ihA ihB =>
    intro y h
    cases y with
    | max =>
      obtain ⟨ha, hb⟩ := ConLeche.Level.max.inj h
      rw [ihA ha, ihB hb]
    | _ => cases h
  | imax a b ihA ihB =>
    intro y h
    cases y with
    | imax =>
      obtain ⟨ha, hb⟩ := ConLeche.Level.imax.inj h
      rw [ihA ha, ihB hb]
    | _ => cases h

theorem levels_injective (names : Names) (inj : Function.Injective names.levelParam) :
    Function.Injective (List.map (level names)) := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys <;> simp_all
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨head, tail⟩ := List.cons.inj h
      rw [level_injective names inj head, ih tail]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {m : Member}

theorem different_of_live (live : Active params events m r) {x y flag : Nat}
    (mem : ∀ z ∈ differ m.selector x y flag, z ∈ m.zeros) : cell r.cur x ≠ cell r.cur y := by
  intro same
  have test := live.test (value := difference x y) (bit := flag) (inverse := flag+1)
    (fun z hz => mem z (by simp [differ, hz]))
  have zero := live.poly (e := c flag) (mem _ (by simp [differ]))
  have diff : total params r (difference x y) = 0 := by simp only [difference, total, same]; grind
  rw [ite_eq_left diff] at test
  exact (by decide : (1 : F) ≠ 0) (test.symm.trans zero)

private theorem gatedZero (live : Active params events m r) {priorGate : Nat} {e : Swirl.Expr}
    (listed : (c m.selector *ₑ c priorGate) *ₑ e ∈ m.zeros) (active : cell r.cur priorGate = 1) :
    total params r e = 0 := by
  simpa only [total, live.live, active, Fin.one_mul] using live.zero listed

theorem different_digest_of_live {sel : Nat} {tag : F}
    (live : Active params events (neqDigest sel tag) r) :
    L.cols r.cur 133 8 ≠ L.cols r.cur 141 8 := by
  intro same
  have limbs (i : Nat) (lt : i < 8) : cell r.cur (133+i) = cell r.cur (141+i) := by
    have eq := congrArg (fun xs : List F => xs[i]?) same
    simpa [L.cols, List.getElem?_map, List.getElem?_range' lt] using eq
  have test := live.test (value := difference 133 141) (bit := 149) (inverse := 150)
    (by intro z hz; simp only [neqDigest, neqTag, neqPair, member, List.mem_cons,
      List.mem_append] at hz ⊢; tauto)
  have diff : total params r (difference 133 141) = 0 := by
    simp only [difference, total, limbs 0 (by decide)]; grind
  have first := live.column (col := 149) (rhs := c 151) (by simp [neqDigest, neqTag, neqPair, member])
  rw [ite_eq_left diff] at test
  have priorGate (i : Nat) (bound : i ≤ 7) : cell r.cur (151 + 3*i) = 1 := by
    induction i with
    | zero => exact first.symm.trans test
    | succ i ih =>
      have lt : i < 7 := by omega
      have on := ih (by omega)
      have inStep (z : Swirl.Expr) (hz : z ∈ digestStep sel i) : z ∈ (neqDigest sel tag).zeros := by
        have chosen : z ∈ (List.range 7).flatMap (digestStep sel) :=
          List.mem_flatMap.mpr ⟨i, List.mem_range.mpr lt, hz⟩
        simpa only [neqDigest, neqTag, neqPair, member] using
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ chosen)))
      let p := 151 + 3*i
      let f := p + 1
      let t := 289 + 2*i
      have scaled := live.poly (e := difference (134+i) (142+i) *ₑ c (f+1) -ₑ c t)
        (inStep _ (by simp [digestStep, p, f, t, neqDigest, neqTag, neqPair, member]))
      have inverse := gatedZero live (priorGate := p) (e := c t -ₑ (k 1 +ₑ c f *ₑ k (-1)))
        (inStep _ (by simp [digestStep, p, f, t, neqDigest, neqTag, neqPair, member])) on
      have product := live.poly (e := c p *ₑ c f -ₑ c (p+3))
        (inStep _ (by simp [digestStep, p, f, neqDigest, neqTag, neqPair, member]))
      have dx : total params r (difference (134+i) (142+i)) = 0 := by
        have eq := limbs (1+i) (by omega)
        simp only [difference, total]
        rw [show 134+i = 133+(1+i) by omega, show 142+i = 141+(1+i) by omega, eq]
        grind
      rw [show total params r (difference (134+i) (142+i) *ₑ c (f+1) -ₑ c t) =
        total params r (difference (134+i) (142+i)) * cell r.cur (f+1) - cell r.cur t from rfl, dx] at scaled
      simp only [total] at inverse product
      change cell r.cur p = 1 at on
      have next : cell r.cur (p+3) = 1 := by grind
      simpa only [p, Nat.mul_succ, Nat.add_assoc] using next
  have zero := live.poly (e := c 172) (by simp [neqDigest, neqTag, neqPair, member])
  exact (by decide : (1 : F) ≠ 0) ((priorGate 7 (by decide)).symm.trans zero)

def syntaxTag : ConLeche.Expr → F
  | .bvar _ => 0
  | .fvar .. => 1
  | .sort _ => 2
  | .const .. => 3
  | .app .. => 4
  | .lam .. => 5
  | .forallE .. => 6
  | .letE .. => 7
  | .proj .. => 8
  | .lit (.natVal _) => 9
  | .lit (.strVal _) => 10

theorem syntaxTag_of_live (store : Store key params pvs heights traces events d)
    (names : Names) (live : Active params events m r) {start : Nat}
    (mem : Apps.exprRecord m.selector start ∈ m.reads) :
    syntaxTag (readTerm names d traces (cell r.cur start)) = cell r.cur (start+1) := by
  have request := (live.expr (start := start) mem).fields
  obtain ⟨arity, _, _, found⟩ := store.batch.lookupExpr request
  have fields := fields_eq found
  simp only [List.cons.injEq, and_true] at fields
  have checked := store.batch.checkedRow store.expressions found
  have valid : cell r.cur (start+1) = 0 ∨ cell r.cur (start+1) = 1 ∨
      cell r.cur (start+1) = 2 ∨ cell r.cur (start+1) = 3 ∨ cell r.cur (start+1) = 4 ∨
      cell r.cur (start+1) = 5 ∨ cell r.cur (start+1) = 6 ∨ cell r.cur (start+1) = 7 ∨
      cell r.cur (start+1) = 8 ∨ cell r.cur (start+1) = 9 ∨ cell r.cur (start+1) = 10 := by
    rw [fields.1]
    fin_cases arity
    · exact .inl checked.kind0
    · rcases checked.kind1 with h | h | h <;> simp [h]
    · rcases checked.kind2 with h | h | h | h | h <;> simp [h]
    · rcases checked.kind3 with h | h <;> simp [h]
  obtain ⟨row, src, ht, _, _, _⟩ := Apps.expr_at store live mem
  rcases valid with h | h | h | h | h | h | h | h | h | h | h <;>
    simp [readTerm, src, construct, ht, h, Core.Primitive.Literal.expr, term, syntaxTag]

end VLean.K.Nested.Occur
