import Proof.K.Judgment.Quotient.Apps
import Proof.K.Judgment.LiteralTyping.Reads
import Proof.K.Judgment.Stuck.Premises
import Proof.K.Arrays.Equality
import Proof.K.Arrays.Get
import Proof.K.Levels.Predicates

/-! The two Red members of AIR 211 in the exported key. These are selectors
4 (Quot.lift) and 5 (Quot.ind) from `rule/quotient.rs`. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Quotient
open Swirl Core Expressions JudgmentRouting
open LevelNorm (Member Split eq need natural on)
open Normal (record tagTests)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def mkPin : Nat := 1424
def liftPin : Nat := 1456
def indPin : Nat := 1488

structure HeadSite where
  head : Nat
  slot : Nat
  pin : Nat
  tag : F
  arity : F
  rank : Nat

def HeadSite.address (s : HeadSite) (sel : Nat) : Interaction :=
  need sel 28 (c s.slot :: LiteralTyping.pinned s.pin)

def HeadSite.typeRequest (s : HeadSite) (sel : Nat) : Interaction :=
  need sel 24 [c s.slot, k s.arity, c (s.slot+3), c s.rank]

structure OptionalRead where
  input : Nat
  output : Nat
  bit : Nat
  outputFirst : Bool

def OptionalRead.difference (s : OptionalRead) : Swirl.Expr :=
  if s.outputFirst then c s.output *ₑ k (-1) +ₑ c s.input
  else c s.input +ₑ c s.output *ₑ k (-1)

def OptionalRead.gate (s : OptionalRead) : Swirl.Expr := c (s.bit+2)
def OptionalRead.rank (s : OptionalRead) : Nat := s.bit+3

def OptionalRead.zeros (s : OptionalRead) (sel : Nat) : List Swirl.Expr :=
  tagTests sel s.difference s.bit (s.bit+1) ++
    [on sel (Stuck.complement s.bit -ₑ s.gate)]

def OptionalRead.request (s : OptionalRead) (sel bus : Nat) (mode : List Swirl.Expr) : Interaction :=
  Stuck.gated sel s.gate bus ([c s.input, c s.output] ++ mode ++ [c s.rank])

def OptionalRead.split (s : OptionalRead) (sel parent : Nat) : Split :=
  Stuck.child (c sel *ₑ s.gate) parent s.rank

structure Columns where
  selector : Nat
  mult : Nat
  left : Nat
  right : Nat
  rank : Nat
  elim : HeadSite
  ctor : HeadSite
  first : Nat
  ctorLevels : Nat
  prefixArgs : Nat
  through : Nat
  tail : Nat
  ctorArgs : Nat
  prefixLength : F
  fn : Nat
  app : Nat
  representative : Nat
  levels : OptionalRead
  carrier : OptionalRead
  relation : OptionalRead
  major : OptionalRead

def columns (lift : Bool) : Columns :=
  if lift then
    { selector := 4
      mult := 301
      left := 87
      right := 96
      rank := 234
      elim := ⟨129, 26, liftPin, 9, 2, 244⟩
      ctor := ⟨69, 138, mkPin, 8, 1, 247⟩
      first := 105
      ctorLevels := 219
      prefixArgs := 180
      through := 212
      tail := 205
      ctorArgs := 62
      prefixLength := 5
      fn := 111
      app := 120
      representative := 225
      levels := ⟨105, 219, 261, false⟩
      carrier := ⟨10, 53, 267, false⟩
      relation := ⟨187, 78, 273, true⟩
      major := ⟨162, 171, 279, false⟩ }
  else
    { selector := 5
      mult := 302
      left := 84
      right := 93
      rank := 222
      elim := ⟨126, 26, indPin, 10, 1, 227⟩
      ctor := ⟨66, 135, mkPin, 8, 1, 230⟩
      first := 102
      ctorLevels := 207
      prefixArgs := 177
      through := 200
      tail := 193
      ctorArgs := 59
      prefixLength := 4
      fn := 108
      app := 117
      representative := 213
      levels := ⟨102, 207, 233, false⟩
      carrier := ⟨10, 50, 239, false⟩
      relation := ⟨184, 75, 245, true⟩
      major := ⟨159, 168, 251, false⟩ }

def repType : OptionalRead := ⟨196, 10, 255, true⟩

def member (lift : Bool) : Member :=
  let s := columns lift
  let sel := s.selector
  { air := 211
    selector := sel
    mult := s.mult
    bus := 20
    message := [c s.left, c s.right, c s.rank]
    zeros := [
      on sel (c (s.left+5)), on sel (c (s.right+5)),
      eq sel (s.elim.head+1) (k 3), eq sel (s.elim.head+2) (c s.elim.slot),
      eq sel (s.elim.slot+1) (k s.elim.tag),
      eq sel (s.ctor.head+1) (k 3), eq sel (s.ctor.head+2) (c s.ctor.slot),
      eq sel (s.ctor.head+3) (c s.ctorLevels), eq sel (s.ctor.slot+1) (k s.ctor.tag),
      eq sel (s.first+4) (k 1), eq sel (s.prefixArgs+4) (k s.prefixLength),
      eq sel (s.through+1) (k 1), eq sel (s.through+2) (c s.prefixArgs),
      eq sel (s.through+3) (c s.major.input), eq sel (s.ctorArgs+4) (k 3),
      eq sel (s.app+1) (k 4), eq sel (s.app+2) (c s.fn),
      eq sel (s.app+3) (c s.representative)] ++
      s.levels.zeros sel ++ s.carrier.zeros sel ++ s.relation.zeros sel ++ s.major.zeros sel ++
      (if lift then [
        eq sel 239 (k 1), eq sel 240 (c 105), Stuck.boolPoly sel 50,
        eq sel 50 (c 250), on sel (Stuck.complement 50 -ₑ c 251)] ++ repType.zeros sel
      else [eq sel (s.elim.head+3) (c s.first)])
    reads := [
      record sel 3 s.left 9, record sel 3 s.right 9, record sel 3 s.elim.head 9,
      record sel 3 s.ctor.head 9, record sel 3 s.app 9,
      record sel 7 s.elim.slot 24, record sel 7 s.ctor.slot 24,
      s.elim.address sel, s.ctor.address sel, s.elim.typeRequest sel, s.ctor.typeRequest sel,
      record sel 6 s.first 6, record sel 5 s.prefixArgs 7,
      record sel 5 s.ctorArgs 7, record sel 5 s.through 7,
      need sel 15 [c s.left, c s.elim.head, c 19],
      need sel 15 [c s.major.output, c s.ctor.head, c s.ctorArgs],
      need sel 60 [c s.through, c s.tail, c 19],
      need sel 8 [c s.prefixArgs, k 0, c s.carrier.input],
      need sel 8 [c s.ctorArgs, k 0, c s.carrier.output],
      need sel 8 [c s.prefixArgs, k 1, c s.relation.input],
      need sel 8 [c s.ctorArgs, k 1, c s.relation.output],
      need sel 8 [c s.prefixArgs, k 3, c s.fn],
      need sel 8 [c s.ctorArgs, k 2, c s.representative],
      need sel 61 [c s.app, c s.tail, c s.right],
      s.levels.request sel 23 [], s.carrier.request sel 21 [k 1],
      s.relation.request sel 21 [k 1], s.major.request sel 20 []] ++
      (if lift then [need sel 6 [c 132, c 239, c 240, c 241, c 242, c 243],
        Stuck.gated sel (c 251) 17 [c 108], Stuck.gated sel (c 250) 18 [c 225, c 196, c 252],
        repType.request sel 21 [k 0]]
      else [])
    splits := [natural sel s.rank, Stuck.child (c sel) s.rank s.elim.rank,
      Stuck.child (c sel) s.rank s.ctor.rank, s.carrier.split sel s.rank,
      s.relation.split sel s.rank, s.major.split sel s.rank] ++
      (if lift then [Stuck.child (c sel *ₑ c 250) s.rank 252, repType.split sel s.rank]
      else []) }

def checkRows (key : OracleCircuit) : Bool :=
  (key.circuit.airs[211]?).any fun a => (member true).matches a && (member false).matches a

#guard Generated.candidateCircuit.any checkRows
#guard Generated.candidateCircuit.any checkApps

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {traces : List (Option Trace)} {events : List Event}

theorem active_of_provider (routing : Judgment.Routing key params pvs traces events)
    (inventory : checkRows key = true)
    {route : Route} {a : Air} {trace : Trace} {pv : Array F}
    {j : Nat} {out : List Event} {x y rank : F}
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x,y,rank])
    (selected : route.air = 211) :
    let r := frameAt trace pv j
    ∃ lift : Bool, Normal.Active params events (member lift) r ∧
      cell r.cur (columns lift).left = x ∧ cell r.cur (columns lift).right = y ∧
      cell r.cur (columns lift).rank = rank := by
  have airAt := provider.airAt
  rw [selected] at airAt
  simp only [checkRows, airAt, Option.any_some, Bool.and_eq_true] at inventory
  have listed : route ∈ routes.filter (fun t => t.air == 211) :=
    List.mem_filter.mpr ⟨provider.listed, beq_iff_eq.mpr selected⟩
  change route ∈ [_, _] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  have activate (lift : Bool) (matched : (member lift).matches a = true)
      (live : cell (frameAt trace pv j).cur (member lift).selector = 1)
      (message : route.message = (member lift).message) :
      let r := frameAt trace pv j
      Normal.Active params events (member lift) r ∧
        cell r.cur (columns lift).left = x ∧ cell r.cur (columns lift).right = y ∧
        cell r.cur (columns lift).rank = rank := by
    obtain ⟨_, _, _, received⟩ := provider.received
    have values := congrArg (fun e : Event => e.1.2) received
    simp only [emit, Route.provider, message, member, List.map_cons, List.map_nil, total,
      List.cons.injEq, and_true] at values
    exact And.intro (show Normal.Active params events (member lift) (frameAt trace pv j) from
      ⟨live, fun mem => L.row_zero provider.accepted ((member lift).zero_mem matched mem),
        fun mem => provider.included _ (L.row_emit provider.accepted ((member lift).read_mem matched mem)),
        fun mem gate => (Range.split_of_row routing.range provider.accepted provider.included
          ((member lift).split_mem matched mem) gate).2⟩) values
  rcases listed with rfl | rfl
  · exact ⟨true, activate true inventory.1 provider.live rfl⟩
  · exact ⟨false, activate false inventory.2 provider.live rfl⟩

end VLean.K.Judgment.Quotient
