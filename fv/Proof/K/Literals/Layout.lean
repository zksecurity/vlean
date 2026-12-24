import Proof.K.ClosedExpr.Literal

/-! Exact checks for the literal header, chunk and digit sites in AIRs 86 and 87. -/

set_option autoImplicit false
namespace VLean.K.Literals
open Swirl
open Expressions (Requirement)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

inductive Site where
  | header | chunk
  deriving DecidableEq

def Site.air : Site → Nat
  | .header => 86
  | .chunk => 87

def sites : List Site := [.header, .chunk]

def Site.width : Site → Nat
  | .header => 6
  | .chunk => 8

def Site.digitCol (s : Site) (i : Nat) : Nat :=
  (if s = .header then 49 else 31) + 27 * i

def minus (left right : Swirl.Expr) : Swirl.Expr := left +ₑ right *ₑ k (-1)

def live : Swirl.Expr := c 0

def Site.position (s : Site) (i : Nat) : Swirl.Expr :=
  if s = .header then k (Swirl.ofNat i)
  else if i = 0 then c 14 else k (Swirl.ofNat i) +ₑ c 14

def Site.before (s : Site) (i : Nat) : Swirl.Expr :=
  let leading := k (-Swirl.ofNat (i + 1)) +ₑ c 3
  if s = .header then leading else minus leading (c 14)

def Site.after (s : Site) (i : Nat) : Swirl.Expr :=
  if s = .header then
    if i = 0 then c 3 *ₑ k (-1) else minus (k (Swirl.ofNat i)) (c 3)
  else minus (s.position i) (c 3)

def Site.digitProvider (s : Site) (natural : Bool) (i : Nat) : Interaction :=
  let d := s.digitCol i
  ⟨if natural then 95 else 115, [c 1, s.position i, c d],
    .neg (c (d + if natural then 26 else 25)), 0⟩

def rowCols (start : Nat) : List Swirl.Expr := (List.range' start 8).map c

def Site.digitExprs (s : Site) : List Swirl.Expr :=
  (List.range s.width).map (fun i => c (s.digitCol i))

def request (bus : Nat) (msg : List Swirl.Expr) (gate : Swirl.Expr) : Interaction :=
  ⟨bus, msg, gate, 1⟩

def exprRequest : Interaction := request 3 ((List.range' 1 9).map c) live

def commitRequest : Interaction := request 92 (c 1 :: rowCols 217) live

def Site.chunkRequest : Site → Interaction
  | .header => request 93 ([c 1, c 3] ++ rowCols 225 ++ rowCols 217) (c 212)
  | .chunk => request 93 ([c 1, c 14] ++ rowCols 250 ++ rowCols 258) (minus live (c 249))

def chunkProvider : Interaction :=
  request 93 ([c 1, c 15] ++ rowCols 250 ++ rowCols 266) (.neg live)

def Site.compressRequest : Site → Interaction
  | .header => request 2 (List.replicate 8 (k 0) ++ [k 24 +ₑ c 12, c 3] ++
    Site.header.digitExprs ++ rowCols 225) live
  | .chunk => request 2 (rowCols 258 ++ Site.chunk.digitExprs ++
    (List.range 8).map (fun i => minus (c (274 + i)) (c (258 + i)))) live

def digestEq (gate : Swirl.Expr) (x y : Nat) : List Requirement :=
  (List.range 8).map (fun i => .zero (gate *ₑ (c (x + i) -ₑ c (y + i))))

def columnBit (col : Nat) : Requirement :=
  .zero (c col *ₑ (k (-1) +ₑ c col))

def Site.digitRequirements (s : Site) (i : Nat) : List Requirement :=
  let d := s.digitCol i
  let used := c (d + 2)
  let pad := minus live used
  let nat := c (d + 9)
  let scalar := minus used nat
  let high := c (d + 15)
  let lastGate := c (d + 22)
  [columnBit (d + 2), .zero ((live *ₑ c (d + 1)) -ₑ used),
    .split used (s.before i) (d + 3) (d + 4),
    .split pad (s.after i) (d + 5) (d + 6),
    .zero (pad *ₑ c d),
    .split used (c d) (d + 7) (d + 8),
    .zero ((used *ₑ c 10) -ₑ nat),
    .split nat (minus (k 16777215) (c d)) (d + 10) (d + 11),
    .split scalar (minus (k 1114111) (c d)) (d + 12) (d + 13),
    .zero ((scalar *ₑ c (d + 14)) -ₑ high),
    columnBit (d + 15),
    .split (minus scalar high) (minus (k 55295) (c d)) (d + 16) (d + 17),
    .split high (k (-57344) +ₑ c d) (d + 18) (d + 19)] ++
    Expressions.zeroTest nat (s.before i) (d + 20) (d + 21) ++
    [.zero ((nat *ₑ c (d + 20)) -ₑ lastGate)] ++
    Expressions.zeroTest lastGate (c d) (d + 23) (d + 24) ++
    [.zero (lastGate *ₑ c (d + 23)),
      .zero ((minus (k 1) used +ₑ nat) *ₑ c (d + 25)),
      .zero ((minus (k 1) nat) *ₑ c (d + 26))]

def complementBit (col : Nat) : Requirement :=
  .zero (minus live (c col) *ₑ minus (k (-1) +ₑ live) (c col))

def Site.requirements (s : Site) : List Requirement :=
  [columnBit 0] ++
  Expressions.zeroTest live (k (-9) +ₑ c 2) 10 11 ++
  Expressions.zeroTest live (k (-10) +ₑ c 2) 12 13 ++
  [.zero (live *ₑ ((c 10 +ₑ c 12) -ₑ k 1))] ++
  ((List.range s.width).flatMap s.digitRequirements) ++
  match s with
  | .header =>
    [columnBit 212, .zero ((live *ₑ c 211) -ₑ c 212),
      .split (c 212) (k (-7) +ₑ c 3) 213 214,
      .split (minus live (c 212)) (minus (k 6) (c 3)) 215 216] ++
    digestEq (minus live (c 212)) 217 225
  | .chunk =>
    [.split live (c 14) 16 17, .split live (c 15) 18 19,
      .split live (k (-6) +ₑ c 14) 20 21,
      .split live (minus (k (-1) +ₑ c 15) (c 14)) 22 23,
      .split live (minus (k 8 +ₑ c 14) (c 15)) 24 25,
      .split live (minus (c 3) (c 15)) 26 27] ++
    Expressions.zeroTest live (minus (c 15) (c 3)) 28 29 ++
    [.zero ((live *ₑ minus (k 1) (c 28)) -ₑ c 30),
      .zero (c 30 *ₑ (c 15 -ₑ (k 8 +ₑ c 14)))] ++
    Expressions.zeroTest live (k (-6) +ₑ c 14) 247 248 ++
    [.zero ((live *ₑ c 247) -ₑ c 249), complementBit 249] ++
    digestEq (c 249) 258 250 ++ digestEq live 266 274

def Site.interactions (s : Site) : List Interaction :=
  [exprRequest, s.compressRequest, s.chunkRequest] ++
  (if s = .header then [commitRequest] else [chunkProvider]) ++
  (List.range s.width).flatMap (fun i => [s.digitProvider true i, s.digitProvider false i])

def Site.check (s : Site) (a : Air) : Bool :=
  s.requirements.all (Expressions.Requirement.matches a) &&
  s.interactions.all a.interactions.contains

def checkRoutes (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => a.interactions.all fun i =>
    if i.bus == 93 then
      (a.id == Site.chunk.air && i == chunkProvider) ||
      (sites.any fun s => a.id == s.air && i == s.chunkRequest &&
        Range.requestCountBit a.zeros i.count)
    else if i.bus == 95 || i.bus == 115 then
      (i.weight == 1 && Range.requestCountBit a.zeros i.count) ||
      (sites.any fun s => a.id == s.air && (List.range s.width).any (fun j =>
        i == s.digitProvider true j || i == s.digitProvider false j))
    else true

def checkInventory (key : OracleCircuit) : Bool :=
  checkRoutes key &&
  sites.all (fun s => (key.circuit.airs[s.air]?).any s.check) &&
  (key.circuit.airs[47]?).any (fun a =>
    Range.splitMatches a (c 54) (c 10) (c 55) (c 56) &&
    Range.splitMatches a (c 79) (c 10) (c 80) (c 81))

end VLean.K.Literals
