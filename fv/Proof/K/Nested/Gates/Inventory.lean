import Proof.K.Nested.Header.Inventory

/-! The seal gates of production AIR 242 (`group-np-seal`).

`crates/vlean-circuit/src/rule/nested_public/seal.rs` builds sixteen rules
from `np-seal-seedall-nil` to `np-seal-certified`. They sit at the
selectors 30 to 45, and the provider multiplicity of selector `s` is the
column `550 + s`. The rows `np-header-aux` and `np-header-auxrule`
(`header.rs`, selectors 16 and 17) provide the auxiliary records that the
loop over the auxiliary recursors reads. `headerRow` lists the constraints
of `np-header-hdr` that `Header.hdr` leaves out. -/

set_option autoImplicit false
namespace VLean.K.Nested.Gates
open Swirl
open LevelNorm (Member Split on eq need natural)
open Judgment.Normal (record tagTests)
open Header (member scalars splitAt)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-! ## The loop over the outside classes, bus 416 (`NpSeedAll`) -/

/-- `np-seal-seedall-nil`: no class is covered. -/
def seedNil : Member :=
  member 30 580 416 [c 56, c 63, k 0] [] [record 30 5 56 7] [natural 30 63]

/-- `np-seal-seedall-member`: class 63 has the member code 121, and the
code is not zero. -/
def seedMember : Member :=
  member 31 581 416 [c 56, c 79, k 1 +ₑ c 63]
    (tagTests 31 (c 121) 127 128 ++ [on 31 (c 127)])
    [record 31 5 56 7, record 31 5 72 7, record 31 3 82 9, record 31 7 91 24, record 31 6 115 6,
      need 31 416 [c 56, c 79, c 63],
      need 31 232 [c 56, c 79, c 63, c 91, c 115, c 72, c 124, c 69, c 121, c 66, c 82]]
    [natural 31 63, natural 31 66, natural 31 69, natural 31 79, natural 31 121, natural 31 124]

/-- `np-seal-seedall-outside`: class 63 has an `NpSeedOk` record. -/
def seedOutside : Member :=
  member 32 582 416 [c 56, c 66, k 1 +ₑ c 63] []
    [record 32 5 56 7, need 32 416 [c 56, c 66, c 63], need 32 302 [c 56, c 66, c 63]]
    [natural 32 63, natural 32 66]

/-! ## The loop over the auxiliary recursors, bus 417 (`NpAuxAll`) -/

/-- `np-seal-auxall-nil`. -/
def auxNil : Member :=
  member 33 583 417 [c 56, c 63, k 0] [] [record 33 5 56 7] [natural 33 63]

/-- `np-seal-auxall-step`: auxiliary recursor 56 has a record of its source
member, its recursor entry at `k + a` and a closed rule table. -/
def auxStep : Member :=
  member 34 584 417 [c 59, c 66, k 1 +ₑ c 56] []
    [record 34 5 59 7, record 34 7 84 24, record 34 3 141 9, record 34 7 156 24, record 34 3 183 9,
      record 34 4 198 7,
      scalars 34 [59, 66, 135, 132, 117, 81, 78, 120, 108, 126, 111, 114, 123, 129, 192, 198, 75, 195],
      need 34 417 [c 59, c 66, c 56],
      need 34 238 [c 59, c 66, c 56, c 84, c 72, c 69],
      need 34 228 [c 59, c 66, c 56 +ₑ c 78, c 156, c 150, c 180, c 153, c 183, c 138, c 141],
      need 34 239 [c 59, c 66, c 56, c 153]]
    ([56, 66, 69, 72, 75, 78, 81, 108, 111, 114, 117, 120, 123, 126, 129, 132, 135, 138, 150, 153, 180, 192,
      195].map (natural 34))

/-! ## The ten group rows, bus 407 (`NpOk`) -/

/-- The columns of the scalar header in the group rows that read it. -/
def okColumns : List Nat := [56, 63, 102, 99, 84, 72, 69, 87, 75, 93, 78, 81, 90, 96, 105, 111, 66, 108]

/-- A group row that reads the scalar header. -/
def okHeader (sel : Nat) (group : F) (gates : List Interaction) : Member :=
  member sel (550 + sel) 407 [c 56, c 63, k group] []
    ([record sel 5 56 7, record sel 4 111 7, scalars sel okColumns] ++ gates)
    ([63, 66, 69, 72, 75, 78, 81, 84, 87, 90, 93, 96, 99, 102, 105, 108].map (natural sel))

/-- A group row that takes one record at the block and first rank. -/
def okPlain (sel : Nat) (group : F) (bus : Nat) : Member :=
  member sel (550 + sel) 407 [c 56, c 63, k group] [] [record sel 5 56 7, need sel bus [c 56, c 63]]
    [natural sel 63]

def okHead : Member := okHeader 35 0 []
def okMembers : Member := okHeader 36 1 [need 36 414 [c 56, c 63, c 69]]
def okCtors : Member :=
  okHeader 37 2 [need 37 415 [c 56, c 63, c 69, k 0], need 37 406 [c 56, c 63, k 0, k 0, c 108]]
def okClasses : Member := okPlain 38 3 349
def okRoot : Member := okHeader 39 4 [need 39 300 [c 56, c 63], need 39 416 [c 56, c 63, c 78]]
def okGen : Member := okPlain 40 5 371
def okRecs : Member := okPlain 41 6 384
def okTables : Member := okPlain 42 7 400
def okIota : Member := okHeader 43 8 [need 43 394 [c 56, c 63, c 87, k 0]]
def okAux : Member := okHeader 44 9 [need 44 417 [c 56, c 63, c 75]]

/-- `np-seal-certified`, bus 408 (`NpCertified`). -/
def certified : Member :=
  member 45 595 408 [c 56, c 63] []
    (record 45 5 56 7 :: ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List F).map fun g => need 45 407 [c 56, c 63, k g])
    [natural 45 63]

/-! ## The auxiliary records, buses 238 and 239 -/

/-- `np-header-aux`: auxiliary recursor 56 (slot 202) has a major domain with
the head slot 136, a member of a group with 103 parameters and 97
constructors. The slot is not among the formers of the block, and the group
has a rank below the first rank of the block. -/
def auxRow : Member :=
  member 16 565 238 [c 66, c 94, c 56, c 136, c 103, c 97]
    [eq 16 260 (c 94), eq 16 234 (k 6), eq 16 235 (c 85), eq 16 236 (c 73), eq 16 119 (k 3),
      eq 16 120 (c 136), eq 16 121 (c 254), eq 16 178 (c 97)]
    [record 16 5 59 7, record 16 5 66 7, record 16 3 73 9, record 16 3 85 9, record 16 3 118 9,
      record 16 7 136 24, record 16 3 233 9, record 16 3 245 9, record 16 6 254 6,
      scalars 16 [66, 94, 193, 190, 172, 133, 130, 175, 160, 184, 163, 169, 181, 187, 196, 226, 127, 199],
      need 16 228 [c 66, c 94, c 56 +ₑ c 130, c 202, c 166, c 242, c 178, c 245, c 82, c 109],
      need 16 105 [c 245, c 166 +ₑ c 196, c 233], need 16 15 [c 85, c 118, c 59],
      need 16 84 [c 136, c 103, c 100, c 97, c 106, c 267], need 16 46 [c 136, c 66, k 0]]
    [natural 16 56, natural 16 94, natural 16 97, natural 16 103, natural 16 130, natural 16 166, natural 16 178,
      natural 16 196, natural 16 260,
      splitAt 16 ((k (-1) +ₑ c 94) +ₑ (c 143 *ₑ k (-1))) 265,
      splitAt 16 ((k (-1) +ₑ c 260) +ₑ (c 267 *ₑ k (-1))) 268]

/-- The same row starts the rule table of the auxiliary recursor. -/
def auxRulesStart : Member :=
  { auxRow with mult := 566, bus := 239, message := [c 66, c 94, c 56, k 0] }

/-- `np-header-auxrule`: rule 111 of auxiliary recursor 56 names the
constructor 66 of the source member at the same index, and states the
number of fields of a compiled constructor record. -/
def auxRuleRow : Member :=
  member 17 567 239 [c 59, c 90, c 56, k 1 +ₑ c 111]
    [eq 17 199 (c 90)]
    [scalars 17 [59, 90, 174, 171, 156, 117, 114, 159, 144, 165, 147, 153, 162, 168, 177, 192, 108, 180],
      need 17 238 [c 59, c 90, c 56, c 120, c 105, c 102], need 17 239 [c 59, c 90, c 56, c 111],
      need 17 229 [c 59, c 90, c 56 +ₑ c 114, c 111, c 66, c 150, c 183, c 93],
      need 17 86 [c 66, c 120, c 111], need 17 85 [c 66, c 105, c 150, c 204]]
    [natural 17 56, natural 17 90, natural 17 105, natural 17 111, natural 17 114, natural 17 150,
      natural 17 199,
      splitAt 17 ((k (-1) +ₑ c 199) +ₑ (c 204 *ₑ k (-1))) 205]

/-! ## The scalar header row -/

/-- The large elimination request of the header row. Its count is the large
flag, so a small block sends nothing. -/
def neverRead : Interaction := ⟨216, [c 195, k 1], c 0 *ₑ c 102, 1⟩

/-- Constraints of `np-header-hdr` on the witness arrays, the elimination
level and the propositional flag. -/
def headerRow : Member :=
  { Header.hdr with
    zeros := [eq 0 143 (c 121), eq 0 87 (c 99), eq 0 71 (c 102), on 0 (c 72), on 0 (c 210),
      eq 0 96 (c 220)] ++ tagTests 0 (k (-2) +ₑ c 77) 220 221
    reads := [record 0 5 139 7, record 0 5 83 7, record 0 4 70 7, record 0 4 195 7, record 0 4 209 7,
      need 0 214 [c 195, c 209, c 77], neverRead]
    splits := [natural 0 99, natural 0 121] }

/-! ## The complete check -/

def bus407 : List Member :=
  [okHead, okMembers, okCtors, okClasses, okRoot, okGen, okRecs, okTables, okIota, okAux]
def bus408 : List Member := [certified]
def bus416 : List Member := [seedNil, seedMember, seedOutside]
def bus417 : List Member := [auxNil, auxStep]
def bus238 : List Member := [auxRow]
def bus239 : List Member := [auxRulesStart, auxRuleRow]

def buses : List (Nat × List Member) :=
  [(407, bus407), (408, bus408), (416, bus416), (417, bus417), (238, bus238), (239, bus239)]

/-- The sixteen seal rules in the order of `docs/nested-public/seal.md`. -/
def gates : List Member := bus416 ++ bus417 ++ bus407 ++ bus408

/-- The providers on the six buses are exactly the listed rows, and the
header row carries the constraints of `headerRow`. -/
def checkInventory (key : OracleCircuit) : Bool :=
  (buses.all fun (bus, members) => Judgment.Normal.checkBus key bus members) &&
    (key.circuit.airs[242]?).any (Header.contains headerRow)

theorem checkedBus {key : OracleCircuit} (checked : checkInventory key = true) {bus : Nat} {rows : List Member}
    (listed : (bus, rows) ∈ buses) : Judgment.Normal.checkBus key bus rows = true := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  exact List.all_eq_true.mp checked.1 _ listed

end VLean.K.Nested.Gates
