import Proof.K.CandidateSlots
import Proof.L.Statement

set_option autoImplicit false
namespace VLean.K
open Swirl

/-- The production VK represents subtraction in compression inputs and lookup
selectors by multiplication by the canonical field literal for minus one. -/
def importsNegOne : Expr := .lit 2013265920

def importsStep : Interaction :=
  ⟨2, L.registers .cur 10 ++ L.registers .cur 2 ++
    (List.range 8).map (fun i =>
      .add (.cur (26 + i)) (.mul (.cur (10 + i)) importsNegOne)), .cur 0, 1⟩

def importsStart : Interaction :=
  ⟨2, List.replicate 8 (.lit 0) ++ [.lit 87, .cur 34] ++
    List.replicate 6 (.lit 0) ++ L.registers .cur 38, .cur 37, 1⟩

def importsDeclaration : Expr := .add (.cur 0) (.mul (.cur 47) importsNegOne)

def importsJudgmentRequest : Interaction :=
  ⟨119, .cur 34 :: L.registers .cur 2, .cur 47, 1⟩

def importsVerifiedRequest : Interaction :=
  ⟨42, .cur 1 :: L.registers .cur 2, importsDeclaration, 1⟩

/-- Structural form of AIR 2 as decoded from the exported DAG. The fixture
checks the entire zero list and interaction list, including their order. -/
def importsAir : Air :=
  ⟨2,
    [.lit 0, .mul (.cur 0) (.add importsNegOne (.cur 0))] ++
    (List.range 8).map (fun i => .mul (.cur 0) (.sub (.cur (18 + i)) (.cur (26 + i)))) ++
    (List.range 8).map (fun i => .mul (.add (.lit 1) (.mul (.cur 0) importsNegOne))
      (.sub (.cur (18 + i)) (.cur (10 + i)))) ++
    [.sub (.cur 34) (.add (.cur 35) (.mul (.cur 36) (.lit 65536))),
      .mul .transition (.sub (.next 34) (.add (.cur 34) (.mul (.cur 0) importsNegOne))),
      .mul .last (.sub (.cur 34) (.cur 0)),
      .mul .first (.sub (.cur 37) (.lit 1)),
      .mul .transition (.next 37),
      .mul (.cur 37) (.add importsNegOne (.cur 37))] ++
    (List.range 8).map (fun i => .mul (.cur 37) (.sub (.cur (10 + i)) (.cur (38 + i)))) ++
    (List.range 8).flatMap (fun i =>
      [.mul .transition (.sub (.next (10 + i)) (.cur (18 + i))),
        .mul .last (.sub (.cur (18 + i)) (.pv i))]) ++
    [.mul (.cur 0) (.mul (.cur 46) (.add importsNegOne (.cur 46))),
      .sub (.mul (.cur 0) (.cur 46)) (.cur 47),
      .mul (.cur 47) (.add importsNegOne (.cur 47)),
      .mul importsDeclaration (.add (.add importsNegOne (.cur 0)) (.mul (.cur 47) importsNegOne)),
      .mul (.add (.add (.lit 1) (.mul (.cur 0) importsNegOne)) (.cur 47)) (.cur 48)],
    [importsStep, ⟨0, [.cur 35], .lit 1, 1⟩, ⟨124, [.cur 36], .lit 1, 1⟩,
      importsStart, importsJudgmentRequest, ⟨122, [.cur 1], importsDeclaration, 1⟩,
      importsVerifiedRequest, ⟨41, .cur 1 :: L.registers .cur 2, .neg (.cur 48), 0⟩]⟩

/-- Check the key's AIR at table position 2 against the full structural form. -/
def importsAirMatches (key : OracleCircuit) : Bool :=
  match key.circuit.airs[2]? with
  | none => false
  | some a => decide ((a.id, a.zeros, a.interactions) =
      (importsAir.id, importsAir.zeros, importsAir.interactions))

theorem importsAir_of_matches {key : OracleCircuit} (h : importsAirMatches key = true) :
    key.circuit.airs[2]? = some importsAir := by
  unfold importsAirMatches at h
  split at h
  · contradiction
  · rename_i a ha
    have eq := of_decide_eq_true h
    cases a
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    exact ha

end VLean.K
