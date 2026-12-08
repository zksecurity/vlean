/- The protected `Nat.xor` and the Boolean operation it passes to `Nat.bitwise`:
`instBEqOfDecidableEq` at slot 264, `bne` at 265 and `Nat.xor` at 266. The BEq class itself is the family
at 260 to 262 with the projection `BEq.beq` at 263, in `NatWitnessBEq`. -/
import Proof.TermAdmission.NatWitnessBEq
import Proof.TermAdmission.NatWitnessBoolOps
import Proof.TermAdmission.NatWitnessBitwise

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessBEqOps
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases (fixedConst checkN)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open VLean.TermAdmission.EqualityElimination (lamCheck)

private abbrev u : Level := .param 0
private abbrev Su : Level := .succ u
private abbrev P : Expr := .sort .zero
def Bl : Expr := .const 15 []

/-! ## The exported records -/

def dumpInstType : Expr := (.pi (.sort (.succ (.param 0))) (.pi (.app (.const 131 [.succ (.param 0)]) (.bvar 0)) (.app (.const 260 [.param 0]) (.bvar 1))))
def dumpInstValue : Expr := (.lam (.sort (.succ (.param 0))) (.lam (.app (.const 131 [.succ (.param 0)]) (.bvar 0)) (.app (.app (.const 261 [.param 0]) (.bvar 1)) (.lam (.bvar 1) (.lam (.bvar 2) (.app (.app (.const 165 []) (.app (.app (.app (.const 170 [.succ (.param 0)]) (.bvar 3)) (.bvar 1)) (.bvar 0))) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))))))))
def dumpBneType : Expr := (.pi (.sort (.succ (.param 0))) (.pi (.app (.const 260 [.param 0]) (.bvar 0)) (.pi (.bvar 1) (.pi (.bvar 2) (.const 15 [])))))
def dumpBneValue : Expr := (.lam (.sort (.succ (.param 0))) (.lam (.app (.const 260 [.param 0]) (.bvar 0)) (.lam (.bvar 1) (.lam (.bvar 2) (.app (.const 196 []) (.app (.app (.app (.app (.const 263 [.param 0]) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)))))))
def dumpXorType : Expr := (.pi (.const 0 []) (.pi (.const 0 []) (.const 0 [])))
def dumpXorValue : Expr := (.app (.const 252 []) (.app (.app (.const 265 [.zero]) (.const 15 [])) (.app (.app (.const 264 [.zero]) (.const 15 [])) (.const 195 []))))

def instName : ConLeche.Name := .str .anonymous "instBEqOfDecidableEq"
def bneName : ConLeche.Name := .str .anonymous "bne"
def xorName : ConLeche.Name := ConLeche.natName.str "xor"
def instPoint : Point := ⟨264,instName,1,dumpInstType,.definition dumpInstValue⟩
def bnePoint : Point := ⟨265,bneName,1,dumpBneType,.definition dumpBneValue⟩
def xorPoint : Point := ⟨266,xorName,0,dumpXorType,.definition dumpXorValue⟩

end VLean.TermAdmission.NatWitnessBEqOps
