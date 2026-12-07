import Proof.TermAdmission.ListReplayShape
import Proof.TermAdmission.PeanoLEBlock

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.ReservedNatLeShape
open Core Core.Admission Core.Families CoreSoundness
open ReservedListShape
open NaturalGeneral (closePiRaw closeLamRaw)

def leName : ConLeche.Name := .str (.str .anonymous "Nat") "le"
def leReflName : ConLeche.Name := leName.str "refl"
def leStepName : ConLeche.Name := leName.str "step"

/-! ## The raw terms at arbitrary slots

The former index `f`, the Nat slot `nat` and the successor slot `sc` are
parameters; the constructors and the recursor have their own slots. -/

def leApp (f : Nat) (x y : Expr) : Expr := .app (.app (.const f []) x) y

def formerTypeAt (nat : Nat) : Expr := .pi (.const nat []) (.pi (.const nat []) (.sort .zero))
def reflTypeAt (nat f : Nat) : Expr := .pi (.const nat []) (leApp f (.bvar 0) (.bvar 0))
def stepTypeAt (nat sc f : Nat) : Expr :=
  .pi (.const nat []) (.pi (.const nat []) (.pi (leApp f (.bvar 1) (.bvar 0))
    (leApp f (.bvar 2) (.app (.const sc []) (.bvar 1)))))

theorem formerTypeAtReference : formerTypeAt 0 = PeanoLE.formerType := rfl
theorem reflTypeAtReference : reflTypeAt 0 4 = PeanoLE.reflType := rfl
theorem stepTypeAtReference : stepTypeAt 0 2 4 = PeanoLE.stepType := rfl

def motTAt (nat f : Nat) : Expr :=
  .pi (.const nat []) (.pi (leApp f (.bvar 1) (.bvar 0)) (.sort .zero))
def reflMinorTAt (refl : Nat) : Expr :=
  .app (.app (.bvar 0) (.bvar 1)) (.app (.const refl []) (.bvar 1))
def stepMinorTAt (nat sc f step : Nat) : Expr :=
  .pi (.const nat []) (.pi (leApp f (.bvar 3) (.bvar 0)) (.pi (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))
    (.app (.app (.bvar 4) (.app (.const sc []) (.bvar 2)))
      (.app (.app (.app (.const step []) (.bvar 5)) (.bvar 2)) (.bvar 1)))))

/-- The recursor type of `Nat.le` at arbitrary slots. -/
def recTypeAt (nat sc f refl step : Nat) : Expr :=
  .pi (.const nat []) (.pi (motTAt nat f) (.pi (reflMinorTAt refl) (.pi (stepMinorTAt nat sc f step)
    (.pi (.const nat []) (.pi (leApp f (.bvar 4) (.bvar 0)) (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0)))))))

def reflRhsAt (nat sc f refl step : Nat) : Expr :=
  .lam (.const nat []) (.lam (motTAt nat f) (.lam (reflMinorTAt refl) (.lam (stepMinorTAt nat sc f step) (.bvar 1))))

def stepRhsAt (nat sc f refl step r : Nat) : Expr :=
  .lam (.const nat []) (.lam (motTAt nat f) (.lam (reflMinorTAt refl) (.lam (stepMinorTAt nat sc f step)
    (.lam (.const nat []) (.lam (leApp f (.bvar 4) (.bvar 0))
      (.app (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
        (.app (.app (.app (.app (.app (.app (.const r []) (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2))
          (.bvar 1)) (.bvar 0))))))))

theorem recTypeAtReference : recTypeAt 0 2 4 5 6 = PeanoLE.recType := rfl
theorem reflRhsAtReference : reflRhsAt 0 2 4 5 6 = PeanoLE.reflBody := rfl
theorem stepRhsAtReference : stepRhsAt 0 2 4 5 6 7 = PeanoLE.stepBody := rfl

end VLean.TermAdmission.ReservedNatLeShape
