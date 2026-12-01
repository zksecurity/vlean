import Lean
open Lean Elab Command Meta

/-! Stand-in corpus of the independent verification of the evaluation-guard follow-up
(`docs/rules.md` section 7.4). Lean 4.36.0 accepts every declaration below. `P` is an opaque
stand-in with the type of `Nat.pow`; `Uq` and `Fq` are opaque stand-ins for the definitions `Ug`
and `Fg`. A test replaces each stand-in's import by the genuine leaf, which gives the certificate
a prover would submit for the genuine declaration. `NatGuardVerifyKernel.lean` gives the kernel's
verdicts on the genuine declarations. Every target is a definition, so its value is hashed. -/

def nat := mkConst ``Nat
def lit (n : Nat) : Expr := mkRawNatLit n
def eqT (l : Level) (ty a b : Expr) := mkApp3 (mkConst ``Eq [l]) ty a b
def reflT (l : Level) (ty a : Expr) := mkApp2 (mkConst ``Eq.refl [l]) ty a
def eqN (a b : Expr) := eqT Level.one nat a b
def reflN (a : Expr) := reflT Level.one nat a
def punit := mkConst ``PUnit [Level.one]
def star := mkConst ``PUnit.unit [Level.one]
def tru := mkConst ``True
def triv := mkConst ``True.intro
def pw (a b : Expr) := mkApp2 (mkConst `P) a b
def big := pw (lit 2) (lit 4294967296)
def big3 := pw (lit 3) (lit 4294967296)
def defn (n : Name) (type value : Expr) : Declaration :=
  .defnDecl { name := n, levelParams := [], type, value, hints := .regular 1, safety := .safe }
def arrow (a b : Expr) := Expr.forallE `n a b .default
def motive := Expr.lam `_ nat nat .default
def step := Expr.lam `n nat (.lam `ih nat (.bvar 0) .default) .default
def natRec (z major : Expr) := mkApp4 (mkConst ``Nat.rec [Level.one]) motive z step major
/-- `@Nat.rec (fun _ => ty) z (fun _ ih => ih) major` for `ty : Sort l`. -/
def recAt (l : Level) (ty z major : Expr) :=
  mkApp4 (mkConst ``Nat.rec [l]) (.lam `_ nat ty .default) z
    (.lam `n nat (.lam `ih ty (.bvar 0) .default) .default) major
/-- `@Eq.rec Nat a (fun _ _ => Nat) m b h` -/
def eqRec (a m b h : Expr) :=
  mkApp6 (mkConst ``Eq.rec [Level.one, Level.one]) nat a
    (.lam `y nat (.lam `h (eqN (a.liftLooseBVars 0 1) (.bvar 0)) nat .default) .default) m b h
def idApp (ty v : Expr) := mkApp2 (mkConst ``id [Level.zero]) ty v

run_cmd liftCoreM do
  let pow ← getConstInfo ``Nat.pow
  addDecl <| .opaqueDecl
    { name := `P, levelParams := [], type := pow.type, isUnsafe := false,
      value := .lam `m nat (.lam `n nat (lit 0) .default) .default }
  addDecl <| defn `verPowDecl nat (mkApp2 (mkConst ``Nat.pow) (lit 2) (lit 4294967296))

  -- (unit) Two applications of a variable in a unit-like type. The kernel's `is_def_eq_app`
  -- compares the arguments before it tries `is_def_eq_unit_like`.
  let fty := arrow nat punit
  let fb (a : Expr) := mkApp (.bvar 0) a
  addDecl <| defn `verUnitApp
    (.forallE `f fty (eqT Level.one punit (fb big) (fb big3)) .default)
    (.lam `f fty (reflT Level.one punit (fb big)) .default)

  -- (unit-delta) A definition application against the unit constructor. The kernel's lazy
  -- delta unfolds the definition before structure eta or the unit-like test.
  let uty := arrow nat punit
  addDecl <| .opaqueDecl
    { name := `Uq, levelParams := [], type := uty, isUnsafe := false,
      value := .lam `n nat star .default }
  addDecl <| defn `Ug uty (.lam `n nat (recAt Level.one punit star (.bvar 0)) .default)
  addDecl <| defn `verUgDecl punit (mkApp (mkConst `Ug) (lit 0))
  let u := mkApp (mkConst `Uq) big
  addDecl <| defn `verUnitDelta (eqT Level.one punit u star) (reflT Level.one punit u)

  -- Both sides have the fieldless result type and neither is a constructor application.
  addDecl <| .opaqueDecl
    { name := `Uvalue, levelParams := [], type := punit, isUnsafe := false, value := star }
  addDecl <| defn `verUnitDeltaOpaque (eqT Level.one punit u (mkConst `Uvalue))
    (reflT Level.one punit u)

  -- (eta) A definition application against its eta expansion. The kernel's lazy delta
  -- unfolds the definition before `try_eta_expansion`.
  let nn := arrow nat nat
  let fty2 := arrow nat nn
  addDecl <| .opaqueDecl
    { name := `Fq, levelParams := [], type := fty2, isUnsafe := false,
      value := .lam `n nat (.lam `z nat (.bvar 0) .default) .default }
  addDecl <| defn `Fg fty2
    (.lam `n nat (recAt Level.one nn (.lam `z nat (.bvar 0) .default) (.bvar 0)) .default)
  addDecl <| defn `verFgDecl nat (mkApp2 (mkConst `Fg) (lit 0) (lit 0))
  let fq := mkApp (mkConst `Fq) big
  let expanded := Expr.lam `z nat (mkApp (mkApp (mkConst `Fq) big) (.bvar 0)) .default
  addDecl <| defn `verEtaDelta (eqT Level.one nn expanded fq) (reflT Level.one nn fq)

  -- (K) A K-like recursor on a variable `h : 0 = P 0 1`. With the stand-in the kernel's
  -- `to_cnstr_when_K` comparison fails and the application is stuck. With the genuine power
  -- `Nat.pow 0 1` evaluates to `0`, the comparison succeeds, and the kernel reduces the
  -- application to its minor premise, a recursor application on the refused power.
  let b := pw (lit 0) (lit 1)
  let hty := eqN (lit 0) b
  let x := natRec (lit 0) big
  let l := eqRec (lit 0) x b (.bvar 1)
  let r := eqRec (lit 0) x b (.bvar 0)
  addDecl <| defn `verKReduces
    (.forallE `h hty (.forallE `h' hty (eqN l r) .default) .default)
    (.lam `h hty (.lam `h' hty (reflN l) .default) .default)

  -- (let) The kernel keeps a let variable as a free variable with a value and compares it
  -- with a copy of the value through `whnf_core`. K substitutes the value.
  let v := natRec (lit 0) big
  let body := idApp (eqN (.bvar 0) v) (reflN (.bvar 0))
  addDecl <| defn `verLet (eqN v v) (.letE `x nat v body false)

  -- (lambda proofs) Two lambda proofs. The kernel's `quick_is_def_eq` compares them binder
  -- by binder and takes the bodies through `whnf_core` before proof irrelevance.
  let tt := arrow tru tru
  addDecl <| .opaqueDecl
    { name := `cT, levelParams := [], type := tt, isUnsafe := false,
      value := .lam `h tru triv .default }
  let lamBig := Expr.lam `h tru (recAt Level.zero tru triv big) .default
  let lamTriv := Expr.lam `h tru triv .default
  addDecl <| defn `verLamA (eqT Level.zero tt lamBig (mkConst `cT)) (reflT Level.zero tt lamBig)
  addDecl <| defn `verLamB (eqT Level.zero tt lamTriv (mkConst `cT)) (reflT Level.zero tt lamTriv)
  addDecl <| defn `verLam (eqT Level.zero tt lamBig lamTriv) (reflT Level.zero tt lamBig)

  -- (prefix) Two different definitions with the same body, a recursor without its major
  -- premise. The kernel's lazy delta unfolds the whole applications, whatever the hints, and
  -- `whnf_core` then evaluates the major premise. K's congruence compares the function parts
  -- `Dg 0` and `Eg (0 + 0)` on their own. The three controls provide that comparison and the
  -- shapes of the two applications.
  let zz := mkApp2 (mkConst ``Nat.add) (lit 0) (lit 0)
  let partialRec := Expr.lam `x nat (mkApp3 (mkConst ``Nat.rec [Level.one]) motive (.bvar 0) step) .default
  addDecl <| defn `Dg fty2 partialRec
  addDecl <| defn `Eg fty2 partialRec
  let dg (a b : Expr) := mkApp2 (mkConst `Dg) a b
  let eg (a b : Expr) := mkApp2 (mkConst `Eg) a b
  addDecl <| defn `verPrefixCtl
    (eqT Level.one nn (mkApp (mkConst `Dg) (lit 0)) (mkApp (mkConst `Eg) zz))
    (reflT Level.one nn (mkApp (mkConst `Dg) (lit 0)))
  addDecl <| defn `verPrefixL (eqN (dg (lit 0) big) (dg zz big)) (reflN (dg (lit 0) big))
  addDecl <| defn `verPrefixR (eqN (eg (lit 0) big) (eg zz big)) (reflN (eg (lit 0) big))
  addDecl <| defn `verPrefix (eqN (dg (lit 0) big) (eg zz big)) (reflN (dg (lit 0) big))
