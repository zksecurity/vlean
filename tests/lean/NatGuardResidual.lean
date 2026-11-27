import Lean
open Lean Elab Command Meta

/-! Stand-in corpus for the evaluation-guard residual tests (`docs/rules.md` section 7.4). `P` is an opaque constant with the type of
`Nat.pow`. The kernel accepts every declaration below because `P` does not evaluate. A test
replaces the import of `P` by the genuine `Nat.pow` leaf, which gives the certificate a
malicious prover would submit for the corresponding `Nat.pow` declaration. -/

def nat := mkConst ``Nat
def lit (n : Nat) : Expr := mkRawNatLit n
def eqT (l : Level) (ty a b : Expr) := mkApp3 (mkConst ``Eq [l]) ty a b
def eqN (a b : Expr) := eqT Level.one nat a b
def reflN (a : Expr) := mkApp2 (mkConst ``Eq.refl [Level.one]) nat a
def pw (a b : Expr) := mkApp2 (mkConst `P) a b
def add (a b : Expr) := mkApp2 (mkConst ``Nat.add) a b
def succ (a : Expr) := mkApp (mkConst ``Nat.succ) a
def big := pw (lit 2) (lit 4294967296)
def big' := pw (lit 2) (succ (lit 4294967295))
def motive := Expr.lam `_ nat nat .default
def step := Expr.lam `n nat (.lam `ih nat (.bvar 0) .default) .default
def natRec (z major : Expr) := mkApp4 (mkConst ``Nat.rec [Level.one]) motive z step major
def thm (n : Name) (lhs rhs : Expr) : Declaration :=
  .thmDecl { name := n, levelParams := [], type := eqN lhs rhs, value := reflN lhs }
def defn (n : Name) (type value : Expr) (hints : ReducibilityHints) : Declaration :=
  .defnDecl { name := n, levelParams := [], type, value, hints, safety := .safe }
def arrow := Expr.forallE `n nat nat .default

run_cmd liftCoreM do
  let pow ← getConstInfo ``Nat.pow
  addDecl <| .opaqueDecl
    { name := `P, levelParams := [], type := pow.type, isUnsafe := false,
      value := .lam `m nat (.lam `n nat (lit 0) .default) .default }
  -- A harmless use of the genuine power: the kernel never evaluates it.
  addDecl <| defn `revPowDecl nat (mkApp2 (mkConst ``Nat.pow) (lit 2) (lit 4294967296)) (.regular 1)
  -- The report's theorem, its definition-value variant and the old repository test.
  let g5 := pw (lit 2) (lit 5000000000)
  addDecl <| .thmDecl
    { name := `revReport, levelParams := [], type := eqN (add g5 (lit 0)) g5, value := reflN g5 }
  addDecl <| defn `revReportDef (eqN (add g5 (lit 0)) g5) (reflN g5) (.regular 1)
  addDecl <| thm `revOld big big'
  -- Residual (i): `f` ignores its argument. Hints are not hashed.
  addDecl <| defn `revF arrow (.lam `n nat (lit 0) .default) .abbrev
  addDecl <| thm `revI (mkApp (mkConst `revF) big) (mkApp (mkConst `revF) big')
  -- Residual (ii): a recursor application whose major premise the kernel evaluates first.
  let zz := add (lit 0) (lit 0)
  addDecl <| thm `revIIa (natRec (lit 0) big) (natRec zz big)
  let wrap (z : Expr) := mkApp (.lam `x nat (natRec z (.bvar 0)) .default) big
  addDecl <| thm `revIIb (wrap (lit 0)) (wrap zz)
  addDecl <| defn `revG arrow (.lam `x nat (pw (lit 2) (.bvar 0)) .default) (.regular 1)
  let major := mkApp (mkConst `revG) (lit 4294967296)
  addDecl <| thm `revIIc (natRec (lit 0) major) (natRec zz major)
  -- New: proof irrelevance on a recursor-headed proof.
  let tru := mkConst ``True
  let pmotive := Expr.lam `_ nat tru .default
  let pstep := Expr.lam `n nat (.lam `ih tru (.bvar 0) .default) .default
  let proof := mkApp4 (mkConst ``Nat.rec [Level.zero]) pmotive (mkConst ``True.intro) pstep big
  addDecl <| .thmDecl
    { name := `revIrrel, levelParams := [], type := eqT Level.zero tru proof (mkConst ``True.intro),
      value := mkApp2 (mkConst ``Eq.refl [Level.zero]) tru proof }
  -- New: reduce one side onto an unreduced recursor application.
  addDecl <| defn `revId arrow (.lam `n nat (.bvar 0) .default) (.regular 1)
  addDecl <| thm `revRedB (mkApp (mkConst `revId) (natRec (lit 0) big)) (natRec (lit 0) big)
  -- New: a projection whose structure is a recursor application.
  let prodNN := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) nat nat
  let mk (a b : Expr) := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) nat nat a b
  let qmotive := Expr.lam `_ nat prodNN .default
  let qstep := Expr.lam `n nat (.lam `ih prodNN (.bvar 0) .default) .default
  let pair (z : Expr) := mkApp4 (mkConst ``Nat.rec [Level.one]) qmotive (mk z (lit 0)) qstep big
  addDecl <| thm `revProj (.proj ``Prod 0 (pair (lit 0))) (.proj ``Prod 0 (pair zz))
  -- New: structure eta in iota. The kernel puts the major premise in whnf before it eta-expands.
  let pmot := Expr.lam `_ prodNN nat .default
  let minor := Expr.lam `a nat (.lam `b nat (lit 0) .default) .default
  let prodRec (major : Expr) :=
    mkApp5 (mkConst ``Prod.rec [Level.one, Level.zero, Level.zero]) nat nat pmot minor major
  addDecl <| thm `revEta (prodRec (pair (lit 0))) (lit 0)
