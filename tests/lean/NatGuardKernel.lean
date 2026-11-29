import Lean
open Lean Elab Command Meta

/-! Kernel verdicts (Lean 4.36.0) for the declarations of `NatGuardResidual.lean`,
`NatGuardOpen.lean` and `NatGuardOrder.lean`, stated with the genuine `Nat.pow`. Every
declaration is sent to the kernel directly with `addDeclCore`, so the elaborator's own check
plays no part. Run `lean tests/lean/NatGuardKernel.lean`; the expected verdict is in each
label's comment below.

Refused for every choice of hints: the report's theorem and definition, the old `powGuard`,
(ii-a), (ii-b), (ii-c), (irrel), (red-b), (proj), (eta).
Refused with `regular` hints and accepted with `abbrev` or `opaque` hints: (i).
Accepted: every `def`, the two controls, and the three free-variable declarations.
Refused: the `let` declaration.
For `NatGuardOrder.lean`: refused (eager), (K-like), (theorem major) and
(dropped variable); accepted (open argument), the theorem `T` and the definition `D`. -/

def tryAdd (label : String) (decl : Declaration) (keep := false) : CommandElabM Unit := do
  let env ← getEnv
  match env.addDeclCore 0 1000 decl none with
  | .ok env' => do
      if keep then setEnv env'
      logInfo m!"{label}: ACCEPTED"
  | .error e => do
      let msg ← liftCoreM (e.toMessageData {}).toString
      logInfo m!"{label}: REJECTED: {(msg.take 110).replace "\n" " "}"

def nat := mkConst ``Nat
def lit (n : Nat) : Expr := mkRawNatLit n
def eqN (a b : Expr) := mkApp3 (mkConst ``Eq [Level.one]) nat a b
def reflN (a : Expr) := mkApp2 (mkConst ``Eq.refl [Level.one]) nat a
def pow (a b : Expr) := mkApp2 (mkConst ``Nat.pow) a b
def add (a b : Expr) := mkApp2 (mkConst ``Nat.add) a b
def succ (a : Expr) := mkApp (mkConst ``Nat.succ) a
def big := pow (lit 2) (lit 4294967296)
def big' := pow (lit 2) (succ (lit 4294967295))
def motive := Expr.lam `_ nat nat .default
def step := Expr.lam `n nat (.lam `ih nat (.bvar 0) .default) .default
def natRec (z major : Expr) := mkApp4 (mkConst ``Nat.rec [Level.one]) motive z step major
def thm (n : Name) (lhs rhs : Expr) : Declaration :=
  .thmDecl { name := n, levelParams := [], type := eqN lhs rhs, value := reflN lhs }
def defn (n : Name) (type value : Expr) (hints : ReducibilityHints) : Declaration :=
  .defnDecl { name := n, levelParams := [], type, value, hints, safety := .safe }
def arrow := Expr.forallE `n nat nat .default

run_cmd do
  -- report example and its definition-value variant
  let g5 := pow (lit 2) (lit 5000000000)
  tryAdd "report: Nat.add (2^5e9) 0 = 2^5e9 (value Eq.refl big)" <|
    .thmDecl { name := `r1, levelParams := [], type := eqN (add g5 (lit 0)) g5, value := reflN g5 }
  tryAdd "report as def value" <|
    defn `r2 (eqN (add g5 (lit 0)) g5) (reflN g5) (.regular 1)
  tryAdd "old test: pow 2 2^32 = pow 2 (succ (2^32-1))" <| thm `r3 big big'

-- residual (i): f applied to both sides, f := fun _ => 0, under each hint kind
run_cmd do
  for (h, tag) in [(ReducibilityHints.regular 1, "regular"), (.abbrev, "abbrev"), (.opaque, "opaque")] do
    let f := Name.mkSimple s!"f_{tag}"
    tryAdd s!"def f ({tag})" (defn f arrow (.lam `n nat (lit 0) .default) h) (keep := true)
    tryAdd s!"(i) f big = f big' [{tag}]" <|
      thm (Name.mkSimple s!"i_{tag}") (mkApp (mkConst f) big) (mkApp (mkConst f) big')

-- residual (ii): the kernel's whnf_core reduces a recursor application before comparing
run_cmd do
  tryAdd "(ii-a) Nat.rec 0 s big = Nat.rec (0+0) s big" <|
    thm `iia (natRec (lit 0) big) (natRec (add (lit 0) (lit 0)) big)
  let wrap (z : Expr) := mkApp (.lam `x nat (natRec z (.bvar 0)) .default) big
  tryAdd "(ii-b) (fun x => Nat.rec 0 s x) big = (fun x => Nat.rec (0+0) s x) big" <|
    thm `iib (wrap (lit 0)) (wrap (add (lit 0) (lit 0)))
  for (h, tag) in [(ReducibilityHints.regular 1, "regular"), (.abbrev, "abbrev"), (.opaque, "opaque")] do
    let g := Name.mkSimple s!"g_{tag}"
    tryAdd s!"def g ({tag})" (defn g arrow (.lam `x nat (pow (lit 2) (.bvar 0)) .default) h) (keep := true)
    let major := mkApp (mkConst g) (lit 4294967296)
    tryAdd s!"(ii-c) Nat.rec 0 s (g 2^32) = Nat.rec (0+0) s (g 2^32) [{tag}]" <|
      thm (Name.mkSimple s!"iic_{tag}") (natRec (lit 0) major) (natRec (add (lit 0) (lit 0)) major)
  -- controls: the same shapes with a small exponent are accepted
  let small := pow (lit 2) (lit 5)
  tryAdd "control (ii-a) with 2^5" <| thm `iia_c (natRec (lit 0) small) (natRec (add (lit 0) (lit 0)) small)

-- New residual candidates: proof irrelevance, reduction of the other side, projection.
run_cmd do
  let tru := mkConst ``True
  let pmotive := Expr.lam `_ nat tru .default
  let pstep := Expr.lam `n nat (.lam `ih tru (.bvar 0) .default) .default
  let proof := mkApp4 (mkConst ``Nat.rec [Level.zero]) pmotive (mkConst ``True.intro) pstep big
  tryAdd "(irrel) Nat.rec True.intro s big = True.intro" <|
    .thmDecl { name := `nIrrel, levelParams := [], type := mkApp3 (mkConst ``Eq [Level.zero]) tru proof (mkConst ``True.intro), value := mkApp2 (mkConst ``Eq.refl [Level.zero]) tru proof }
  for (h, tag) in [(ReducibilityHints.regular 1, "regular"), (.abbrev, "abbrev"), (.opaque, "opaque")] do
    let i := Name.mkSimple s!"id_{tag}"
    tryAdd s!"def id ({tag})" (defn i arrow (.lam `n nat (.bvar 0) .default) h) (keep := true)
    tryAdd s!"(red-b) id (Nat.rec 0 s big) = Nat.rec 0 s big [{tag}]" <|
      thm (Name.mkSimple s!"redb_{tag}") (mkApp (mkConst i) (natRec (lit 0) big)) (natRec (lit 0) big)
  let prodNN := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) nat nat
  let mk (a b : Expr) := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) nat nat a b
  let qmotive := Expr.lam `_ nat prodNN .default
  let qstep := Expr.lam `n nat (.lam `ih prodNN (.bvar 0) .default) .default
  let pair (z : Expr) := mkApp4 (mkConst ``Nat.rec [Level.one]) qmotive (mk z (lit 0)) qstep big
  let zz := add (lit 0) (lit 0)
  tryAdd "(proj) (Nat.rec (0,0) s big).1 = (Nat.rec (0+0,0) s big).1" <|
    thm `nProj (.proj ``Prod 0 (pair (lit 0))) (.proj ``Prod 0 (pair zz))
  let pmot := Expr.lam `_ prodNN nat .default
  let minor := Expr.lam `a nat (.lam `b nat (lit 0) .default) .default
  let prodRec (major : Expr) := mkApp5 (mkConst ``Prod.rec [Level.one, Level.zero, Level.zero]) nat nat pmot minor major
  tryAdd "(eta) Prod.rec (fun a b => 0) (Nat.rec (0,0) s big) = 0" <| thm `nEta (prodRec (pair (lit 0))) (lit 0)
  let smallPair := mkApp4 (mkConst ``Nat.rec [Level.one]) qmotive (mk (lit 0) (lit 0)) qstep (pow (lit 2) (lit 5))
  tryAdd "control (eta) with 2^5" <| thm `nEtaC (prodRec smallPair) (lit 0)

-- Free variables: the kernel never evaluates the closed power beside them.
run_cmd do
  let lhs := add big (succ (.bvar 0))
  let rhs := succ (add big (.bvar 0))
  tryAdd "free variable: ∀ n, Nat.add big (succ n) = succ (Nat.add big n)" <| .thmDecl { name := `kFreeVar, levelParams := [], type := .forallE `n nat (eqN lhs rhs) .default, value := .lam `n nat (reflN lhs) .default }
  let lhs2 := add (.bvar 0) big
  tryAdd "free variable: ∀ n, Nat.add n big = Nat.add n big (identical)" <| .thmDecl { name := `kFreeVar2, levelParams := [], type := .forallE `n nat (eqN lhs2 lhs2) .default, value := .lam `n nat (reflN lhs2) .default }
  let body := mkApp2 (mkConst ``Eq.refl [Level.one]) nat (.bvar 0)
  tryAdd "let: let x := big; (rfl : Nat.add x 0 = x)" <| .thmDecl { name := `kLet, levelParams := [], type := .letE `x nat big (eqN (add (.bvar 0) (lit 0)) (.bvar 0)) false, value := .letE `x nat big body false }
  -- id applied: the kernel unfolds `idN` first only if its height is larger
  tryAdd "fvar arg: ∀ n, Nat.mul (Nat.add big n) 0 = 0" <| .thmDecl { name := `kMul, levelParams := [], type := .forallE `n nat (eqN (mkApp2 (mkConst ``Nat.mul) (add big (.bvar 0)) (lit 0)) (lit 0)) .default, value := .lam `n nat (reflN (lit 0)) .default }

-- `NatGuardOrder.lean` with the genuine power.
def eagerR (ty v : Expr) := mkApp2 (mkConst ``eagerReduce [Level.zero]) ty v
def idApp (ty v : Expr) := mkApp2 (mkConst ``id [Level.zero]) ty v
def eqRec (a m b h : Expr) :=
  mkApp6 (mkConst ``Eq.rec [Level.one, Level.one]) nat a
    (.lam `y nat (.lam `h (eqN (a.liftLooseBVars 0 1) (.bvar 0)) nat .default) .default) m b h
run_cmd do
  let x := Expr.bvar 0
  let allN (body : Expr) := Expr.forallE `x nat body .default
  let lamN (body : Expr) := Expr.lam `x nat body .default
  let lhs := add big (succ x)
  let ty := eqN lhs (succ (add big x))
  tryAdd "(eager) ∀ x, id (eagerReduce (rfl : big+succ x = big+succ x)) : big+succ x = succ (big+x)" <|
    .thmDecl { name := `oEagerBig, levelParams := [], type := allN ty, value := lamN (idApp ty (eagerR (eqN lhs lhs) (reflN lhs))) }
  tryAdd "(open argument) ∀ x, id (rfl : big+succ x = big+succ x) : big+succ x = succ (big+x)" <|
    .thmDecl { name := `oOpenArg, levelParams := [], type := allN ty, value := lamN (idApp ty (reflN lhs)) }
  let l := eqRec big (lit 0) (lit 0) (.bvar 0)
  let r := eqRec big (add (lit 0) (lit 0)) (lit 0) (.bvar 0)
  tryAdd "(K-like) ∀ h : big = 0, Eq.rec 0 h = Eq.rec (0+0) h" <|
    .thmDecl { name := `oEqRecBig, levelParams := [], type := .forallE `h (eqN big (lit 0)) (eqN l r) .default, value := .lam `h (eqN big (lit 0)) (reflN l) .default }
  let motive := Expr.lam `_ nat (eqN (lit 0) (.bvar 2)) .default
  let step := Expr.lam `n nat (.lam `ih (eqN (lit 0) (.bvar 2)) (.bvar 0) .default) .default
  let body := mkApp4 (mkConst ``Nat.rec [Level.zero]) motive (.bvar 0) step big
  tryAdd "def T y h := Nat.rec h (fun _ ih => ih) big : 0 = y" (keep := true) <|
    .thmDecl { name := `oThmBody, levelParams := [], type := .forallE `y nat (.forallE `h (eqN (lit 0) (.bvar 0)) (eqN (lit 0) (.bvar 1)) .default) .default, value := .lam `y nat (.lam `h (eqN (lit 0) (.bvar 0)) body .default) .default }
  let major := mkApp2 (mkConst `oThmBody) (.bvar 1) (.bvar 0)
  let l := eqRec (lit 0) (lit 1) (.bvar 1) major
  let r := eqRec (lit 0) (add (lit 0) (lit 1)) (.bvar 1) major
  tryAdd "(theorem major) ∀ y h, Eq.rec 1 (T y h) = Eq.rec (0+1) (T y h)" <|
    .thmDecl { name := `oThmMajor, levelParams := [], type := .forallE `y nat (.forallE `h (eqN (lit 0) (.bvar 0)) (eqN l r) .default) .default, value := .lam `y nat (.lam `h (eqN (lit 0) (.bvar 0)) (reflN l) .default) .default }
  let idBig := mkApp2 (mkConst ``id [Level.one]) nat big
  tryAdd "def D n := id big" (keep := true) <|
    .defnDecl { name := `oDrop, levelParams := [], type := .forallE `n nat nat .default, value := .lam `n nat idBig .default, hints := .regular 100, safety := .safe }
  let dropped := mkApp (mkConst `oDrop) x
  tryAdd "(dropped variable) ∀ x, D x = big" <|
    .thmDecl { name := `oDropFvar, levelParams := [], type := allN (eqN dropped big), value := lamN (reflN dropped) }
