import Lean
open Lean Elab Command Meta

/-! Declarations for the kernel's reduction order before it compares (`docs/rules.md`
section 7.4). Lean 4.36.0 accepts every declaration below. `P` is an opaque stand-in with the
type of `Nat.pow`; a test replaces it by the genuine `Nat.pow` leaf, which gives the certificate
a prover would submit for the corresponding `Nat.pow` declaration. `NatGuardKernel.lean` gives
the kernel's verdicts on those. -/

def nat := mkConst ``Nat
def lit (n : Nat) : Expr := mkRawNatLit n
def eqN (a b : Expr) := mkApp3 (mkConst ``Eq [Level.one]) nat a b
def reflN (a : Expr) := mkApp2 (mkConst ``Eq.refl [Level.one]) nat a
def pw (a b : Expr) := mkApp2 (mkConst `P) a b
def add (a b : Expr) := mkApp2 (mkConst ``Nat.add) a b
def succ (a : Expr) := mkApp (mkConst ``Nat.succ) a
def big := pw (lit 2) (lit 4294967296)
def thm (n : Name) (type value : Expr) : Declaration :=
  .thmDecl { name := n, levelParams := [], type, value }
/-- `∀ x : Nat, body`, with `x` as `bvar 0` in `body`. -/
def allN (body : Expr) := Expr.forallE `x nat body .default
def lamN (body : Expr) := Expr.lam `x nat body .default
/-- `@id T v` -/
def idApp (ty v : Expr) := mkApp2 (mkConst ``id [Level.zero]) ty v
/-- `@eagerReduce T v` -/
def eager (ty v : Expr) := mkApp2 (mkConst ``eagerReduce [Level.zero]) ty v
/-- `@Eq.rec Nat a (fun _ _ => Nat) m b h` -/
def eqRec (a m b h : Expr) :=
  mkApp6 (mkConst ``Eq.rec [Level.one, Level.one]) nat a
    (.lam `y nat (.lam `h (eqN (a.liftLooseBVars 0 1) (.bvar 0)) nat .default) .default) m b h

run_cmd liftCoreM do
  let pow ← getConstInfo ``Nat.pow
  addDecl <| .opaqueDecl
    { name := `P, levelParams := [], type := pow.type, isUnsafe := false,
      value := .lam `m nat (.lam `n nat (lit 0) .default) .default }
  -- A harmless use of the genuine power, to import its leaf.
  addDecl <| .defnDecl
    { name := `ordPowDecl, levelParams := [], type := nat,
      value := mkApp2 (mkConst ``Nat.pow) (lit 2) (lit 4294967296), hints := .regular 1,
      safety := .safe }
  let x := Expr.bvar 0
  -- Eager mode on an open comparison: `infer_app` compares `succ x = succ x` with
  -- `Nat.add x 1 = succ x` with `m_eager_reduce` set, which evaluates `Nat.add x 1`.
  let ty := eqN (add x (lit 1)) (succ x)
  addDecl <| thm `ordEager (allN ty)
    (lamN (idApp ty (eager (eqN (succ x) (succ x)) (reflN (succ x)))))
  -- The same comparison as `revFreeVar`, under `eagerReduce`: eager mode evaluates the power.
  let lhs := add big (succ x)
  let ty := eqN lhs (succ (add big x))
  addDecl <| thm `ordEagerBig (allN ty) (lamN (idApp ty (eager (eqN lhs lhs) (reflN lhs))))
  -- Outside eager mode: an open argument comparison with the genuine power.
  let gbig := mkApp2 (mkConst ``Nat.pow) (lit 2) (lit 4294967296)
  let glhs := add gbig (succ x)
  let gty := eqN glhs (succ (add gbig x))
  addDecl <| thm `ordOpenArg (allN gty) (lamN (idApp gty (reflN glhs)))
  -- A K-like recursor stuck on a free variable: the kernel's `to_cnstr_when_K` comparison
  -- of `x = y` with `x = x` fails, and `whnf` of the major is the variable.
  let hyp (body : Expr) :=
    Expr.forallE `x nat (.forallE `y nat (.forallE `h (eqN (.bvar 1) (.bvar 0)) body .default) .default) .default
  let lam3 (body : Expr) :=
    Expr.lam `x nat (.lam `y nat (.lam `h (eqN (.bvar 1) (.bvar 0)) body .default) .default) .default
  let l := eqRec (.bvar 2) (lit 0) (.bvar 1) (.bvar 0)
  let r := eqRec (.bvar 2) (add (lit 0) (lit 0)) (.bvar 1) (.bvar 0)
  addDecl <| thm `ordEqRec (hyp (eqN l r)) (lam3 (reflN l))
  -- The same with the major's equation `P 2 2^32 = 0`. With the genuine power the kernel's
  -- `to_cnstr_when_K` compares `0` with the power and refuses; K does not mirror it.
  let hb := Expr.forallE `h (eqN big (lit 0))
  let lb := Expr.lam `h (eqN big (lit 0))
  let l := eqRec big (lit 0) (lit 0) (.bvar 0)
  let r := eqRec big (add (lit 0) (lit 0)) (lit 0) (.bvar 0)
  addDecl <| thm `ordEqRecBig (hb (eqN l r) .default) (lb (reflN l) .default)
  -- A theorem whose body the kernel's `whnf` evaluates the power in.
  let motive := Expr.lam `_ nat (eqN (lit 0) (.bvar 2)) .default
  let step := Expr.lam `n nat (.lam `ih (eqN (lit 0) (.bvar 2)) (.bvar 0) .default) .default
  let body := mkApp4 (mkConst ``Nat.rec [Level.zero]) motive (.bvar 0) step big
  addDecl <| thm `ordThmBody
    (Expr.forallE `y nat (.forallE `h (eqN (lit 0) (.bvar 0)) (eqN (lit 0) (.bvar 1)) .default) .default)
    (Expr.lam `y nat (.lam `h (eqN (lit 0) (.bvar 0)) body .default) .default)
  -- A K-like recursor whose major is an application of that theorem. The kernel's
  -- `to_cnstr_when_K` fails (`0 = y` against `0 = 0`), and its `whnf` of the major unfolds the
  -- theorem; with the genuine power that refuses. K never unfolds a theorem.
  let major := mkApp2 (mkConst `ordThmBody) (.bvar 1) (.bvar 0)
  let l := eqRec (lit 0) (lit 1) (.bvar 1) major
  let r := eqRec (lit 0) (add (lit 0) (lit 1)) (.bvar 1) major
  let hy (body : Expr) :=
    Expr.forallE `y nat (.forallE `h (eqN (lit 0) (.bvar 0)) body .default) .default
  let ly (body : Expr) :=
    Expr.lam `y nat (.lam `h (eqN (lit 0) (.bvar 0)) body .default) .default
  addDecl <| thm `ordThmMajor (hy (eqN l r)) (ly (reflN l))
  -- A reduced side with a free variable that the reduction drops: once lazy delta has
  -- unfolded `ordDrop`, both compared terms are closed and the kernel evaluates the power.
  addDecl <| .defnDecl
    { name := `ordDrop, levelParams := [], type := .forallE `n nat nat .default,
      value := .lam `n nat (mkApp2 (mkConst ``id [Level.one]) nat big) .default,
      hints := .regular 100, safety := .safe }
  let dropped := mkApp (mkConst `ordDrop) x
  addDecl <| thm `ordDropFvar (allN (eqN dropped big)) (lamN (reflN dropped))

-- One-constructor recursors and quotient eliminators stuck on a free variable, and a
-- recursor application without its major premise.
theorem ordAndRec (a b : Prop) (h : a ∧ b) :
    @And.rec a b (fun _ => Nat) (fun _ _ => 0) h = @And.rec a b (fun _ => Nat) (fun _ _ => 0 + 0) h :=
  rfl

theorem ordAccRec (r : Nat → Nat → Prop) (x : Nat) (h : Acc r x) :
    @Acc.rec Nat r (fun _ _ => Nat) (fun _ _ _ => 0) x h
      = @Acc.rec Nat r (fun _ _ => Nat) (fun _ _ _ => 0 + 0) x h :=
  rfl

theorem ordQuotLift (r : Nat → Nat → Prop) (f : Nat → Nat) (c : ∀ a b, r a b → f a = f b)
    (q : Quot r) : Quot.lift f c q = Quot.lift (fun a => f a + 0) c q :=
  rfl

theorem ordPartialRec :
    (@Nat.rec (fun _ => Nat) 0 (fun _ ih => ih) : Nat → Nat)
      = @Nat.rec (fun _ => Nat) (0 + 0) (fun _ ih => ih) :=
  rfl
