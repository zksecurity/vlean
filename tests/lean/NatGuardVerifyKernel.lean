import Lean
open Lean Elab Command Meta

/-! Kernel verdicts (Lean 4.36.0) for the declarations of `NatGuardVerify.lean`, stated with the
genuine `Nat.pow` and the genuine definitions. Every declaration is sent to the kernel directly
with `addDeclCore`. Run `lean tests/lean/NatGuardVerifyKernel.lean`.

Refused for every choice of hints: (unit), (unit-delta), (eta), (K), (let), (lambda proofs).
Accepted: every helper definition, the two controls of (lambda proofs), and each declaration
with the exponent 5 in place of 4294967296. -/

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
def eqT (l : Level) (ty a b : Expr) := mkApp3 (mkConst ``Eq [l]) ty a b
def reflT (l : Level) (ty a : Expr) := mkApp2 (mkConst ``Eq.refl [l]) ty a
def eqN (a b : Expr) := eqT Level.one nat a b
def reflN (a : Expr) := reflT Level.one nat a
def punit := mkConst ``PUnit [Level.one]
def star := mkConst ``PUnit.unit [Level.one]
def tru := mkConst ``True
def triv := mkConst ``True.intro
def pw (a b : Expr) := mkApp2 (mkConst ``Nat.pow) a b
def defn (n : Name) (type value : Expr) (hints : ReducibilityHints := .regular 1) : Declaration :=
  .defnDecl { name := n, levelParams := [], type, value, hints, safety := .safe }
def arrow (a b : Expr) := Expr.forallE `n a b .default
def motive := Expr.lam `_ nat nat .default
def step := Expr.lam `n nat (.lam `ih nat (.bvar 0) .default) .default
def natRec (z major : Expr) := mkApp4 (mkConst ``Nat.rec [Level.one]) motive z step major
def recAt (l : Level) (ty z major : Expr) :=
  mkApp4 (mkConst ``Nat.rec [l]) (.lam `_ nat ty .default) z
    (.lam `n nat (.lam `ih ty (.bvar 0) .default) .default) major
def eqRec (a m b h : Expr) :=
  mkApp6 (mkConst ``Eq.rec [Level.one, Level.one]) nat a
    (.lam `y nat (.lam `h (eqN (a.liftLooseBVars 0 1) (.bvar 0)) nat .default) .default) m b h
def idApp (ty v : Expr) := mkApp2 (mkConst ``id [Level.zero]) ty v
def hintKinds : List (ReducibilityHints × String) :=
  [(.regular 1, "regular 1"), (.regular 1000, "regular 1000"), (.abbrev, "abbrev"), (.opaque, "opaque")]

/-- Every target with exponent `e`; `tag` distinguishes the names. -/
def all (e : Nat) (tag : String) : CommandElabM Unit := do
  let nm (s : String) := Name.mkSimple s!"{s}_{tag}"
  let big := pw (lit 2) (lit e)
  let big3 := pw (lit 3) (lit e)
  -- (unit)
  let fty := arrow nat punit
  let fb (a : Expr) := mkApp (.bvar 0) a
  for (h, ht) in hintKinds do
    tryAdd s!"[{tag}] (unit) ∀ f : Nat → PUnit, f (2^e) = f (3^e) [own hints {ht}]" <|
      defn (nm s!"unit{ht.replace " " ""}")
        (.forallE `f fty (eqT Level.one punit (fb big) (fb big3)) .default)
        (.lam `f fty (reflT Level.one punit (fb big)) .default) h
  -- (unit-delta) and (eta), under each hint kind of the helper definition
  let uty := arrow nat punit
  let nn := arrow nat nat
  let fty2 := arrow nat nn
  for (h, ht) in hintKinds do
    let t := s!"{tag}_{ht.replace " " ""}"
    let ug := Name.mkSimple s!"Ug_{t}"
    tryAdd s!"[{tag}] def Ug ({ht})" (keep := true) <|
      defn ug uty (.lam `n nat (recAt Level.one punit star (.bvar 0)) .default) h
    let u := mkApp (mkConst ug) big
    tryAdd s!"[{tag}] (unit-delta) Ug (2^e) = PUnit.unit [Ug {ht}]" <|
      defn (Name.mkSimple s!"unitDelta_{t}") (eqT Level.one punit u star) (reflT Level.one punit u)
    let fg := Name.mkSimple s!"Fg_{t}"
    tryAdd s!"[{tag}] def Fg ({ht})" (keep := true) <|
      defn fg fty2
        (.lam `n nat (recAt Level.one nn (.lam `z nat (.bvar 0) .default) (.bvar 0)) .default) h
    let fq := mkApp (mkConst fg) big
    let expanded := Expr.lam `z nat (mkApp (mkApp (mkConst fg) big) (.bvar 0)) .default
    tryAdd s!"[{tag}] (eta) (fun z => Fg (2^e) z) = Fg (2^e) [Fg {ht}]" <|
      defn (Name.mkSimple s!"etaDelta_{t}") (eqT Level.one nn expanded fq) (reflT Level.one nn fq)
  -- (K)
  let b := pw (lit 0) (lit 1)
  let hty := eqN (lit 0) b
  let x := natRec (lit 0) big
  let l := eqRec (lit 0) x b (.bvar 1)
  let r := eqRec (lit 0) x b (.bvar 0)
  tryAdd s!"[{tag}] (K) ∀ h h' : 0 = 0^1, Eq.rec (Nat.rec 0 s (2^e)) h = Eq.rec (Nat.rec 0 s (2^e)) h'" <|
    defn (nm "kReduces")
      (.forallE `h hty (.forallE `h' hty (eqN l r) .default) .default)
      (.lam `h hty (.lam `h' hty (reflN l) .default) .default)
  -- (let)
  let v := natRec (lit 0) big
  let body := idApp (eqN (.bvar 0) v) (reflN (.bvar 0))
  tryAdd s!"[{tag}] (let) let x := Nat.rec 0 s (2^e); (id rfl : x = Nat.rec 0 s (2^e))" <|
    defn (nm "let") (eqN v v) (.letE `x nat v body false)
  -- (lambda proofs)
  let tt := arrow tru tru
  let lamBig := Expr.lam `h tru (recAt Level.zero tru triv big) .default
  let lamTriv := Expr.lam `h tru triv .default
  let ct := nm "cT"
  tryAdd s!"[{tag}] opaque cT : True → True" (keep := true) <|
    .opaqueDecl { name := ct, levelParams := [], type := tt, isUnsafe := false,
                  value := .lam `h tru triv .default }
  tryAdd s!"[{tag}] (lambda control A) (fun h => Nat.rec trivial s (2^e)) = cT" <|
    defn (nm "lamA") (eqT Level.zero tt lamBig (mkConst ct)) (reflT Level.zero tt lamBig)
  tryAdd s!"[{tag}] (lambda control B) (fun h => trivial) = cT" <|
    defn (nm "lamB") (eqT Level.zero tt lamTriv (mkConst ct)) (reflT Level.zero tt lamTriv)
  tryAdd s!"[{tag}] (lambda proofs) (fun h => Nat.rec trivial s (2^e)) = (fun h => trivial)" <|
    defn (nm "lam") (eqT Level.zero tt lamBig lamTriv) (reflT Level.zero tt lamBig)

run_cmd all 4294967296 "big"
run_cmd all 5 "small"

/-- (prefix): two definitions with the same body, under every pair of hint kinds. -/
def prefixes (e : Nat) (tag : String) : CommandElabM Unit := do
  let big := pw (lit 2) (lit e)
  let nn := arrow nat nat
  let fty2 := arrow nat nn
  let zz := mkApp2 (mkConst ``Nat.add) (lit 0) (lit 0)
  let partialRec := Expr.lam `x nat (mkApp3 (mkConst ``Nat.rec [Level.one]) motive (.bvar 0) step) .default
  let mut i := 0
  for (hd, hdt) in hintKinds do
    for (he, het) in hintKinds do
      i := i + 1
      let d := Name.mkSimple s!"Dg_{tag}_{i}"
      let g := Name.mkSimple s!"Eg_{tag}_{i}"
      let env ← getEnv
      match env.addDeclCore 0 1000 (defn d fty2 partialRec hd) none with
      | .ok env' => setEnv env'
      | .error _ => logInfo m!"[{tag}] def Dg REJECTED"
      let env ← getEnv
      match env.addDeclCore 0 1000 (defn g fty2 partialRec he) none with
      | .ok env' => setEnv env'
      | .error _ => logInfo m!"[{tag}] def Eg REJECTED"
      let dg (a b : Expr) := mkApp2 (mkConst d) a b
      let eg (a b : Expr) := mkApp2 (mkConst g) a b
      if i == 1 then
        tryAdd s!"[{tag}] (prefix control) Dg 0 = Eg (0+0)" <|
          defn (Name.mkSimple s!"prefixCtl_{tag}")
            (eqT Level.one nn (mkApp (mkConst d) (lit 0)) (mkApp (mkConst g) zz))
            (reflT Level.one nn (mkApp (mkConst d) (lit 0)))
        tryAdd s!"[{tag}] (prefix control) Dg 0 (2^e) = Dg (0+0) (2^e) [Dg regular]" <|
          defn (Name.mkSimple s!"prefixL_{tag}") (eqN (dg (lit 0) big) (dg zz big)) (reflN (dg (lit 0) big))
        tryAdd s!"[{tag}] (prefix control) Eg 0 (2^e) = Eg (0+0) (2^e) [Eg regular]" <|
          defn (Name.mkSimple s!"prefixR_{tag}") (eqN (eg (lit 0) big) (eg zz big)) (reflN (eg (lit 0) big))
      tryAdd s!"[{tag}] (prefix) Dg 0 (2^e) = Eg (0+0) (2^e) [Dg {hdt}, Eg {het}]" <|
        defn (Name.mkSimple s!"prefix_{tag}_{i}") (eqN (dg (lit 0) big) (eg zz big)) (reflN (dg (lit 0) big))

run_cmd prefixes 4294967296 "big"
run_cmd prefixes 5 "small"
