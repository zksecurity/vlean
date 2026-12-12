/-
The differential corpus of `vlean-conleche`: runs the real con-leche functions that the Rust
mirror copies (the K items of the nested design) on a deterministic corpus and prints one line per
case, `(case K<id> <function> (<inputs>) <result>)`. A line `(def <id> <value>)` names a value
that later inputs use as `(ref <id>)`.

Run from `fv/`: `lake env lean --run ../crates/vlean-conleche/tests/lean/Corpus.lean`.
Outside the trusted import closure: nothing under `fv/` imports it.

Names are encoded as the mirror represents them: a constant is `num anonymous slot`, a level
parameter `num anonymous position`, printed as the number; `anon` is the anonymous name.
-/
import Lean
import ConLeche.Kernel.Install
import ConLeche.Kernel.FEnv
import ConLeche.Kernel.Inductives.GenRec
import ConLeche.Kernel.Inductives.ClassRead
import ConLeche.Kernel.Inductives.RecCheck
import ConLeche.Kernel.Inductives.StreamRecs
import ConLeche.Kernel.Inductives.BlockRec
import ConLeche.Kernel.Inductives.IotaEq
import ConLeche.Kernel.Inductives.IotaRead
import ConLeche.Kernel.Inductives.BlockInstall
import ConLeche.Kernel.Inductives.Positivity
import ConLeche.Kernel.Inductives.StructParts
import ConLeche.Verify.Inductives.PosDeriv
import ConLeche.Complete.PosDerivComplete

open ConLeche

namespace Fx

/-! ## Serialization -/

def cn (k : Nat) : Name := .num .anonymous k

def nm : Name → String
  | .anonymous => "anon"
  | .num .anonymous k => toString k
  | n => "(badname " ++ toString (repr n) ++ ")"

def sl (xs : List String) : String := "[" ++ " ".intercalate xs ++ "]"
def sp (tag : String) (xs : List String) : String := "(" ++ " ".intercalate (tag :: xs) ++ ")"

def lv : Level → String
  | .zero => "z"
  | .succ u => sp "s" [lv u]
  | .max a b => sp "max" [lv a, lv b]
  | .imax a b => sp "imax" [lv a, lv b]
  | .param n => sp "p" [nm n]

def ex : Expr → String
  | .bvar i => sp "bv" [toString i]
  | .fvar i t => sp "fv" [toString i, ex t]
  | .sort u => sp "sort" [lv u]
  | .const n us => sp "c" [nm n, sl (us.map lv)]
  | .app f a => sp "app" [ex f, ex a]
  | .lam t b => sp "lam" [ex t, ex b]
  | .forallE t b => sp "pi" [ex t, ex b]
  | .letE t v b => sp "let" [ex t, ex v, ex b]
  | .lit (.natVal n) => sp "nat" [toString n]
  | .lit (.strVal s) => sp "str" [s]
  | .proj s i e => sp "proj" [nm s, toString i, ex e]

def ls {α} (f : α → String) (xs : List α) : String := sl (xs.map f)
def op {α} (f : α → String) : Option α → String
  | none => "none"
  | some x => sp "some" [f x]
def bo (b : Bool) : String := if b then "true" else "false"
def na (n : Nat) : String := toString n
def it (i : Int) : String := toString i
def t2 {α β} (f : α → String) (g : β → String) (p : α × β) : String := sp "t" [f p.1, g p.2]
def t3 {α β γ} (f : α → String) (g : β → String) (h : γ → String) (p : α × β × γ) : String :=
  sp "t" [f p.1, g p.2.1, h p.2.2]
def er {α} (f : α → String) : Except CheckError α → String
  | .ok x => sp "ok" [f x]
  | .error (.invalid _) => "(err invalid)"
  | .error (.internal _) => "(err internal)"
  | .error (.notImplemented _) => "(err notimpl)"

def cv (c : ConstantVal) : String := sp "cv" [nm c.name, ls nm c.levelParams, ex c.type]
def caps (c : IndCaps) : String :=
  sp "caps" [bo c.eta, ls nm c.all, na c.nparams, na c.nIdx, ls nm c.ctors, bo c.neverZero]
def fire : RecRuleFire → String
  | .plain => "plain"
  | .nested l p => sp "nested" [ls lv l, ls ex p]
  | .levels l => sp "levels" [ls lv l]
def rule (r : RecRule) : String := sp "rule" [nm r.ctor, na r.nfields, fire r.fire, ex r.rhs]
def hint : ReducibilityHint → String
  | .opaque => "opaque"
  | .abbrev => "abbrev"
  | .regular h => sp "regular" [na h]
def ci : ConstantInfo → String
  | .axiomInfo v => sp "axiom" [cv v]
  | .defnInfo v e h => sp "defn" [cv v, ex e, hint h]
  | .thmInfo v => sp "thm" [cv v]
  | .indInfo v c => sp "ind" [cv v, caps c]
  | .ctorInfo v p f i => sp "ctor" [cv v, na p, na f, nm i]
  | .recInfo v m r k rs => sp "rec" [cv v, na m, na r, bo k, ls rule rs]
def tbl (t : ProjTable) : String :=
  sp "table" [nm t.structName, ls nm t.levelParams, na t.numParams, nm t.ctor, na t.numFields,
    ls ex t.bodies.toList]
def envS (e : Env) : String := sp "env" [ls ci e.consts, ls tbl e.tables]
def key (k : NestKey) : String := sp "key" [nm k.cname, ls lv k.lvls, ls ex k.ds]
def hole (h : NestHole) : String := sp "hole" [key h.key, na h.base, na h.nIdx]
def nf (n : NestCtorNf) : String := sp "ctornf" [nm n.ctor, ls lv n.lvls, ls ex n.ds, ex n.ty]
def ckey (k : ClassKey) : String := sp "ckey" [nm k.ind, ls lv k.lvls, ls ex k.ds]
def slot : ClassSlot → String
  | .motive k => sp "motive" [ckey k]
  | .minor c n ihs => sp "minor" [na c, nm n, ls (t2 na na) ihs]
def cread (r : ClassRead) : String := sp "cread" [ls slot r.slots, ls na r.recCls]
def maj (m : TargetMajor) : String :=
  sp "major" [nm m.ind, ls lv m.lvls, ls ex m.ds, na m.nPc, na m.nIdx, ls (t2 cv na) m.ctors,
    op na m.member, ls nf m.nfs, ls ex m.pfvs]
def mem (m : MemberShape) : String :=
  sp "member" [cv m.cvT, cv m.declared, na m.nIdx, ls (t2 cv na) m.ctors]
def recS (r : RecShape) : String :=
  sp "recshape" [cv r.cvR, na r.rP, na r.mI, na r.tgt, ls rule r.rules, bo r.isK]
def blk (p : BlockShape) : String :=
  sp "block" [ls mem p.members, ls recS p.recs, na p.nP, nm p.elim, lv p.resSort, bo p.large,
    bo p.isProp]
def field : ClassField → String
  | .ordinary => "ordinary"
  | .recursive c t => sp "recursive" [na c, na t]
def cctor (c : ClassCtor) : String :=
  sp "cctor" [cv c.cv, na c.nF, ls field c.kinds, ex c.tyD, ex c.tyN]
def gen (g : ClassGen) : String :=
  sp "gen" [na g.nP, ls ex g.params, ls maj g.cls, ls ex g.formerTys, ls slot g.slots,
    ls (ls cctor) g.ctors, lv g.elim, ls ex g.pre]
def parts (p : IotaParts) : String :=
  sp "parts" [ls ex p.fieldDoms, ls ex p.idx, ls lv p.us, ls ex p.params]
def pw : PropWhen → String
  | .never => "never"
  | .ifAllZero ps => sp "ifallzero" [ls nm ps]

/-! ## Output -/

def emit (k f : String) (args : List String) (res : String) : IO Unit :=
  IO.println ("(case " ++ k ++ " " ++ f ++ " " ++ sp "args" args ++ " " ++ res ++ ")")

def define (id v : String) : IO Unit := IO.println (sp "def" [id, v])

/-! ## A deterministic generator -/

abbrev M := StateT Nat IO

def rnd (n : Nat) : M Nat := modifyGet fun s =>
  let s' := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
  ((s' / 8589934592) % (max n 1), s')

def pick {α} [Inhabited α] (xs : List α) : M α := do return xs[← rnd xs.length]!

def gLevel : Nat → M Level
  | 0 => do
    match ← rnd 4 with
    | 0 => pure .zero
    | 1 => pure (.succ .zero)
    | _ => pure (.param (cn (← rnd 3)))
  | d + 1 => do
    match ← rnd 8 with
    | 0 => pure .zero
    | 1 => pure (.param (cn (← rnd 3)))
    | 2 | 3 => pure (.succ (← gLevel d))
    | 4 | 5 => pure (.max (← gLevel d) (← gLevel d))
    | _ => pure (.imax (← gLevel d) (← gLevel d))

def gLevels : M (List Level) := do
  match ← rnd 3 with
  | 0 => pure []
  | 1 => pure [← gLevel 1]
  | _ => pure [← gLevel 1, ← gLevel 1]

/-- Constant slots `1000 … 1003`. -/
def gConst : M Name := do pure (cn (1000 + (← rnd 4)))

def gLeaf : M Expr := do
  match ← rnd 9 with
  | 0 | 1 => pure (.bvar (← rnd 4))
  | 2 | 3 => pure (.fvar (← rnd 4) (.sort .zero))
  | 4 | 5 => pure (.const (← gConst) (← gLevels))
  | 6 => pure (.sort (← gLevel 1))
  | 7 => pure (.lit (.natVal (← rnd 3)))
  | _ => pure (.lit (.strVal "s"))

def gExpr : Nat → M Expr
  | 0 => gLeaf
  | d + 1 => do
    match ← rnd 14 with
    | 0 | 1 => gLeaf
    | 2 | 3 | 4 => pure (.app (← gExpr d) (← gExpr d))
    | 5 => pure (.lam (← gExpr d) (← gExpr d))
    | 6 | 7 => pure (.forallE (← gExpr d) (← gExpr d))
    | 8 => pure (.letE (← gExpr d) (← gExpr d) (← gExpr d))
    | 9 => pure (.proj (← gConst) (← rnd 2) (← gExpr d))
    | 10 | 11 => pure (.fvar (← rnd 4) (← gExpr d))
    | _ => pure (.sort (← gLevel 2))

def gList {α} (g : M α) (n : Nat) : M (List α) := do
  let k ← rnd (n + 1)
  let mut out := []
  for _ in [0:k] do out := out ++ [← g]
  pure out

/-- A `∀`-telescope of up to `n` binders over a random body. -/
def gPis (n d : Nat) : M Expr := do
  let k ← rnd (n + 1)
  let mut e ← gExpr d
  for _ in [0:k] do e := .forallE (← gExpr d) e
  pure e

def gLams (n d : Nat) : M Expr := do
  let k ← rnd (n + 1)
  let mut e ← gExpr d
  for _ in [0:k] do e := .lam (← gExpr d) e
  pure e

/-- A spine `c.{us} (fvar b) … (fvar (b+n-1))`, sometimes perturbed. -/
def gPh (b n : Nat) : M Expr := do
  let c ← gConst
  let us ← gLevels
  let mut e : Expr := .const c us
  for j in [0:n] do
    let arg ← match ← rnd 8 with
      | 0 => pure (.fvar (b + j + 1) (.sort .zero))
      | 1 => gLeaf
      | _ => pure (.fvar (b + j) (← if (← rnd 2) == 0 then pure (.sort .zero) else gLeaf))
    e := .app e arg
  pure e

/-- An expression that mentions whole spines `gPh` among random parts. -/
def gWithPh (b n : Nat) : Nat → M Expr
  | 0 => do if (← rnd 2) == 0 then gPh b n else gLeaf
  | d + 1 => do
    match ← rnd 6 with
    | 0 => gPh b n
    | 1 => pure (.app (← gWithPh b n d) (← gWithPh b n d))
    | 2 => pure (.forallE (← gWithPh b n d) (← gWithPh b n d))
    | 3 => pure (.lam (← gWithPh b n d) (← gWithPh b n d))
    | 4 => pure (.fvar (← rnd 4) (← gPh b n))
    | _ => gExpr d

/-- A level and an equivalent variant (sometimes): for `lvlEq` and `isEquiv`. -/
def gLevelPair : M (Level × Level) := do
  let l ← gLevel 3
  match ← rnd 4 with
  | 0 => pure (l, l)
  | 1 => pure (l, .max l l)
  | 2 => pure (l, Level.simplify l)
  | _ => pure (l, ← gLevel 3)

def bump : Expr → M Expr
  | .sort u => do pure (.sort (← if (← rnd 2) == 0 then pure (.max u u) else gLevel 2))
  | .const n us => do pure (.const n (← us.mapM fun u => do
      if (← rnd 2) == 0 then pure (.max u .zero) else pure u))
  | .app f a => do pure (.app (← bump f) (← bump a))
  | .lam t b => do pure (.lam (← bump t) (← bump b))
  | .forallE t b => do pure (.forallE (← bump t) (← bump b))
  | .letE t v b => do pure (.letE (← bump t) (← bump v) (← bump b))
  | .proj s i e => do pure (.proj s (← if (← rnd 5) == 0 then pure (i + 1) else pure i) (← bump e))
  | e => pure e

def fvTable (xs : List (Nat × Expr)) (i : Nat) : Option Expr := (xs.find? (·.1 == i)).map (·.2)
def fvTableS (xs : List (Nat × Expr)) : String := ls (t2 na ex) xs

end Fx

namespace Fx
/-- A case's coarse shape: the function, the leading characters of each input and of the result,
with numbers erased. -/
def shapeOf (f : String) (args : List String) (res : String) : String :=
  let coarse (n : Nat) (x : String) : String :=
    String.ofList ((x.toList.map fun ch => if ch.isDigit then '#' else ch).take n)
  " ".intercalate (f :: coarse 8 res :: args.map (coarse 4))

open Expr in
/-- The expression, level and term-helper functions on random inputs. Per function the first
`base` cases are kept, then up to `extra` more that each show a new shape, so that the corpus
stays small and varied. -/
def randomCases (n base extra : Nat) (seen : IO.Ref (Std.HashMap String Nat)) : M Unit := do
  let out (k f : String) (args : List String) (res : String) : M Unit := do
    let key := shapeOf f args res
    let m ← seen.get
    let total := m.getD f 0
    let fresh := !m.contains key
    if total < base || (fresh && total < base + extra) then
      seen.modify fun m => (m.insert key 1).insert f (total + 1)
      emit k f args res
  for _ in [0:n] do
    let e ← gExpr 2
    let v ← gExpr 1
    let d ← rnd 4
    out "K1" "instantiate1" [ex e, ex v, na d] (ex (e.instantiate1 v d))
    let vs ← gList (gExpr 1) 3
    out "K2" "instantiateList" [ex e, ls ex vs, na d] (ex (e.instantiateList vs d))
    let a ← rnd 3
    out "K3" "liftLooseBVars" [na a, na d, ex e] (ex (Expr.liftLooseBVars a d e))
    out "K4" "instantiateLift" [ex e, ls ex vs, na d] (ex (e.instantiateLift vs d))
    out "K5" "dropVars" [na a, ex e] (ex (e.dropVars a))
    let k ← rnd 3
    out "K6" "abstract1" [ex e, na d, na k] (ex (e.abstract1 d k))
    let doms ← gList (gExpr 2) 3
    let i ← rnd 4
    out "K7" "closeTelescope" [ls ex doms, na i, ex e] (ex (closeTelescope doms i e))
    out "K8" "closeLams" [ls ex doms, na i, ex e] (ex (closeLams doms i e))
    let t ← gPis 3 2
    let m ← rnd 4
    out "K9" "openPisAtFvars" [na m, ex t, na i] (op (t2 (ls ex) ex) (openPisAtFvars m t i))
    out "K10" "stripPis" [na m, ex t] (op (t2 (ls ex) ex) (t.stripPis m))
    let l ← gLams 3 2
    out "K10" "stripLams" [na m, ex l] (op (t2 (ls ex) ex) (l.stripLams m))
    out "K11" "piResult" [ex t] (ex t.piResult)
    out "K11" "piBinders" [ex t] (t2 (ls ex) ex t.piBinders)
    out "K12" "getAppFn" [ex e] (ex e.getAppFn)
    out "K12" "getAppArgs" [ex e] (ls ex e.getAppArgs)
    out "K12" "mkAppN" [ex v, ls ex vs] (ex (Expr.mkAppN v vs))
    out "K13" "fvarTypeD" [ex e] (ex e.fvarTypeD)
    out "K14" "looseBVarsBounded" [na d, ex e] (bo (e.looseBVarsBounded d))
    out "K14" "hasFvar" [ex e] (bo e.hasFvar)
    out "K15" "bvarB" [ex e] (na e.bvarB)
    out "K15" "fvarB" [ex e] (na e.fvarB)
    out "K16" "depth" [ex e] (na e.depth)
    out "K16" "whnfWalkFuel" [ex e] (na (whnfWalkFuel e))
    let tab ← gList (do pure (← rnd 4, ← gExpr 1)) 3
    out "K17" "replaceFVars" [fvTableS tab, ex e] (ex (e.replaceFVars (fvTable tab)))
    out "K18" "eraseFVarTys" [ex e] (ex e.eraseFVarTys)
    let names ← gList gConst 2
    let lo ← rnd 3
    let hi ← rnd 5
    out "K19" "nestOcc" [ls nm names, na lo, na hi, ex e] (bo (e.nestOcc names lo hi))
    let j ← rnd 3
    out "K20" "structUsedLater" [ex t, na m, na j] (bo (structUsedLater t m j))
    out "K20" "hasLooseBVarB" [na d, ex e] (bo (e.hasLooseBVarB d))
    out "K21" "formerResSort" [ex t] (op lv (formerResSort t))
    let lps ← gList (do pure (cn (← rnd 3))) 2
    let c : ConstantVal := ⟨cn 1000, lps, t⟩
    out "K21" "formerDefHeaded" [cv c] (bo (formerDefHeaded c))
    let us ← gList (gLevel 1) 3
    out "K22" "instantiateLevelParams" [ls nm lps, ls lv us, ex e]
      (ex (e.instantiateLevelParams lps us))
    out "K23" "allLevelParamsDefined" [ls nm lps, ex e] (bo (e.allLevelParamsDefined lps))
    out "K24" "nodup" [ls nm (lps ++ names)] (bo (Name.nodup (lps ++ names)))
    let e2 ← if (← rnd 3) == 0 then gExpr 3 else bump e
    out "K25" "lvlEq" [ex e, ex e2] (bo (e.lvlEq e2))
    -- fvar annotations that differ only by equivalent levels are different terms
    let (u1, u2) ← gLevelPair
    let fa : Expr := .fvar d (.sort u1)
    let fb : Expr := .fvar d (.sort u2)
    out "K25" "lvlEq" [ex fa, ex fb] (bo (fa.lvlEq fb))
    let xs ← gList (gExpr 2) 2
    let ys ← if (← rnd 3) == 0 then gList (gExpr 2) 2 else xs.mapM bump
    out "K26" "listRel" [ls ex xs, ls ex ys] (bo (listRel Expr.lvlEq xs ys))
    out "K27" "instPisWith" [ls ex vs, ex t] (op ex (instPisWith vs t))
    out "K28" "targetPiDomsWith" [ls ex vs, ex t] (op (ls ex) (targetPiDomsWith vs t))
    out "K29" "abstractPrefix" [na m, na k, ex e] (ex (e.abstractPrefix m k))
    out "K56" "wscopedB" [na d, ex e] (bo (e.wscopedB d))
    -- levels
    let l1 ← gLevel 3
    let (p1, p2) ← gLevelPair
    let ks ← gList (do pure (cn (← rnd 3))) 2
    let lvs ← gList (gLevel 1) 2
    out "K30" "subst" [ls nm ks, ls lv lvs, lv l1] (lv (Level.subst ks lvs l1))
    out "K23" "allParamsDefined" [ls nm ks, lv l1] (bo (Level.allParamsDefined ks l1))
    out "K31" "combining" [lv (Level.simplify l1), lv (Level.simplify p2)]
      (lv (Level.combining (Level.simplify l1) (Level.simplify p2)))
    out "K31" "simplify" [lv l1] (lv (Level.simplify l1))
    let fuel ← pick [0, 1, 2, 3, 5, 8, 10000]
    let diff : Int := (← rnd 5 : Nat) - 2
    let (sa, sb) := (Level.simplify p1, Level.simplify p2)
    out "K32" "leqCore" [na fuel, lv sa, lv sb, it diff] (op bo (Level.leqCore fuel sa sb diff))
    out "K32" "rest" [na fuel, lv sa, lv sb, it diff] (op bo (Level.rest fuel sa sb diff))
    out "K32" "imaxRules" [na fuel, lv p1, lv p2, it diff] (op bo (Level.imaxRules fuel p1 p2 diff))
    let pp := cn (← rnd 3)
    out "K32" "byCases" [na fuel, nm pp, lv p1, lv p2, it diff]
      (op bo (Level.byCases fuel pp p1 p2 diff))
    out "K33" "leq" [lv p1, lv p2] (op bo (Level.leq p1 p2))
    out "K34" "isEquiv" [lv p1, lv p2] (op bo (Level.isEquiv p1 p2))
    let qs ← gList (gLevel 2) 2
    let rs ← if (← rnd 2) == 0 then pure (qs.map (.max · .zero)) else gList (gLevel 2) 2
    out "K35" "isEquivList" [ls lv qs, ls lv rs] (op bo (Level.isEquivList qs rs))
    out "K36" "isNeverZero" [lv l1] (bo (Level.isNeverZero l1))
    out "K86" "zeronessOf" [lv l1] (pw (Level.zeronessOf l1))
    -- whole-application helpers
    let b ← rnd 3
    let w ← rnd 3
    let ph ← gPh b w
    out "K48" "phApp" [na b, ex ph, na w] (op (t2 nm (ls lv)) (ph.phApp? b w))
    let gnames ← gList gConst 2
    let gus ← gLevels
    let sub := nestCanonSub gnames gus w
    let subS := sp "canonsub" [ls nm gnames, ls lv gus, na w]
    out "K48" "appHole" [subS, na b, na w, ex ph] (op ex (ph.appHole? sub b w))
    let wp ← gWithPh b w 3
    out "K49" "replaceApps" [subS, na b, na w, ex wp] (ex (wp.replaceApps sub b w))
    out "K50" "nestPhs" [na w] (ls ex (nestPhs w))
    let c0 ← gConst
    out "K50" "nestCanonSub" [ls nm gnames, ls lv gus, na w, nm c0, ls lv gus]
      (op ex (sub c0 gus))
    let cty ← do
      let mut e ← gWithPh 0 w 2
      for _ in [0:(← rnd 3) + w] do e := .forallE (← gExpr 1) e
      pure e
    out "K50" "nestCanonCrest" [ls nm gnames, ls lv gus, na w, ex cty]
      (op ex (nestCanonCrest gnames gus w cty))
    let ds ← gList (gExpr 1) 2
    let hs ← gList (gExpr 1) 2
    out "K51" "nestKeyMap" [ls ex ds, ls ex hs, na i] (op ex (nestKeyMap ds hs i))
    out "K51" "nestCrest" [ls nm gnames, ls lv gus, ls ex ds, ls ex hs, ex cty]
      (op ex (nestCrest gnames gus ds hs cty))
    out "K52" "nestResHead" [ex e] (bo (nestResHead e))
    out "K54" "piDomsOcc" [ls nm names, na lo, na hi, na m, ex t] (bo (t.piDomsOcc names lo hi m))
    out "K66" "targetCanonParams" [ls ex vs, ex e] (ex (targetCanonParams vs e))
    out "K67" "targetAbs" [ls nm gnames, ls lv gus, ls ex hs, ex wp]
      (ex (targetAbs gnames gus hs wp))
    out "K67" "targetHoles" [ls ex ds, na i] (ls ex (targetHoles ds i))
    out "K80" "structElimLevel" [nm pp, bo (b == 0)] (lv (structElimLevel pp (b == 0)))
    out "K90" "structProjPs" [na m] (ls ex (structProjPs m))
    out "K90" "structProjArgP" [nm c0, na j] (ex (structProjArgP c0 j))
    out "K90" "structProjBodiesGo" [nm c0, ls ex vs, na m, na j, ex t]
      (op (ls ex) (structProjBodiesGo c0 vs m j t))
    out "K90" "structProjBodies" [nm c0, na j, na m, ex t]
      (op (ls ex) ((structProjBodies c0 j m t).map Array.toList))
    out "K92" "piTele" [ex t] (t2 na ex t.piTele)
    let pre ← gList (gPis 2 1) 4
    out "K91" "motiveLevel" [ls ex pre, na j, ex e] (op lv (motiveLevel? pre j e))
    out "K92" "minorsOf" [ls ex pre, na j] (ls na (minorsOf pre j))
    out "K86" "piDomsMentionAny" [ls nm names, ex t] (bo (t.piDomsMentionAny names))
    out "K86" "mentionsAnyConst" [ls nm names, ex e] (bo (e.mentionsAnyConst names))

end Fx

namespace Fx

/-! ## Blocks elaborated by Lean, converted -/

def declsSrc : String := "
inductive N where
  | zero : N
  | succ : N → N
inductive L (α : Type u) where
  | nil : L α
  | cons : α → L α → L α
inductive V (α : Type) : Nat → Type where
  | nil : V α 0
  | cons {n : Nat} : α → V α n → V α (n + 1)
inductive POr (a b : Prop) : Prop where
  | inl : a → POr a b
  | inr : b → POr a b
inductive PAnd (a b : Prop) : Prop where
  | intro : a → b → PAnd a b
inductive PEq {α : Sort u} (a : α) : α → Prop where
  | refl : PEq a a
structure Pr (α β : Type) where
  fst : α
  snd : β
structure Sg (α : Type) (β : α → Type) where
  fst : α
  snd : β fst
mutual
inductive Ev : Nat → Prop where
  | zero : Ev 0
  | succ {n : Nat} : Od n → Ev (n + 1)
inductive Od : Nat → Prop where
  | succ {n : Nat} : Ev n → Od (n + 1)
end
mutual
inductive TA where
  | leaf : TA
  | node : TB → TA
inductive TB where
  | one : TA → TB
  | two : TA → TB → TB
end
structure Fs (α : Type) where
  f : Nat → α
  g : (n : Nat) → List α
inductive Wt where
  | leaf : Wt
  | node : (Nat → Wt) → Wt
inductive Rose (α : Type) where
  | node : α → List (Rose α) → Rose α
inductive T2 where
  | leaf : T2
  | node : List (Option T2) → T2
"

/-- The blocks, by their first member. -/
def blockHeads : List Lean.Name :=
  [`N, `L, `V, `POr, `PAnd, `PEq, `Pr, `Sg, `Fs, `Ev, `TA, `Wt, `Rose, `T2]

/-- Outside constants every environment carries. -/
def outside : List Lean.Name :=
  [`Nat, `Nat.zero, `Nat.succ, `List, `List.nil, `List.cons, `Option, `Option.none,
    `Option.some, `id, `Eq]

structure Names where
  consts : Std.HashMap Lean.Name Nat := {}
  lparams : Std.HashMap Lean.Name Nat := {}

abbrev C := StateT Names IO

def cName (n : Lean.Name) : C Name := do
  let s ← get
  match s.consts[n]? with
  | some k => pure (cn k)
  | none =>
    let k := 100 + s.consts.size
    set { s with consts := s.consts.insert n k }
    pure (cn k)

def lName (n : Lean.Name) : C Name := do
  let s ← get
  match s.lparams[n]? with
  | some k => pure (cn k)
  | none =>
    let k := s.lparams.size
    set { s with lparams := s.lparams.insert n k }
    pure (cn k)

def cLevel : Lean.Level → C Level
  | .zero => pure .zero
  | .succ u => do pure (.succ (← cLevel u))
  | .max a b => do pure (.max (← cLevel a) (← cLevel b))
  | .imax a b => do pure (.imax (← cLevel a) (← cLevel b))
  | .param n => do pure (.param (← lName n))
  | .mvar _ => throw (IO.userError "level mvar")

def cExpr : Lean.Expr → C Expr
  | .bvar i => pure (.bvar i)
  | .sort u => do pure (.sort (← cLevel u))
  | .const n us => do pure (.const (← cName n) (← us.mapM cLevel))
  | .app f a => do pure (.app (← cExpr f) (← cExpr a))
  | .lam _ t b _ => do pure (.lam (← cExpr t) (← cExpr b))
  | .forallE _ t b _ => do pure (.forallE (← cExpr t) (← cExpr b))
  | .letE _ t v b _ => do pure (.letE (← cExpr t) (← cExpr v) (← cExpr b))
  | .lit (.natVal n) => pure (.lit (.natVal n))
  | .lit (.strVal s) => pure (.lit (.strVal s))
  | .mdata _ e => cExpr e
  | .proj s i e => do pure (.proj (← cName s) i (← cExpr e))
  | e => throw (IO.userError s!"unexpected {e}")

def cCv (c : Lean.ConstantInfo) : C ConstantVal := do
  pure ⟨← cName c.name, ← c.levelParams.mapM lName, ← cExpr c.type⟩

def cRules (rv : Lean.RecursorVal) : C (List RecRule) :=
  rv.rules.mapM fun r => do pure ⟨← cName r.ctor, r.nfields, .plain, ← cExpr r.rhs⟩

/-- A constant as an input stream carries it (`indInfo` with its recorded caps). -/
def cInfo (env : Lean.Environment) (n : Lean.Name) : C ConstantInfo := do
  let some c := env.find? n | throw (IO.userError s!"missing {n}")
  let v ← cCv c
  match c with
  | .inductInfo iv =>
    pure (.indInfo v (IndCaps.mk false (← iv.all.mapM cName) iv.numParams iv.numIndices
      (← iv.ctors.mapM cName) false))
  | .ctorInfo cv => pure (.ctorInfo v cv.numParams cv.numFields (← cName cv.induct))
  | .recInfo rv =>
    pure (.recInfo v (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices)
      (rv.numParams + rv.numMotives + rv.numMinors) rv.k (← cRules rv))
  | .defnInfo dv => pure (.defnInfo v (← cExpr dv.value) .«abbrev»)
  | _ => pure (.axiomInfo v)

/-- A block's records in stream order: the formers, the constructors, the recursors. -/
def blockRecords (env : Lean.Environment) (head : Lean.Name) : C (List ConstantInfo × Nat) := do
  let some (.inductInfo iv) := env.find? head | throw (IO.userError s!"no block {head}")
  let mut ns : Array Lean.Name := #[]
  for m in iv.all do ns := ns.push m
  for m in iv.all do
    let some (.inductInfo mv) := env.find? m | throw (IO.userError "member")
    for c in mv.ctors do ns := ns.push c
  for m in iv.all do ns := ns.push (m ++ `rec)
  for i in [0:iv.numNested] do ns := ns.push (iv.all.head! ++ Lean.Name.mkSimple s!"rec_{i + 1}")
  pure (← ns.toList.mapM (cInfo env), iv.numParams)

end Fx

namespace Fx

def ctxS (c : NestCtx) : String :=
  sp "ctx" [ls nm c.names, ls nm c.lps, na c.nP, ls na c.nIdxs, ls ex c.params, lv c.sort,
    ls cv c.formers]

def exc {α} (x : Except CheckError α) : Except CheckError α := x

/-- The environment-level functions on one block, installed over `env0` (the outside
constants). -/
def blockCases (bid : String) (env0 : Env) (outIds : List (ConstantInfo × String))
    (p : BlockShape) : IO Unit := do
  let isRec := blockIsRec p
  let consts := blockConstants p
  let tables := (blockTables p p.members).getD []
  let env := env0.pushDelta consts tables
  let fe := mkFEnv env
  let envR := sp "ref" ["env_" ++ bid]
  let blkR := sp "ref" ["block_" ++ bid]
  let ciRef (c : ConstantInfo) : String :=
    match outIds.find? (·.1 == c) with
    | some (_, id) => sp "ref" [id]
    | none => ci c
  define ("env_" ++ bid) (sp "env" [sl (env.consts.map ciRef), ls tbl env.tables])
  define ("block_" ++ bid) (blk p)
  let names := p.memberNames
  let allNames := env.consts.map (·.name)
  -- install
  if !tables.isEmpty || bid == "N" then
    emit "K88" "pushDelta" [envS Env.empty, ls ci consts, ls tbl tables]
      (envS (Env.empty.pushDelta consts tables))
  emit "K87" "blockConstants" [blkR] (ls ci consts)
  emit "K87" "blockCtors" [blkR] (ls ci (blockCtors p))
  emit "K87" "blockRecs" [blkR] (ls ci (blockRecs p p.recs))
  for b in [true, false] do
    emit "K86" "blockFormers" [blkR, bo b] (ls ci (blockFormers p b))
    for i in [0:p.k + 1] do
      emit "K86" "blockCapsAt" [blkR, na i, bo b] (caps (blockCapsAt p i b))
  emit "K86" "blockIsRec" [blkR] (bo isRec)
  for ms in p.members do
    emit "K86" "formerZ" [cv ms.declared] (pw (formerZ ms.declared))
    emit "K89" "structCtor" [mem ms] (op (t2 cv na) ms.structCtor?)
    for (c, _) in ms.ctors do
      emit "K86" "piDomsMentionAny" [ls nm names, ex c.type] (bo (c.type.piDomsMentionAny names))
  emit "K89" "blockTables" [blkR] (op (ls tbl) (blockTables p p.members))
  for rc in p.recs, ri in [0:p.recs.length] do
    define s!"{bid}_rs{ri}" (recS rc)
    define s!"{bid}_ty{ri}" (ex rc.cvR.type)
    emit "K85" "recFire" [blkR, sp "ref" [s!"{bid}_rs{ri}"]] (fire (recFire p rc))
  -- lookups
  for n in names.take 2 ++ (allNames.take 1) ++ [cn 99] do
    emit "K97" "find" [envR, nm n] (op ci (env.find? n))
    emit "K97" "fenvFind" [envR, nm n] (op ci (fe.find? n))
  -- the walk's context
  let r := exc (blockNestCtx p env.find?)
  emit "K96" "blockNestCtx" [blkR, envR] (er (fun (c, hs) => sp "t" [ctxS c, ls ex hs]) r)
  let mut wide := p
  wide := { wide with nP := p.nP + 3 }
  emit "K96" "blockNestCtx" [blk wide, envR] (er (fun (c, hs) => sp "t" [ctxS c, ls ex hs])
    (exc (blockNestCtx wide env.find?)))
  let .ok (ctx, holes) := r | return
  emit "K96" "nestCtx" [blkR, ls ex ctx.params, envR] (ctxS (p.nestCtx ctx.params env.find?))
  define s!"{bid}_ctx" (ctxS ctx)
  let cx := [sp "ref" [s!"{bid}_ctx"], envR]
  for nf in [0:3] do emit "K38" "hiAt" (cx ++ [na nf]) (na (ctx.hiAt nf))
  emit "K53" "nestHoles" cx (op (ls ex) (nestHoles ctx))
  for c in allNames ++ [cn 99] do
    emit "K40" "nestContainer" (cx ++ [nm c]) (op (t2 na (ls (t2 cv na))) (nestContainer ctx c))
    emit "K41" "targetCtorsOf" [envR, nm c] (op (t2 na (ls (t2 cv na))) (targetCtorsOf fe c))
    emit "K42" "nestBlockOf" (cx ++ [nm c]) (ls nm (nestBlockOf ctx c))
    emit "K42" "nestFrameMates" (cx ++ [nm c]) (ls nm (nestFrameMates ctx c))
  for x in env.consts, k in [0:env.consts.length] do
    let own := match x with | .ctorInfo _ _ _ i => [i] | _ => []
    let xid := s!"{bid}_c{k}"
    define xid (ci x)
    for c in own ++ names.take 1 ++ [cn 99] do
      emit "K39" "nestCtorEntry" [nm c, sp "ref" [xid]] (op (t3 cv na na) (nestCtorEntry c x))
  for ms in p.members do
    for (c, _) in ms.ctors do
      emit "K54" "nestRootCanon" (cx ++ [cv c]) (op ex (nestRootCanon ctx c))
      emit "K54" "nestUniformOk" (cx ++ [cv c]) (bo (nestUniformOk ctx c))
      emit "K54" "piDomsOcc" [ls nm names, na ctx.nP, na (ctx.hiAt 0), na ctx.nP, ex c.type]
        (bo (c.type.piDomsOcc names ctx.nP (ctx.hiAt 0) ctx.nP))
      -- the constructor stored at level-parameter names other than the block's
      let renamed := c.levelParams.map fun n => match n with
        | .num .anonymous k => cn (k + 50) | n => n
      let c' : ConstantVal :=
        ConstantVal.mk c.name renamed (c.type.instantiateLevelParams c.levelParams (renamed.map .param))
      emit "K54" "nestRootCanon" (cx ++ [cv c']) (op ex (nestRootCanon ctx c'))
      emit "K54" "nestUniformOk" (cx ++ [cv c']) (bo (nestUniformOk ctx c'))
      -- a constructor whose member occurrence is not at the parameters
      let bad : ConstantVal := { c with type := c.type.instantiate1 (.sort .zero) }
      emit "K54" "nestUniformOk" (cx ++ [cv bad]) (bo (nestUniformOk ctx bad))
  for nPc in [p.nP, p.nP + 1] do
    for grp in [[cn 99], names, allNames.filter (fun n => match env.find? n with
        | some (.indInfo ..) => true | _ => false)] do
      emit "K43" "groupCtors" (cx ++ [na nPc, ls nm grp])
        (op (ls (t2 cv na)) (groupCtors ctx nPc grp))
  -- classes
  let npcR := sp "npcof" [blkR, envR]
  let npc := classNPcOf p fe
  for n in allNames ++ [cn 99] do emit "K64" "classNPcOf" [blkR, envR, nm n] (na (npc n))
  let rdO := classRead p.nP npc p.recs
  define s!"{bid}_recs" (ls recS p.recs)
  let recsR := sp "ref" [s!"{bid}_recs"]
  emit "K63" "classRead" [na p.nP, npcR, recsR] (op cread rdO)
  emit "K63" "classRead" [na p.nP, npcR, ls recS (p.recs.map fun rc => { rc with rP := rc.rP + 1 })]
    (op cread (classRead p.nP npc (p.recs.map fun rc => { rc with rP := rc.rP + 1 })))
  emit "K63" "classRead" [na (p.nP + 1), npcR, recsR]
    (op cread (classRead (p.nP + 1) npc p.recs))
  emit "K63" "classRead" [na p.nP, npcR, "[]"] (op cread (classRead p.nP npc []))
  let some rd := rdO | return
  let motPos := (List.range rd.slots.length).filter fun s =>
    match rd.slots[s]? with | some (.motive _) => true | _ => false
  emit "K59" "classes" [cread rd] (ls ckey rd.classes)
  for c in [0:rd.slots.length + 1] do emit "K59" "motiveSlot" [cread rd, na c] (op na (rd.motiveSlot c))
  for q in [0:p.nP + rd.slots.length + 1] do
    emit "K60" "classOfMotiveVar" [na p.nP, ls na motPos, na q] (op na (classOfMotiveVar p.nP motPos q))
  for rc in p.recs.take 1 do
    match openPisAtFvars rc.rP rc.cvR.type 0 with
    | some (fvs, _) =>
      for s in [0:rc.rP] do
        let dom := (fvs.getD s default).fvarTypeD
        emit "K61" "classReadMinor" [na p.nP, ls na motPos, na s, ex dom]
          (op slot (classReadMinor p.nP motPos s dom))
    | none => pure ()
    match openPisAtFvars p.nP rc.cvR.type 0 with
    | some (_, body) =>
      for n in [rc.rP - p.nP, rc.rP - p.nP + 2] do
        emit "K62" "classReadSlots" [npcR, na p.nP, na n, "[]", na p.nP, ex body]
          (op (ls slot) (classReadSlots npc p.nP n [] p.nP body))
    | none => pure ()
  let keys := rd.classes
  let mut ms : List TargetMajor := []
  for k in keys do
    let bad : ClassKey := { k with ds := k.ds ++ [.bvar 0] }
    emit "K65" "classKeyCanon" [ls ex ctx.params, ckey k] (ckey (classKeyCanon ctx.params k))
    for kk in [k, bad] do
      emit "K65" "classKeyOf" [na p.nP, ls ex ctx.params, ckey kk]
        (er ckey (exc (classKeyOf p.nP ctx.params kk)))
    let k := classKeyCanon ctx.params k
    let member := names.findIdx? (· == k.ind)
    let ctorsO : Option (List (ConstantVal × Nat)) := match member with
      | some t => some ((p.members.getD t default).ctors)
      | none => (targetCtorsOf fe k.ind).map (fun (q : Nat × List (ConstantVal × Nat)) => q.2)
    let fty := match member with
      | some t => (p.members.getD t default).cvT.type
      | none => match env.find? k.ind with
        | some x => x.toConstantVal.type.instantiateLevelParams x.toConstantVal.levelParams k.lvls
        | none => .sort .zero
    let nIdx := ((instPisWith k.ds fty).map fun t => t.piBinders.1.length).getD 0
    ms := ms ++ [TargetMajor.mk k.ind k.lvls k.ds (npc k.ind) nIdx (ctorsO.getD []) member [] []]
  emit "K55" "classSeeds" (cx ++ [ls ex holes, ls maj ms]) (ls (t2 key na) (classSeeds ctx holes ms))
  for m in ms do
    emit "K55" "nestSeedOf" (cx ++ [ls ex holes, nm m.ind, ls lv m.lvls, ls ex m.ds, na m.nPc])
      (t2 key na (nestSeedOf ctx holes m.ind m.lvls m.ds m.nPc))
    emit "K81" "recKExpected" [blkR, maj m] (bo (recKExpected p m))
    for rP in [0, p.nP, p.nP + 2] do
      emit "K82" "auxRuleFire" [maj m, na rP] (fire (auxRuleFire m rP))
      emit "K82" "generatedFire" [maj m, na rP] (fire (generatedFire m rP))
    for (c, _) in m.ctors do
      emit "K68" "targetCtorAt" [maj m, cv c] (ex (targetCtorAt m c))
      emit "K67" "targetAbs" [ls nm names, ls lv (p.lps.map .param), ls ex holes, ex c.type]
        (ex (targetAbs names (p.lps.map .param) holes c.type))
    emit "K66" "targetCanonParams" [ls ex ctx.params, ls ex m.ds]
      (ls ex (m.ds.map (targetCanonParams ctx.params)))
  for rc in p.recs, i in [0:p.recs.length] do
    let m := ms.getD (rd.recCls.getD i 0) default
    for f in [generatedFire m rc.rP, .plain, auxRuleFire m (rc.rP + 1)] do
      emit "K83" "streamNestedOk" [sp "ref" [s!"{bid}_ty{i}"], na rc.mI, na rc.rP, fire f]
        (bo (streamNestedOk rc.cvR.type rc.mI rc.rP f))
  let nested := ms.any (·.member.isNone)
  for b in [nested, !nested] do
    emit "K84" "blockLargeElimAllowed" [blkR, bo b] (bo (blockLargeElimAllowed p b))
  emit "K80" "structElimLevel" [nm p.elim, bo p.large] (lv (structElimLevel p.elim p.large))
  -- generation
  let formerTys := ms.map fun m => match m.member with
    | some t => (p.members.getD t default).cvT.type
    | none => match env.find? m.ind with
      | some x => x.toConstantVal.type.instantiateLevelParams x.toConstantVal.levelParams m.lvls
      | none => .sort .zero
  let rP := p.nP + rd.slots.length
  let mut ctorss : List (List ClassCtor) := []
  for m in ms, c in [0:ms.length] do
    let mut cs : List ClassCtor := []
    for (cvc, nF) in m.ctors do
      let tyD := (instPisWith m.ds (targetCtorAt m cvc)).getD (.sort .zero)
      let sr := exc (classMinorSlot rd c cvc.name)
      emit "K77" "classMinorSlot" [cread rd, na c, nm cvc.name] (er (t2 na (ls (t2 na na))) sr)
      emit "K77" "classMinorSlot" [cread rd, na (c + 1), nm cvc.name]
        (er (t2 na (ls (t2 na na))) (exc (classMinorSlot rd (c + 1) cvc.name)))
      let ihs := match sr with | .ok (_, ihs) => ihs | .error _ => []
      let fvs := ((openPisAtFvars nF tyD rP).map (·.1)).getD []
      let kr := exc (classFieldsOf p cvc.name ihs 0 fvs)
      emit "K78" "classFieldsOf" [blkR, nm cvc.name, ls (t2 na na) ihs, na 0, ls ex fvs]
        (er (ls field) kr)
      emit "K78" "classFieldsOf" [blkR, nm cvc.name, ls (t2 na na) (ihs ++ [(0, 0)]), na 0, ls ex fvs]
        (er (ls field) (exc (classFieldsOf p cvc.name (ihs ++ [(0, 0)]) 0 fvs)))
      let kinds := match kr with | .ok ks => ks | .error _ => []
      cs := cs ++ [{ cv := cvc, nF := nF, kinds := kinds, tyD := tyD, tyN := tyD }]
    ctorss := ctorss ++ [cs]
  let g0 : ClassGen :=
    ClassGen.mk p.nP ctx.params ms formerTys rd.slots ctorss (structElimLevel p.elim p.large) []
  emit "K74" "prefixBinders" [gen g0] (op (ls ex) g0.prefixBinders)
  let g : ClassGen := { g0 with pre := g0.prefixBinders.getD [] }
  let gR := sp "ref" ["gen_" ++ bid]
  define ("gen_" ++ bid) (gen g)
  for s in [0:rd.slots.length + 1] do emit "K69" "slotVar" [gR, na s] (ex (g.slotVar s))
  for c in [0:ms.length + 1] do
    emit "K69" "motVar" [gR, na c] (ex (g.motVar c))
    for d in [rP, rP + 1] do
      emit "K70" "major" [gR, na c, na d] (op (t2 (ls ex) ex) (g.major c d))
      emit "K71" "motiveTy" [gR, na c, na d] (op ex (g.motiveTy c d))
    emit "K75" "classGenRecTy" [gR, na c] (op ex (classGenRecTy g c))
  let cvGs := p.recs.map (·.cvR)
  let recOf := classRecOf rd.recCls cvGs
  define s!"{bid}_cvgs" (ls cv cvGs)
  let cvGsR := sp "ref" [s!"{bid}_cvgs"]
  let recOfS := sp "recof" [ls na rd.recCls, cvGsR]
  for t in [0:ms.length + 1] do
    emit "K79" "classRecOf" [ls na rd.recCls, cvGsR, na t] (op nm (recOf t))
  let rlvls := (p.recs.head?.map (·.cvR.levelParams)).getD [] |>.map Level.param
  for cs in ctorss, c in [0:ctorss.length] do
    for x in cs, xi in [0:cs.length] do
      let xid := s!"{bid}_x{c}_{xi}"
      define xid (cctor x)
      let xR := sp "ref" [xid]
      emit "K69" "binder" [gR, ex x.tyD] (ex (g.binder x.tyD))
      emit "K69" "classBinder" [ex (.fvar 0 x.tyD)] (ex (classBinder (.fvar 0 x.tyD)))
      for d in [rP, rP + 2] do
        emit "K73" "minorTy" [gR, na c, xR, na d] (op ex (g.minorTy c x d))
      emit "K76" "classGenRule" [gR, recOfS, ls lv rlvls, na c, xR]
        (op ex (classGenRule g recOf rlvls c x))
      emit "K76" "classGenRule" [gR, sp "recof" ["[]", "[]"], ls lv rlvls, na c, xR]
        (op ex (classGenRule g (classRecOf [] []) rlvls c x))
      for k in x.kinds, i in [0:x.kinds.length] do
        match k with
        | .recursive t tele =>
          let w := ((targetPiDomsWith (((openPisAtFvars x.nF x.tyD rP).map (·.1)).getD []) x.tyN).map
            (·.getD i default)).getD (.sort .zero)
          for tl in [tele, tele + 1] do
            emit "K72" "ihParts" [gR, na t, na tl, ex w, na (rP + x.nF)]
              (op (t2 (ls ex) (ls ex)) (g.ihParts t tl w (rP + x.nF)))
        | .ordinary => pure ()
  for sl in rd.slots do emit "K77" "isMinor" [slot sl] (bo sl.isMinor)
  -- iota
  let installed := blockRecs p p.recs
  for rc in p.recs, inst in installed, ri in [0:p.recs.length] do
    let rules := match inst with | .recInfo _ _ _ _ rs => rs | _ => []
    let fr := iotaFrame rc.cvR rc.mI rc.rP
    let rid := s!"{bid}_r{ri}"
    define rid (cv rc.cvR)
    let rcR := sp "ref" [rid]
    for (mi, rp) in [(rc.mI, rc.rP), (rc.mI + 1, rc.rP), (rc.mI, rc.rP + 1)] do
      emit "K91" "iotaFrame" [rcR, na mi, na rp]
        (op (fun (a, b, c, d) => sp "t" [ls ex a, ls ex b, ex c, lv d]) (iotaFrame rc.cvR mi rp))
    match fr with
    | some (pre, _, body, _) =>
      define (rid ++ "_pre") (ls ex pre)
      let preR := sp "ref" [rid ++ "_pre"]
      for j in [0:2] do
        emit "K91" "motiveLevel" [preR, na (rc.mI - rc.rP + j), ex body]
          (op lv (motiveLevel? pre (rc.mI - rc.rP + j) body))
      for mot in [0:rc.rP] do emit "K92" "minorsOf" [preR, na mot] (ls na (minorsOf pre mot))
      for x in pre do emit "K92" "piTele" [ex x] (t2 na ex x.piTele)
    | none => pure ()
    for rl in rules ++ rc.rules, i in [0:rules.length + rc.rules.length] do
      let lid := s!"{rid}_l{i}"
      define lid (rule rl)
      let rlR := sp "ref" [lid]
      let i := i % (rules.length + 1)
      emit "K93" "iotaPartsOf" [rcR, na rc.mI, na rc.rP, na i, rlR]
        (op parts (iotaPartsOf rc.cvR rc.mI rc.rP i rl))
      let cvj := match env.find? rl.ctor with | some x => x.toConstantVal | none => default
      let cnP := match env.find? rl.ctor with | some (.ctorInfo _ np _ _) => np | _ => 0
      emit "K94" "ctorLevels" [rlR, ls nm cvj.levelParams] (ls lv (rl.ctorLevels cvj.levelParams))
      emit "K94" "iotaParams" [rlR, na rc.rP, na cnP] (ls ex (rl.iotaParams rc.rP cnP))
      define (lid ++ "_ctor") (cv cvj)
      for (cp, mi) in [(cnP, rc.mI), (cnP + 1, rc.mI), (cnP, rc.mI + 1)] do
        emit "K95" "iotaPartsAt" [sp "ref" [lid ++ "_ctor"], na cp, na mi, na rc.rP, rlR]
          (op parts (iotaPartsAt cvj cp mi rc.rP rl))
  -- frames over the outside classes (the nested blocks)
  let seeds := classSeeds ctx holes ms
  let prog : List NestHole := (seeds.mapIdx fun i (k, _) =>
    ({ key := k, base := ctx.hiAt i, nIdx := 0 } : NestHole)).reverse
  emit "K38" "rootHoles" cx (ls hole ctx.rootHoles)
  for i in [0:ctx.hiAt prog.length + 2] do
    emit "K46" "nestHoleImg" (cx ++ [ls hole prog, na i]) (op ex (nestHoleImg ctx prog i))
    emit "K46" "nestHoleAt" (cx ++ [ls hole prog, na i]) (op hole (nestHoleAt ctx prog i))
  for (k, nPc) in seeds do
    emit "K45" "nestWalkStack" (cx ++ [ls hole prog, ls ex k.ds]) (ls hole (nestWalkStack ctx prog k.ds))
    let hiv : Expr := .fvar (ctx.hiAt prog.length) (.sort .zero)
    emit "K45" "nestWalkStack" (cx ++ [ls hole prog, ls ex (k.ds ++ [hiv])])
      (ls hole (nestWalkStack ctx prog (k.ds ++ [hiv])))
    let mates := nestFrameMates ctx k.cname
    let grpN := k.cname :: mates
    let hi := ctx.hiAt prog.length
    let grp : List (Name × Expr) := grpN.map fun c => (c, match env.find? c with
      | some x => ((instPisWith k.ds (x.toConstantVal.type.instantiateLevelParams
          x.toConstantVal.levelParams k.lvls)).getD (.sort .zero))
      | none => .sort .zero)
    let grpS := ls (t2 nm ex) grp
    emit "K44" "grpKeys" [ls lv k.lvls, ls ex k.ds, grpS] (ls key (grpKeys k.lvls k.ds grp))
    emit "K44" "grpNews" [ls lv k.lvls, ls ex k.ds, na hi, grpS] (ls hole (grpNews k.lvls k.ds hi grp))
    emit "K44" "grpHoles" [na hi, grpS] (ls ex (grpHoles hi grp))
    let hs := grpHoles hi grp
    for (c, nF) in ((groupCtors ctx nPc grpN).getD []) do
      let cty := c.type.instantiateLevelParams c.levelParams k.lvls
      emit "K51" "nestCrest" [ls nm grpN, ls lv k.lvls, ls ex k.ds, ls ex hs, ex cty]
        (op ex (nestCrest grpN k.lvls k.ds hs cty))
      emit "K50" "nestCanonCrest" [ls nm grpN, ls lv k.lvls, na k.ds.length, ex cty]
        (op ex (nestCanonCrest grpN k.lvls k.ds.length cty))
      let hi' := hi + grp.length
      match (nestCrest grpN k.lvls k.ds hs cty).bind (openPisAtFvars nF · hi') with
      | some (fvs, cur) =>
        let nds := fvs.map (·.fvarTypeD)
        emit "K47" "nestCtorNf" (cx ++ [ls hole prog, na hi', ls lv k.lvls, ls ex k.ds, cv c,
          ls ex nds, ex cur]) (nf (nestCtorNf ctx prog hi' k.lvls k.ds c nds cur))
      | none => pure ()

end Fx

namespace Fx

/-- Cases the random part does not reach: fuel exhaustion propagated as `none` through the
level comparisons, and a lookup in an environment with a shadowed name. -/
def edgeCases : IO Unit := do
  let deep : Level := (List.range 10001).foldl (fun l _ => .succ l) (.param (cn 0))
  let p0 : Level := .param (cn 0)
  define "deep" (lv deep)
  let d := sp "ref" ["deep"]
  emit "K34" "isEquiv" [d, lv p0] (op bo (Level.isEquiv deep p0))
  emit "K35" "isEquivList" [sl [lv p0, d], ls lv [p0, p0]]
    (op bo (Level.isEquivList [p0, deep] [p0, p0]))
  define "deepSort" (sp "sort" [d])
  emit "K25" "lvlEq" [sp "ref" ["deepSort"], ex (.sort p0)]
    (bo (Expr.lvlEq (.sort deep) (.sort p0)))
  -- the case order of `rest` and the overlapping `imaxRules` arms
  let q (k : Nat) : Level := .param (cn k)
  let ls' : List Level := [.imax (q 0) (q 1), .imax (q 2) (.imax (q 0) (q 1)),
    .imax (q 0) (.max (q 1) (q 2)), .max (q 0) (.succ (q 1)), .succ (.imax (q 0) (q 1)),
    .imax (.succ (q 0)) (q 1), .max (.imax (q 0) (q 1)) (q 2), .zero]
  for l in ls' do
    for r in ls' do
      for diff in [(-1 : Int), 0, 1] do
        emit "K32" "rest" ["40", lv l, lv r, it diff] (op bo (Level.rest 40 l r diff))
        emit "K32" "imaxRules" ["40", lv l, lv r, it diff] (op bo (Level.imaxRules 40 l r diff))
  let a (t : Expr) : ConstantInfo := .axiomInfo ⟨cn 7, [], t⟩
  let shadow : Env := ⟨[a (.sort .zero), a (.sort (.succ .zero))], []⟩
  emit "K97" "find" [envS shadow, nm (cn 7)] (op ci (shadow.find? (cn 7)))
  emit "K97" "fenvFind" [envS shadow, nm (cn 7)] (op ci ((mkFEnv shadow).find? (cn 7)))

end Fx

open Fx in
unsafe def main : IO Unit := do
  Lean.enableInitializersExecution
  Lean.initSearchPath (← Lean.findSysroot)
  let inputCtx := Lean.Parser.mkInputContext ("import Init\n" ++ declsSrc) "<corpus>"
  let (header, parserState, messages) ← Lean.Parser.parseHeader inputCtx
  let (lenv, messages) ← Lean.Elab.processHeader header {} messages inputCtx
  let s ← Lean.Elab.IO.processCommands inputCtx parserState (Lean.Elab.Command.mkState lenv messages {})
  for m in s.commandState.messages.toList do
    if m.severity == .error then throw (IO.userError (← m.toString))
  let lenv := s.commandState.env
  let _ ← (randomCases 300 12 18 (← IO.mkRef {})).run 20261210
  edgeCases
  let go : C Unit := do
    let env0 : Env := ⟨← outside.mapM (cInfo lenv) |>.map List.reverse, []⟩
    let outIds := env0.consts.mapIdx fun k c => (c, s!"out{k}")
    for (c, id) in outIds do define id (ci c)
    for h in blockHeads do
      let (records, nP) ← blockRecords lenv h
      match readBlock nP records with
      | .ok p => blockCases (toString h) env0 outIds p
      | .error _ => throw (IO.userError s!"readBlock {h}")
  let _ ← go.run {}
