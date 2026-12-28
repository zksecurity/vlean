import Lean

/-! `make_twins f … using h …` rewrites a family of definitions for evaluation
by the kernel. Each `h` proves `@c = @c'`. Every definition below an `f` that
mentions some such `c`, directly or not, gets a copy `Twin.f` and a theorem
`Twin.f.eq : @f = @Twin.f`. A definition that is only large gets a copy that
is equal by definition, `Twin.f.same`.

The copy uses the replacements, and moves the large arguments in its body,
such as the branches of a `match`, to definitions of their own. The kernel
substitutes a function's arguments through its whole body, so it would
otherwise copy every branch to enter one. The proof is the congruence of the
body in the replaced constants, so the kernel checks every copy. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Prelude
open Lean Meta Elab Command

/-- A replaced constant's copy, the equality's name, and whether the two are
equal by definition. -/
structure Copy where
  name : Name
  eq : Name
  same : Bool

/-- The replaced constants. -/
abbrev Twins := NameMap Copy

namespace Twins

private def eqName (same : Bool) : Name := if same then `same else `eq

def nameOf (n : Name) : Name := `VLean.EndToEnd.Prelude.Twin ++ privateToUserName n

/-- Whether at least `n` subterms, as a tree, mention a local variable. -/
partial def large (n : Nat) (e : Expr) : Bool := (go e n).isNone
where
  /-- What is left of the budget. -/
  go (e : Expr) (left : Nat) : Option Nat := do
    if !e.hasFVar && !e.hasLooseBVars then return left
    if left = 0 then failure
    let left := left - 1
    match e with
    | .app f a => go a (← go f left)
    | .lam _ t b _ | .forallE _ t b _ => go b (← go t left)
    | .letE _ t v b _ => go b (← go v (← go t left))
    | .mdata _ b | .proj _ _ b => go b left
    | _ => return left

/-- Moves the large arguments in `e` to definitions `base.part_i`. -/
partial def split (base : Name) (lvls : List Name) (e : Expr) : StateRefT Nat MetaM Expr := do
  match e with
  | .lam x t b bi => withLocalDecl x bi t fun y => do mkLambdaFVars #[y] (← split base lvls (b.instantiate1 y))
  | .letE x t v b _ => withLocalDeclD x t fun y => do
    return .app (← mkLambdaFVars #[y] (← split base lvls (b.instantiate1 y))) (← split base lvls v)
  | .mdata _ b => split base lvls b
  | .proj s i b => return .proj s i (← split base lvls b)
  | .app .. =>
    let f ← if e.getAppFn.isConst then pure e.getAppFn else split base lvls e.getAppFn
    return mkAppN f (← e.getAppArgs.mapM fun a => do part (← split base lvls a))
  | _ => return e
where
  part (a : Expr) : StateRefT Nat MetaM Expr := do
    unless large 12 a do return a
    let used := (← (collectFVars {} a).addDependencies).fvarSet
    let xs := (← getLCtx).getFVars.filter (used.contains ·.fvarId!)
    let i ← getModify (· + 1)
    let name := base ++ .mkSimple s!"part_{i}"
    let value ← mkLambdaFVars xs a
    addDecl <| .defnDecl { name, levelParams := lvls, type := ← inferType value, value, hints := .abbrev, safety := .safe }
    return mkAppN (mkConst name (lvls.map mkLevelParam)) xs

/-- Copies `n` if its body mentions a replaced constant or is large. `done`
also records the definitions that need no copy. -/
partial def visit (n : Name) (done : NameSet) (map : Twins) : MetaM (NameSet × Twins) := do
  if map.contains n || done.contains n then return (done, map)
  -- a copy made by an earlier call
  for same in [false, true] do
    if (← getEnv).contains (nameOf n ++ eqName same) then
      return (done, map.insert n ⟨nameOf n, nameOf n ++ eqName same, same⟩)
  let some (.defnInfo v) := (← getEnv).find? n | return (done.insert n, map)
  let mut done := done.insert n
  let mut map := map
  for c in v.value.getUsedConstants do
    (done, map) ← visit c done map
  -- every occurrence of a replaced constant, at its universe levels
  let found := map
  let uses := collect found v.value
  if uses.isEmpty && !((← ours n) && (← isLarge v.value)) then return (done, map)
  let copy := v.value.replace fun e => match e with
    | .const c us => (found.find? c).map (mkConst ·.name us)
    | _ => none
  let same (c : Name × List Level) := (found.find? c.1).any (·.same)
  let copied : Copy := { name := nameOf n, eq := nameOf n ++ eqName (uses.all same), same := uses.all same }
  let declare (value : Expr) : MetaM Unit := do
    withOptions (Elab.async.set · false) do
      addDecl <| .defnDecl { v with name := nameOf n, value, hints := .abbrev, all := [nameOf n] }
    -- A dependent occurrence has no congruence. If it is one of a copy that
    -- is equal by definition, the kernel can compare the two itself.
    orElse (prove found v copied.eq uses) (prove found v copied.eq (uses.filter (!same ·)))
  -- Moving a part can lose a `let` that its type depends on.
  let split : MetaM Unit := do declare (← (split (nameOf n) v.levelParams copy).run' 0)
  -- A type that mentions a replaced constant can rule out any copy. Such a
  -- definition stays as it is.
  let before ← saveState
  try if uses.isEmpty then split else orElse split (declare copy)
  catch _ => before.restore; return (done, map)
  return (done, map.insert n copied)
where
  /-- The checker's own definitions. The kernel has shortcuts for some of the
  library's, so those are only copied to replace a constant. -/
  ours (n : Name) : MetaM Bool :=
    let n := privateToUserName n
    return (`ConLeche).isPrefixOf n || (`VLean.EndToEnd.Prelude).isPrefixOf n
  orElse (x y : MetaM Unit) : MetaM Unit := do
    let before ← saveState
    try x catch _ => before.restore; y
  /-- Proves `@f = @Twin.f` by congruence in `uses`. -/
  prove (found : Twins) (v : DefinitionVal) (eq : Name) (uses : Array (Name × List Level)) : MetaM Unit := do
    let lvls := v.levelParams.map mkLevelParam
    let value ← abstractAll uses.toList v.value #[] fun fn => do
      let mut p ← mkEqRefl fn
      for (c, us) in uses do
        let some copy := found.find? c | unreachable!
        p ← mkCongr p (mkConst copy.eq us)
      return p
    let type ← mkEq (mkConst v.name lvls) (mkConst (nameOf v.name) lvls)
    withOptions (Elab.async.set · false) do
      addDecl <| .thmDecl { name := eq, levelParams := v.levelParams, type, value }
  isLarge (e : Expr) : MetaM Bool := lambdaTelescope e fun _ b => return large 24 b
  collect (found : Twins) (e : Expr) : Array (Name × List Level) := Id.run do
    let mut out := #[]
    let mut todo := [e]
    let mut seen : Std.HashSet Expr := {}
    while true do
      let e :: rest := todo | break
      todo := rest
      if seen.contains e then continue
      seen := seen.insert e
      match e with
      | .const c us => if found.contains c && !out.contains (c, us) then out := out.push (c, us)
      | .app f a => todo := f :: a :: todo
      | .lam _ t b _ | .forallE _ t b _ => todo := t :: b :: todo
      | .letE _ t v b _ => todo := t :: v :: b :: todo
      | .mdata _ b | .proj _ _ b => todo := b :: todo
      | _ => pure ()
    return out
  abstractAll (uses : List (Name × List Level)) (e : Expr) (xs : Array Expr)
      (k : Expr → MetaM Expr) : MetaM Expr := do
    match uses with
    | [] => k (← mkLambdaFVars xs e)
    | (c, us) :: rest =>
      withLocalDeclD `x (← inferType (mkConst c us)) fun x =>
        abstractAll rest (e.replace fun s => if s == mkConst c us then some x else none) (xs.push x) k

end Twins

elab "make_twins " fs:ident* " using " hs:ident* : command => liftTermElabM do
  let mut map : Twins := {}
  for h in hs do
    let h ← realizeGlobalConstNoOverloadWithInfo h
    let some (_, l, r) := (← getConstInfo h).type.eq? | throwErrorAt (← getRef) "{h} is not an equation"
    let (.const c _, .const c' _) := (l.eta, r.eta) | throwError "{h} does not equate two constants"
    map := map.insert c ⟨c', h, false⟩
  let mut done : NameSet := {}
  for f in fs do
    (done, map) ← Twins.visit (← realizeGlobalConstNoOverloadWithInfo f) done map

end VLean.EndToEnd.Prelude
