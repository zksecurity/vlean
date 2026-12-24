import Lean

/-! `make_twins f … using h …` replaces constants by equal ones throughout a
family of definitions. Each `h` proves `@c = @c'`. For every definition below
an `f` that mentions some such `c`, directly or not, the command adds a copy
`Twin.f` over the replacements, and a theorem `Twin.f.eq : @f = @Twin.f`. The
proof is the congruence of the definition's body in the replaced constants,
so the kernel checks every copy. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Prelude
open Lean Meta Elab Command

/-- Each replaced constant with its copy and the equality's name. -/
abbrev Twins := NameMap (Name × Name)

namespace Twins

def nameOf (n : Name) : Name := `VLean.EndToEnd.Prelude.Twin ++ privateToUserName n

/-- Copies `n` if its body mentions a replaced constant. `done` also records
the definitions that need no copy. -/
partial def visit (n : Name) (done : NameSet) (map : Twins) : MetaM (NameSet × Twins) := do
  if map.contains n || done.contains n then return (done, map)
  -- a copy made by an earlier call
  if (← getEnv).contains (nameOf n ++ `eq) then
    return (done, map.insert n (nameOf n, nameOf n ++ `eq))
  let some (.defnInfo v) := (← getEnv).find? n | return (done.insert n, map)
  let mut done := done.insert n
  let mut map := map
  for c in v.value.getUsedConstants do
    (done, map) ← visit c done map
  -- every occurrence of a replaced constant, at its universe levels
  let found := map
  let uses := collect found v.value
  if uses.isEmpty then return (done, map)
  let lvls := v.levelParams.map mkLevelParam
  let copy := v.value.replace fun e => match e with
    | .const c us => (found.find? c).map fun (c', _) => mkConst c' us
    | _ => none
  addDecl <| .defnDecl { v with name := nameOf n, value := copy, all := [nameOf n] }
  let proof ← abstractAll uses.toList v.value #[] fun fn => do
    let mut p ← mkEqRefl fn
    for (c, us) in uses do
      let some (_, eq) := found.find? c | unreachable!
      p ← mkCongr p (mkConst eq us)
    return p
  let stmt ← mkEq (mkConst n lvls) (mkConst (nameOf n) lvls)
  addDecl <| .thmDecl { name := nameOf n ++ `eq, levelParams := v.levelParams, type := stmt, value := proof }
  map := map.insert n (nameOf n, nameOf n ++ `eq)
  return (done, map)
where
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
    map := map.insert c (c', h)
  let mut done : NameSet := {}
  for f in fs do
    (done, map) ← Twins.visit (← realizeGlobalConstNoOverloadWithInfo f) done map

end VLean.EndToEnd.Prelude
