import Proof.EndToEnd.Static.Fast
import Proof.K.Load.Index

/-! The command `certify_checks`. It proves static checks of the explicit
production key in the kernel.

A check is taken apart at its definitions, its conjunctions and its lists.
A walk over all interactions becomes a walk over the bus index, which visits
the relevant buses alone and knows the results of the count tests. Every part
that remains is one theorem, proved by evaluation in the kernel. The command
starts with parts of a moderate size and halves a list whose evaluation takes
too long. So each evaluation stays small, and the kernel frees its caches in
between. The kernel evaluates the copies of the tests in `Static.Fast`. -/

set_option autoImplicit false

namespace VLean.EndToEnd.StaticChecks
open Swirl

section
variable {α : Type} {a b : Bool} {f : α → Bool} {xs ys : List α} {x : α}

theorem and_true (ha : a = true) (hb : b = true) : (a && b) = true := by rw [ha, hb]; rfl
theorem or_left (h : a = true) : (a || b) = true := by rw [h]; rfl
theorem or_right (h : b = true) : (a || b) = true := by rw [h, Bool.or_true]
theorem all_append (hx : xs.all f = true) (hy : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append, hx, hy]; rfl
theorem all_single (h : f x = true) : [x].all f = true := by
  rw [List.all_cons, h]; rfl
theorem any_some (h : f x = true) : (some x).any f = true := h
theorem else_true {t e : Bool} (off : (!a) = true) (h : e = true) : (if a = true then t else e) = true := by
  cases a
  · exact h
  · cases off
theorem cond_else {t e : Bool} (off : (!a) = true) (h : e = true) : (bif a then t else e) = true := by
  cases a
  · exact h
  · cases off
end

namespace Certify
open Lean Meta Elab Command
open K.Load.Quotation K.Load

private def true' : Lean.Expr := mkConst ``true
private def holds (e : Lean.Expr) : Lean.Expr := eq boolT e true'
private def airsC : Lean.Expr := mkConst `VLean.K.Loaded.airs
private def indexC : Lean.Expr := mkConst `VLean.K.Loaded.index
private def keyC : Lean.Expr := mkConst ``K.Loaded.key

private structure State where
  base : Lean.Name
  next : Nat := 0
  known : Std.HashMap Lean.Expr Lean.Expr := {}

private abbrev M := StateRefT State MetaM

/-- Ask the kernel to evaluate `e` to `true`, within a budget. Zero means no
limit. -/
private def evaluate? (e : Lean.Expr) (budget : Nat) : M (Option Lean.Expr) := do
  if let some h := (← get).known[e]? then return some h
  let name := .num (← get).base (← get).next
  let value ← match ← Fast.replace e with
    | none => pure yes
    | some (fast, same) => pure (mkApp6 (mkConst ``Eq.trans [1]) boolT e fast true' same yes)
  let decl := .thmDecl { name, levelParams := [], type := holds e, value }
  -- The kernel compares the limit with the count since the thread started.
  let spent ← IO.getNumHeartbeats
  let limit := if budget == 0 then 0 else spent + budget
  let result := (← getEnv).addDeclCore limit.toUSize 100000 decl none
  match result with
  | .ok env =>
    setEnv env
    let h := mkConst name
    modify fun s => { s with next := s.next + 1, known := s.known.insert e h }
    return some h
  | .error .deterministicTimeout => return none
  | .error .deepRecursion => throwError "the kernel ran out of stack on {e}"
  | .error _ => throwError "the kernel does not evaluate this check to true:{indentExpr e}"

/-- Several seconds of evaluation. -/
private def budget : Nat := 30000000

private def isAirs (e : Lean.Expr) : Bool :=
  e == airsC || (e.isAppOfArity ``Circuit.airs 1 && e.appArg!.isAppOfArity ``OracleCircuit.circuit 1 &&
    e.appArg!.appArg! == keyC)

/-- Unfold a definition of this project at the head of `e`. -/
private def unfold? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let .const name _ := e.getAppFn | return none
  unless (`VLean).isPrefixOf name || name.isInternal || isPrivateName name do return none
  if [``K.Range.requestCountBit, ``K.Compression.countBit].contains name then return none
  let some e ← unfoldDefinition? e | return none
  return some e.headBeta

/-! ## Walks over all interactions -/

/-- Unfold helper definitions in the Boolean structure of a test. -/
private partial def expose (e : Lean.Expr) (fuel : Nat := 8) : MetaM Lean.Expr := do
  if fuel == 0 then return e
  let e := e.headBeta
  if e.isAppOfArity ``or 2 || e.isAppOfArity ``and 2 then
    return mkApp2 e.getAppFn (← expose e.appFn!.appArg! fuel) (← expose e.appArg! fuel)
  if e.isAppOfArity ``ite 5 then
    let args := e.getAppArgs
    return mkAppN e.getAppFn #[args[0]!, args[1]!, args[2]!, ← expose args[3]! fuel, ← expose args[4]! fuel]
  match ← unfold? e with
  | some e' => expose e' (fuel - 1)
  | none => return e

/-- A test of the bus alone whose success makes the whole test succeed, as a
function of the bus, and the proof of that implication. -/
private partial def skip? (it bus : Lean.Expr) (e : Lean.Expr) :
    MetaM (Option (Lean.Expr × (Lean.Expr → Lean.Expr))) := do
  let abstractBus (e : Lean.Expr) : Option Lean.Expr :=
    let e := e.replace fun t =>
      if t.isAppOfArity ``Interaction.bus 1 && t.appArg! == it then some bus else none
    if e.hasAnyFVar (· != bus.fvarId!) || !e.hasFVar then none else some e
  if let some t := abstractBus e then return some (t, id)
  if e.isAppOfArity ``or 2 then
    let (x, y) := (e.appFn!.appArg!, e.appArg!)
    if let some (t, h) ← skip? it bus x then
      return some (t, fun p => mkApp3 (mkConst ``or_left) x y (h p))
    if let some (t, h) ← skip? it bus y then
      return some (t, fun p => mkApp3 (mkConst ``or_right) x y (h p))
    return none
  if e.isAppOfArity ``ite 5 then
    let args := e.getAppArgs
    if args[4]! == true' && args[1]!.isAppOfArity ``Eq 3 && args[1]!.appArg! == true' then
      let c := args[1]!.appFn!.appArg!
      if let some t := abstractBus c then
        return some (mkApp (mkConst ``not) t, fun p =>
          mkAppN (mkConst ``else_true) #[c, args[3]!, args[4]!, p, yes])
  return none

/-- Turn a walk over all interactions into a run of `scan`. The result is that
run and the proof of `e` from it. -/
private def scan? (e : Lean.Expr) : MetaM (Option (Lean.Expr × (Lean.Expr → Lean.Expr))) := do
  unless e.isAppOfArity ``List.all 3 && isAirs e.appFn!.appArg! do return none
  let airT := mkConst ``Air
  let busT := mkConst ``Interaction
  withLocalDeclD `a airT fun a => withLocalDeclD `n natT fun n => withLocalDeclD `it busT fun it =>
  withLocalDeclD `r boolT fun r => withLocalDeclD `k boolT fun k => withLocalDeclD `bus natT fun bus => do
    let mut body := (mkApp e.appArg! a).headBeta
    for _ in [:4] do
      if let some b ← unfold? body then body := b
    let mut exempt := none
    if body.isAppOfArity ``or 2 then
      exempt := some (body.appFn!.appArg!)
      body := body.appArg!
    unless body.isAppOfArity ``List.all 3 do return none
    let its := body.appFn!.appArg!
    let own := mkApp (mkConst ``Air.interactions) a
    let zip := its.isAppOfArity ``List.zipIdx 3 && its.appFn!.appArg! == own
    unless its == own || zip do return none
    if zip && exempt.isSome then return none
    let item := if zip then pair busT natT it n else it
    let mut test := (mkApp body.appArg! item).headBeta
    if zip then test ← Meta.transform test (post := fun t => do
      -- the pattern match on the pair
      match ← reduceMatcher? t with
      | .reduced t => return .done t.headBeta
      | _ => return .done t)
    test ← expose test
    let some (t, imply) ← skip? it bus test | return none
    let skip ← mkLambdaFVars #[bus] t
    let count := mkApp (mkConst ``Interaction.count) it
    let zeros := mkApp (mkConst ``Air.zeros) a
    let requested := mkApp2 (mkConst ``K.Range.requestCountBit) zeros count
    let counted := mkApp2 (mkConst ``K.Compression.countBit) zeros count
    let flagged := fun (e : Lean.Expr) => e.replace fun t =>
      if t == requested then some r else if t == counted then some k else none
    let skipped := holds (mkApp skip (mkApp (mkConst ``Interaction.bus) it))
    withLocalDeclD `skipped skipped fun h => do
      let imply := flagged (imply h)
      let core := flagged test
      let run (test : Lean.Expr) := mkApp3 (mkConst ``scan) indexC skip test
      let indexed := mkConst `VLean.K.Loaded.indexed
      if zip then
        let t ← mkLambdaFVars #[a, n, it, r, k] core
        let idle ← mkLambdaFVars #[a, n, it, r, k, h] imply
        return some (run t, fun p => mkAppN (mkConst ``scan_zip) #[airsC, indexC, skip, t, indexed, idle, p])
      let t ← mkLambdaFVars #[a, it, r, k] core
      let idle ← mkLambdaFVars #[a, it, r, k, h] imply
      match exempt with
      | none =>
        let all ← mkLambdaFVars #[a, n] (mkApp t a)
        return some (run all, fun p => mkAppN (mkConst ``scan_all) #[airsC, indexC, skip, t, indexed, idle, p])
      | some x =>
        let g ← mkLambdaFVars #[a] x
        let all ← mkLambdaFVars #[a, n, it, r, k] (mkApp2 (mkConst ``or) x core)
        return some (run all, fun p =>
          mkAppN (mkConst ``scan_except) #[airsC, indexC, skip, t, g, indexed, idle, p])

/-! ## Taking a check apart -/

private def reduceMatch? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  match ← reduceMatcher? e with
  | .reduced e => return some e.headBeta
  | _ => return none

/-- Whether a test contains a walk that uses the index. -/
private partial def walks (e : Lean.Expr) (fuel : Nat := 6) : MetaM Bool := do
  let e := e.headBeta
  if fuel == 0 then return false
  if e.isAppOfArity ``and 2 then return (← walks e.appFn!.appArg! fuel) || (← walks e.appArg! fuel)
  if (← scan? e).isSome then return true
  if e.isAppOfArity ``List.all 3 then return false
  if let some e ← reduceMatch? e then return ← walks e (fuel - 1)
  let some e ← unfold? e | return false
  walks e (fuel - 1)

private partial def elements? (l : Lean.Expr) (out : Array Lean.Expr := #[]) :
    MetaM (Option (Array Lean.Expr)) := do
  let l ← whnfD l
  if l.isAppOfArity ``List.nil 1 then return some out
  if l.isAppOfArity ``List.cons 3 then elements? l.appArg! (out.push l.appFn!.appArg!) else return none

mutual

/-- Prove that `e` is `true`. -/
private partial def prove (e : Lean.Expr) : M Lean.Expr := do
  let e := e.headBeta
  if let some h := (← get).known[e]? then return h
  if e.isAppOfArity ``and 2 then
    let (a, b) := (e.appFn!.appArg!, e.appArg!)
    return mkApp4 (mkConst ``and_true) a b (← prove a) (← prove b)
  if let some (run, close) ← scan? e then
    return close (← proveAll run)
  if e.isAppOfArity ``List.all 3 then return ← proveAll e
  if let some e' ← reduceMatch? e then return ← prove e'
  if let some e' ← unfold? e then return ← prove e'
  if let some h ← evaluate? e budget then return h
  split e

/-- Prove a list of tests. The kernel takes a walk over the AIRs or the index
in one evaluation if possible. Other lists have a few rows with a large test
each, so they start in small parts. -/
private partial def proveAll (e : Lean.Expr) : M Lean.Expr := do
  let whole := e.isAppOfArity ``scan 3 || isAirs e.appFn!.appArg!
  if whole then
    if let some h ← evaluate? e budget then return h
  let e ← if e.isAppOfArity ``scan 3 then pure ((← unfoldDefinition? e).getD e) else pure e
  let #[ty, l, f] := e.getAppArgs | throwError "expected a list{indentExpr e}"
  let some xs ← elements? l | split e
  if whole then return ← proveRange ty f xs
  let some x := xs[0]? | return yes
  let size := if ← walks (mkApp f x) then 1 else 8
  proveParts ty f (xs.toList.toChunks size |>.map (·.toArray)).toArray

/-- Prove a list of tests that is given in parts. -/
private partial def proveParts (ty f : Lean.Expr) (parts : Array (Array Lean.Expr)) : M Lean.Expr := do
  if h : parts.size = 1 then
    let part := parts[0]
    if part.size > 1 then
      if let some h ← evaluate? (mkApp3 (mkConst ``List.all [0]) ty (listOf ty part) f) budget then return h
    return ← proveRange ty f part
  let mid := parts.size / 2
  let (l, r) := (parts.extract 0 mid, parts.extract mid parts.size)
  return mkAppN (mkConst ``all_append) #[ty, f, listOf ty l.flatten, listOf ty r.flatten,
    ← proveParts ty f l, ← proveParts ty f r]

private partial def proveRange (ty f : Lean.Expr) (xs : Array Lean.Expr) : M Lean.Expr := do
  if xs.isEmpty then return yes
  if h : xs.size = 1 then
    let x := xs[0]
    return mkApp4 (mkConst ``all_single) ty f x (← prove (mkApp f x))
  let mid := xs.size / 2
  let half (part : Array Lean.Expr) : M (Lean.Expr × Lean.Expr) := do
    let l := listOf ty part
    match ← evaluate? (mkApp3 (mkConst ``List.all [0]) ty l f) budget with
    | some h => return (l, h)
    | none => return (l, ← proveRange ty f part)
  let (l, first) ← half (xs.extract 0 mid)
  let (r, second) ← half (xs.extract mid xs.size)
  return mkAppN (mkConst ``all_append) #[ty, f, l, r, first, second]

/-- Take apart a test that is too long to evaluate at once. -/
private partial def split (e : Lean.Expr) : M Lean.Expr := do
  if e.isAppOfArity ``or 2 then
    let (a, b) := (e.appFn!.appArg!, e.appArg!)
    let env ← getEnv
    let value ← ofExceptKernelException (Kernel.whnf env {} a)
    if value == true' then
      return mkApp3 (mkConst ``or_left) a b (← prove a)
    return mkApp3 (mkConst ``or_right) a b (← prove b)
  if e.isAppOfArity ``Option.any 3 then
    let #[ty, f, o] := e.getAppArgs | unreachable!
    let o ← whnfD o
    if o.isAppOfArity ``some 2 then
      let x := o.appArg!
      return mkApp4 (mkConst ``any_some) ty f x (← prove (mkApp f x))
  let some h ← evaluate? e 0 | throwError "no answer for{indentExpr e}"
  return h

end

/-- The Boolean checks in a record of checks, in order. -/
partial def leaves (p : Lean.Expr) (out : Array Lean.Expr := #[]) : MetaM (Array Lean.Expr) := do
  if p.isAppOfArity ``Eq 3 then
    if p.appArg! == true' && !out.contains p.appFn!.appArg! then return out.push p.appFn!.appArg!
    return out
  let .const name us := p.getAppFn | throwError "expected a record at {p}"
  let .inductInfo info ← getConstInfo name | throwError "expected a record at {p}"
  let [ctor] := info.ctors | throwError "expected one constructor at {p}"
  let mut ty ← inferType (mkAppN (mkConst ctor us) p.getAppArgs)
  let mut out := out
  while ty.isForall do
    out ← leaves ty.bindingDomain! out
    ty := ty.bindingBody!
  return out

def checkName (i : Nat) : Lean.Name := `VLean.EndToEnd.StaticChecks.Checked ++ Lean.Name.mkSimple s!"c{i}"

/-- Prove the checks `a` to `b` in the order of the record. -/
elab "certify_checks " a:num b:num : command => liftTermElabM do
  let all ← leaves (mkApp (mkConst ``StaticChecks) keyC)
  for i in [a.getNat : min (b.getNat + 1) all.size] do
    let (h, _) ← (prove all[i]!).run { base := checkName i ++ `part }
    discard <| proof (checkName i) (holds all[i]!) h

/-- Prove that one Boolean test of the explicit key is `true`. -/
elab "certify " name:ident " : " test:term : command => do
  let name := (← getCurrNamespace) ++ name.getId
  liftTermElabM do
    let e ← Term.elabTermEnsuringType test boolT
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let (h, _) ← (prove e).run { base := name ++ `part }
    discard <| proof name (holds e) h

end Certify
end VLean.EndToEnd.StaticChecks
