import Lean
open Lean

/-! Native kernel timing harness.
Usage: lean --run KernelTime.lean <reps> <name1> <name2> ...
For each name: find the constant in `Init` by `toString name`, build a `thmDecl`
under a fresh name with the same level params, type and value, and call
`Lean.Kernel.Environment.addDeclCore` (no heartbeat limit) on the ORIGINAL
environment each repetition. Prints one JSON line per declaration. -/

partial def countDistinct (e : Expr) : StateM (Std.HashSet UInt64 × Std.HashSet Name) Unit := do
  -- structural hash set (Expr.hash is structural; collisions only undercount slightly)
  let (seen, cs) ← get
  -- use a pointer-free structural key: hash mixed with size info is overkill; hash only
  let h := e.hash
  if seen.contains h then return
  set (seen.insert h, cs)
  match e with
  | .const n _ => modify fun (s, c) => (s, c.insert n)
  | .app f a => countDistinct f; countDistinct a
  | .lam _ t b _ => countDistinct t; countDistinct b
  | .forallE _ t b _ => countDistinct t; countDistinct b
  | .letE _ t v b _ => countDistinct t; countDistinct v; countDistinct b
  | .mdata _ b => countDistinct b
  | .proj s _ b => modify (fun (x, c) => (x, c.insert s)); countDistinct b
  | _ => pure ()

/-- tree size (no sharing), capped to avoid blowup -/
partial def treeSize (e : Expr) (cap : Nat) : StateM Nat Unit := do
  if (← get) ≥ cap then return
  modify (· + 1)
  match e with
  | .app f a => treeSize f cap; treeSize a cap
  | .lam _ t b _ | .forallE _ t b _ => treeSize t cap; treeSize b cap
  | .letE _ t v b _ => treeSize t cap; treeSize v cap; treeSize b cap
  | .mdata _ b | .proj _ _ b => treeSize b cap
  | _ => pure ()

def median (xs : Array Nat) : Nat :=
  let s := xs.qsort (· < ·)
  if s.size == 0 then 0 else
  if s.size % 2 == 1 then s[s.size / 2]! else (s[s.size/2 - 1]! + s[s.size/2]!) / 2

def jsonStr (s : String) : String := (Json.str s).compress

def timeOne (kenv : Kernel.Environment) (mk : Name → Declaration) : IO (Nat × Option String) := do
  let t0 ← IO.monoNanosNow
  -- fresh name depends on t0, so the kernel call cannot be hoisted or shared across reps
  let d := mk (Name.mkSimple s!"__vlean_timing_{t0}")
  let r := Kernel.Environment.addDeclCore kenv 0 0 d none
  -- force evaluation before stopping the clock
  let res ← match r with
    | .ok env' => pure ((if (env'.find? (Name.mkSimple s!"__vlean_timing_{t0}")).isSome then 1 else 0), none)  -- touch result
    | .error ex => pure (0, some (toString (← (ex.toMessageData {}).toString)))
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, res.2)

def main (args : List String) : IO Unit := do
  let reps := args.head!.toNat!
  let names := args.tail!
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Init}] {} (trustLevel := 0) (loadExts := false)
  let kenv := env.toKernelEnv
  -- index constants by string name
  let mut byStr : Std.HashMap String ConstantInfo := {}
  for (n, ci) in env.constants.toList do
    byStr := byStr.insert (toString n) ci
  IO.eprintln s!"loaded {byStr.size} constants"
  for nm in names do
    -- special validation modes: "BAD:<name>" uses wrong type (True)
    let (bad, nm') := if nm.startsWith "BAD:" then (true, (nm.drop 4).toString) else (false, nm)
    match byStr.get? nm' with
    | none => IO.println s!"\{\"name\":{jsonStr nm},\"error\":\"not found\"}"
    | some ci =>
      let some val := ci.value? (allowOpaque := true)
        | IO.println s!"\{\"name\":{jsonStr nm},\"error\":\"no value\"}"
      let ty := if bad then mkConst ``True else ci.type
      let mk := fun (fresh : Name) => Declaration.thmDecl { name := fresh, levelParams := ci.levelParams, type := ty, value := val }
      let ((_, (seenV, csV))) := (countDistinct val).run ({}, {})
      let ((_, (seenT, _))) := (countDistinct ty).run ({}, {})
      let ((_, (seenTV, csTV))) := (do countDistinct ty; countDistinct val).run ({}, {})
      let cap := 100000000
      let (_, treeV) := (treeSize val cap).run 0
      let (_, treeT) := (treeSize ty cap).run 0
      let mut times : Array Nat := #[]
      let mut err : Option String := none
      for _ in [0:reps] do
        let (t, e) ← timeOne kenv mk
        times := times.push t
        if e.isSome then err := e
      let ms := fun (x : Nat) => (Float.ofNat x) / 1.0e6
      let mn := times.foldl min times[0]!
      let errS := match err with | none => "null" | some s => jsonStr ((s.take 300).toString)
      let kind := match ci with | .thmInfo _ => "thm" | .defnInfo _ => "defn" | .opaqueInfo _ => "opaque" | _ => "other"
      IO.println s!"\{\"name\":{jsonStr nm},\"kind\":\"{kind}\",\"ok\":{err.isNone},\"error\":{errS},\"reps\":{reps},\"min_ms\":{ms mn},\"median_ms\":{ms (median times)},\"all_ms\":{times.map ms |>.toList},\"value_dag\":{seenV.size},\"type_dag\":{seenT.size},\"type_value_dag\":{seenTV.size},\"value_tree\":{treeV},\"type_tree\":{treeT},\"value_consts\":{csV.size},\"consts\":{csTV.size}}"
      (← IO.getStdout).flush
