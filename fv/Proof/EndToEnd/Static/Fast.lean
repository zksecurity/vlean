import Proof.EndToEnd.Static
import Proof.K.Load.Sites
import Proof.K.Load.Quotation

/-! Copies of the static checks that the kernel evaluates faster.

Almost all of the time goes into searches for an expression or an interaction
in a list, where nearly every comparison fails. `Fast.decExpr` compares hashes
first. The kernel computes the hash of each shared term once, so a failed
comparison costs a few steps. `mirror_checks` copies every definition that a
check uses, with the faster equality tests and list functions in place of the
original ones, and proves each copy equal to its original. -/

set_option autoImplicit false

namespace VLean.EndToEnd.StaticChecks.Fast
open Swirl

/-! ## Equality by hash -/

private def modulus : Nat := 2305843009213693951

private def node (tag x y : Nat) : Nat :=
  Nat.mod (Nat.add (Nat.mul (Nat.add (Nat.mul x 1000003) y) 16) tag) modulus

noncomputable def hash (e : Swirl.Expr) : Nat :=
  Swirl.Expr.rec (motive := fun _ => Nat) (fun v => node 0 v.val 0) (node 1 0) (node 2 0) (node 3 0) (node 4 0)
    5 6 7 (fun _ _ => node 8) (fun _ _ => node 9) (fun _ _ => node 10) (fun _ => node 11 0) e

noncomputable def hashAll (es : List Swirl.Expr) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun e _ more => node 12 (hash e) more) es

noncomputable def hashSent (it : Interaction) : Nat :=
  Interaction.rec (motive := fun _ => Nat)
    (fun bus message count weight => node 13 (node 14 bus (hashAll message)) (node 15 weight (hash count))) it

/-- Compare hashes, and use `full` when they agree. -/
def decide' {α : Type} (key : α → Nat) (full : DecidableEq α) (a b : α) : Decidable (a = b) :=
  Bool.rec (motive := fun t => Nat.beq (key a) (key b) = t → Decidable (a = b))
    (fun h => isFalse fun same => by
      rw [same, Nat.beq_refl] at h
      cases h)
    (fun _ => full a b) (Nat.beq (key a) (key b)) rfl

noncomputable def decExpr : DecidableEq Swirl.Expr := decide' hash instDecidableEqExpr
noncomputable def decInteraction : DecidableEq Interaction := decide' hashSent instDecidableEqInteraction

theorem decExpr_eq : @instDecidableEqExpr = decExpr := Subsingleton.elim _ _
theorem decInteraction_eq : @instDecidableEqInteraction = decInteraction := Subsingleton.elim _ _

/-! ## Lists -/

universe u
variable {α : Type u}

noncomputable def all (l : List α) (p : α → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ more => bif p x then more else false) l
noncomputable def any (l : List α) (p : α → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ more => bif p x then true else more) l
noncomputable def elem [BEq α] (a : α) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ more => bif a == x then true else more) l

theorem all_eq : @List.all = @all.{u} := by
  funext α l p
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.all_cons, ih]; change _ = bif p x then _ else _; cases p x <;> rfl
theorem any_eq : @List.any = @any.{u} := by
  funext α l p
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.any_cons, ih]; change _ = bif p x then _ else _; cases p x <;> rfl
theorem elem_eq : @List.elem = @elem.{u} := by
  funext α _ a l
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.elem_cons, ih]; change _ = bif a == x then _ else _; cases a == x <;> rfl

noncomputable def mem [BEq α] [LawfulBEq α] (a : α) (l : List α) : Decidable (a ∈ l) :=
  Bool.rec (motive := fun t => elem a l = t → Decidable (a ∈ l))
    (fun h => isFalse fun m => by
      rw [← elem_eq, List.elem_iff.mpr m] at h
      cases h)
    (fun h => isTrue (List.elem_iff.mp (by rw [elem_eq]; exact h))) (elem a l) rfl
theorem mem_eq : @List.instDecidableMemOfLawfulBEq = @mem.{u} := by
  funext α _ _ a l
  exact Subsingleton.elim _ _

/-! ## Copies -/

open Lean Meta Elab Command
open K.Load.Quotation

/-- The replacements that start the copying. -/
private def base : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``instDecidableEqExpr, ``decExpr, ``decExpr_eq),
  (``instDecidableEqInteraction, ``decInteraction, ``decInteraction_eq),
  (``List.all, ``all, ``all_eq), (``List.any, ``any, ``any_eq), (``List.elem, ``elem, ``elem_eq),
  (``List.instDecidableMemOfLawfulBEq, ``mem, ``mem_eq)]

private def copyName (n : Lean.Name) : Lean.Name :=
  `VLean.EndToEnd.StaticChecks.Copy ++ Lean.Name.mkSimple n.toString

/-- The copy of a constant and the proof that they are equal. -/
def copy? (env : Environment) (n : Lean.Name) : Option (Lean.Name × Lean.Name) :=
  match base.lookup n with
  | some r => some r
  | none =>
    let c := copyName n
    if env.contains c then some (c, c ++ `eq) else none

/-- Replace all constants of `e` that have a copy. The result comes with a
proof of `e = e'`, unless nothing changes. -/
def replace (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let env ← getEnv
  let mut found : Array Lean.Expr := #[]
  let mut seen : Std.HashSet Lean.Expr := {}
  for c in e.foldConsts #[] (fun n ns => ns.push n) do
    if (copy? env c).isNone then continue
    -- all instances of the constant, with their universe levels
    let hits ← IO.mkRef (#[] : Array Lean.Expr)
    let _ ← Core.transform e (pre := fun t => do
      if t.isConstOf c then hits.modify (·.push t)
      return .continue)
    for t in ← hits.get do
      unless seen.contains t do
        seen := seen.insert t
        found := found.push t
  if found.isEmpty then return none
  let mut current := e
  let mut whole : Option Lean.Expr := none
  let ty ← inferType e
  let level ← getLevel ty
  for t in found do
    let some (c, h) := copy? env t.constName! | throwError "missing copy"
    let new := mkConst c t.constLevels!
    let h := mkConst h t.constLevels!
    let tT ← inferType t
    let next ← withLocalDeclD `c tT fun x => do
      let open_ := current.replace fun s => if s == t then some x else none
      mkLambdaFVars #[x] open_
    let after := current.replace fun s => if s == t then some new else none
    let step := mkAppN (mkConst ``congrArg [← getLevel tT, level]) #[tT, ty, t, new, next, h]
    whole := some <| match whole with
      | none => step
      | some first => mkAppN (mkConst ``Eq.trans [level]) #[ty, e, current, after, first, step]
    current := after
  return whole.map fun h => (current, h)

private def add (decl : Declaration) : CoreM Unit := do
  setEnv (← ofExceptKernelException ((← getEnv).addDeclCore 0 100000 decl none))

private def addCopy (info : DefinitionVal) (value h : Lean.Expr) : MetaM Unit := do
  let us := info.levelParams.map Lean.Level.param
  let c := copyName info.name
  let sort ← getLevel info.type
  let same := mkApp3 (mkConst ``Eq [sort]) info.type (mkConst info.name us) (mkConst c us)
  add (.defnDecl { info with name := c, value, all := [c] })
  add (.thmDecl { name := c ++ `eq, levelParams := info.levelParams, type := same, value := h })

/-- Copy `n`, after all constants that its value uses. A definition stays as it
is when its copy does not type check. -/
private partial def visit (n : Lean.Name) : StateRefT Lean.NameSet MetaM Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if (base.lookup n).isSome then return
  let some (.defnInfo info) := (← getEnv).find? n | return
  for c in info.value.getUsedConstants do visit c
  let env ← getEnv
  try
    if let some (value, h) ← replace info.value then addCopy info value h
  catch _ => setEnv env

/-- The definitions in the types of a record of checks. -/
private partial def roots : MetaM (Array Lean.Name) := do
  let mut todo := #[``StaticChecks]
  let mut seen : Lean.NameSet := {}
  let mut out := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match ← getConstInfo n with
    | .inductInfo info =>
      for c in info.ctors do
        for k in (← getConstInfo c).type.getUsedConstants do todo := todo.push k
    | .defnInfo _ => out := out.push n
    | _ => pure ()
  return out

/-- Copy all definitions that the static checks and the index walk use. -/
elab "mirror_checks" : command => liftTermElabM do
  let go : StateRefT Lean.NameSet MetaM Unit := do
    visit ``K.Load.scan
    for n in ← roots do visit n
  discard <| go.run {}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
mirror_checks

end VLean.EndToEnd.StaticChecks.Fast
