import Proof.EndToEnd.Prelude.Stream

/-! Commands that check stream declarations in the kernel. Each proves
`step_i`, the acceptance of `decl_i` in front of `env_i`.

`check_values` evaluates the checks of definitions, theorems and axioms.
`check_facts` first proves a list of answered calls, each from earlier ones,
and `check_step` then checks a declaration behind a table of them. The lists
were recorded from a run of the checker with a memo table. They are untrusted
data: the kernel evaluates the checker on every entry. `check_blocks` has
`cbv` run the check of an inductive block, which goes through hash maps. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Prelude

/-- The specification accepts `d` in front of `env`, and installs `next`. -/
def Step (env : ConLeche.Env) (d : ConLeche.Declaration) (next : ConLeche.Env) : Prop :=
  ConLeche.checkDecl .verified (ConLeche.pureOps .verified) pins env d = .ok next

theorem Step.of_checks {d : ConLeche.Declaration} {env next : ConLeche.Env} {t : Table} (ht : t.Holds env)
    (h : checks pins env t d = true)
    (push : env.pushDelta (ConLeche.declConstants d) (ConLeche.declTables d) = next) : Step env d next :=
  push ▸ checkDecl_ok ht h

/-- A block's check never reads the pinned certificates. -/
theorem Step.of_block {d : ConLeche.Declaration} {env next : ConLeche.Env}
    (h : ∀ ps, ConLeche.checkDecl .verified (ConLeche.pureOps .verified) ps env d = .ok next) : Step env d next :=
  h pins

namespace Certify
open Lean Meta Elab Command
open VLean.EndToEnd.Prelude.Stream

/-! ## Quoted facts -/

/-- A fact with quoted terms. `args` are the call's terms, then the answer. -/
structure Quoted where
  kind : Char
  depth : Nat
  args : Array Lean.Expr
  uses : Array Nat
  deriving Inhabited

/-- The names, levels, terms and facts read so far. A back reference to a
term counts from the end. -/
structure Decoder where
  names : Array Lean.Expr := #[mkConst ``ConLeche.Name.anonymous]
  levels : Array Lean.Expr := #[mkConst ``ConLeche.Level.zero]
  terms : Array Lean.Expr := #[]
  facts : Array Quoted := #[]

namespace Decoder

private def nat (s : String) : Lean.Expr := mkRawNatLit s.toNat!
private def bool (b : Bool) : Lean.Expr := mkConst (if b then ``true else ``false)

private def levelType : Lean.Expr := mkConst ``ConLeche.Level

/-- Reads one line: a name (`s`, `n`), a level (`S`, `M`, `I`, `P`), a term
(`b v o c a l p e i j`), or a fact (`C H W T O D`) with the facts it uses. -/
def line (s : Decoder) (l : String) : MetaM Decoder := do
  let name (i : String) := s.names[i.toNat!]!
  let level (i : String) := s.levels[i.toNat!]!
  let term (i : String) := s.terms[s.terms.size - i.toNat!]!
  let addName (e : Lean.Expr) := { s with names := s.names.push e }
  let addLevel (e : Lean.Expr) := { s with levels := s.levels.push e }
  let add (c : Lean.Name) (args : Array Lean.Expr) :=
    { s with terms := s.terms.push (mkAppN (mkConst (`ConLeche.Expr ++ c)) args) }
  let fact (kind : Char) (d : String) (args : Array Lean.Expr) (uses : List String) :=
    { s with facts := s.facts.push { kind, depth := d.toNat!, args, uses := (uses.map (·.toNat!)).toArray } }
  match l.splitOn " " with
  | ["s", p, x] => return addName (mkApp2 (mkConst ``ConLeche.Name.str) (name p) (mkStrLit x))
  | ["n", p, x] => return addName (mkApp2 (mkConst ``ConLeche.Name.num) (name p) (nat x))
  | ["S", u] => return addLevel (mkApp (mkConst ``ConLeche.Level.succ) (level u))
  | ["M", u, v] => return addLevel (mkApp2 (mkConst ``ConLeche.Level.max) (level u) (level v))
  | ["I", u, v] => return addLevel (mkApp2 (mkConst ``ConLeche.Level.imax) (level u) (level v))
  | ["P", n] => return addLevel (mkApp (mkConst ``ConLeche.Level.param) (name n))
  | ["b", i] => return add `bvar #[nat i]
  | ["v", i, t] => return add `fvar #[nat i, term t]
  | ["o", u] => return add `sort #[level u]
  | "c" :: n :: us => return add `const #[name n, us.foldr
      (fun u t => mkApp3 (mkConst ``List.cons [0]) levelType (level u) t) (mkApp (mkConst ``List.nil [0]) levelType)]
  | ["a", f, x] => return add `app #[term f, term x]
  | ["l", t, x] => return add `lam #[term t, term x]
  | ["p", t, x] => return add `forallE #[term t, term x]
  | ["e", t, v, x] => return add `letE #[term t, term v, term x]
  | ["i", n] => return add `lit #[mkApp (mkConst ``ConLeche.Literal.natVal) (nat n)]
  | ["j", n, i, x] => return add `proj #[name n, nat i, term x]
  | "C" :: d :: e :: r :: uses => return fact 'C' d #[term e, term r] uses
  | "H" :: d :: e :: r :: uses => return fact 'H' d #[term e, term r] uses
  | "W" :: d :: e :: r :: uses => return fact 'W' d #[term e, term r] uses
  | "T" :: d :: e :: r :: uses => return fact 'T' d #[term e, term r] uses
  | "O" :: d :: e :: r :: uses => return fact 'O' d #[term e, term r] uses
  | "D" :: d :: a :: b :: r :: uses => return fact 'D' d #[term a, term b, bool (r == "1")] uses
  | _ => throwError "malformed line {l}"

end Decoder

namespace Quoted

/-- The `Fact`. -/
def quote (f : Quoted) : Lean.Expr :=
  let d := mkRawNatLit f.depth
  match f.kind with
  | 'C' => mkAppN (mkConst ``Fact.core) (#[mkConst ``true, d] ++ f.args)
  | 'H' => mkAppN (mkConst ``Fact.core) (#[mkConst ``false, d] ++ f.args)
  | 'W' => mkAppN (mkConst ``Fact.whnf) (#[d] ++ f.args)
  | 'T' => mkAppN (mkConst ``Fact.infer) (#[d] ++ f.args)
  | 'O' => mkAppN (mkConst ``Fact.inferIO) (#[d] ++ f.args)
  | _ => mkAppN (mkConst ``Fact.defeq) (#[d] ++ f.args)

private def exprT : Lean.Expr := mkConst ``ConLeche.Expr
private def pairT (a b : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``Prod [0, 0]) a b
private def pair (a b x y : Lean.Expr) : Lean.Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) a b x y
private def answerT : Lean.Expr := pairT exprT (mkConst ``Bool)

/-- The type of a table's entries, and this fact's entry. -/
def entryType (kind : Char) : Lean.Expr := pairT exprT (if kind == 'D' then answerT else exprT)
def entry (f : Quoted) : Lean.Expr :=
  if f.kind == 'D' then pair exprT answerT f.args[0]! (pair exprT (mkConst ``Bool) f.args[1]! f.args[2]!)
  else pair exprT exprT f.args[0]! f.args[1]!

end Quoted

/-- One search tree of a table, with the proof that its entries hold. `known`
gives each fact with its theorem. -/
partial def tree (env : Lean.Expr) (kind : Char) (known : Array (Quoted × Lean.Expr)) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let α := Quoted.entryType kind
  let P ← withLocalDeclD `d (mkConst ``Nat) fun d => withLocalDeclD `x α fun x => do
    let key ← mkAppM ``Prod.fst #[x]
    let ans ← mkAppM ``Prod.snd #[x]
    let args ← if kind == 'D' then pure #[key, ← mkAppM ``Prod.fst #[ans], ← mkAppM ``Prod.snd #[ans]]
      else pure #[key, ans]
    -- only the shape of the fact matters here
    let body := (Quoted.quote { kind, depth := 0, args, uses := #[] }).replace fun e =>
      if e == mkRawNatLit 0 then some d else .none
    mkLambdaFVars #[d, x] (mkApp2 (mkConst ``Fact.Holds) env body)
  let mut depths : Array (Nat × Array (Quoted × Lean.Expr)) := #[]
  for (f, h) in (known.filter (·.1.kind == kind)).insertionSort (·.1.depth < ·.1.depth) do
    if depths.back?.any (·.1 == f.depth) then
      depths := depths.modify (depths.size - 1) fun (k, v) => (k, v.push (f, h))
    else depths := depths.push (f.depth, #[(f, h)])
  let rec go (lo hi : Nat) : Lean.Expr × Lean.Expr := Id.run do
    if lo ≥ hi then
      return (mkApp (mkConst ``Tree.leaf) (mkApp (mkConst ``List [0]) α), mkApp2 (mkConst ``Tree.all_leaf) α P)
    let mid := (lo + hi) / 2
    let (l, hl) := go lo mid
    let (r, hr) := go (mid + 1) hi
    let (depth, fs) := depths[mid]!
    let k := mkRawNatLit depth
    let Pk := (mkApp P k).headBeta
    let (v, hv) := fs.foldr (init := (mkApp (mkConst ``List.nil [0]) α, mkApp2 (mkConst ``all_nil) α Pk))
      fun (f, h) (t, ht) => (mkApp3 (mkConst ``List.cons [0]) α f.entry t,
        mkAppN (mkConst ``all_cons) #[α, Pk, f.entry, t, h, ht])
    return (mkApp5 (mkConst ``Tree.node) (mkApp (mkConst ``List [0]) α) l k v r,
      mkAppN (mkConst ``Tree.all_node) #[α, P, l, r, k, v, hl, hv, hr])
  return go 0 depths.size

/-- A table of proved facts, with the proof that it holds. -/
def table (env : Lean.Expr) (known : Array (Quoted × Lean.Expr)) : MetaM (Lean.Expr × Lean.Expr) := do
  if known.isEmpty then return (mkConst ``Table.empty, mkApp (mkConst ``Table.empty_holds) env)
  let trees ← "CHWTOD".toList.toArray.mapM (tree env · known)
  let t := mkAppN (mkConst ``Table.mk) (trees.map (·.1))
  return (t, mkAppN (mkConst ``Table.Holds.mk) (#[env, t] ++ trees.map (·.2)))

private def reflTrue : Lean.Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)

private def addThm (name : Lean.Name) (type value : Lean.Expr) : MetaM Unit := do
  let type := ShareCommon.shareCommon' type
  let value := ShareCommon.shareCommon' value
  addDecl <| .thmDecl { name, levelParams := [], type, value }

/-- Reads a proved fact back from its theorem. -/
def known (i n : Nat) : MetaM (Quoted × Lean.Expr) := do
  let name := nameAt s!"fact_{i}" n
  let fact := (← getConstInfo name).type.appArg!
  let args := fact.getAppArgs
  let (kind, args) := match fact.getAppFn.constName! with
    | ``Fact.core => (if args[0]!.isConstOf ``true then 'C' else 'H', args.drop 1)
    | ``Fact.whnf => ('W', args)
    | ``Fact.infer => ('T', args)
    | ``Fact.inferIO => ('O', args)
    | _ => ('D', args)
  return ({ kind, depth := args[0]!.rawNatLit?.get!, args := args.drop 1, uses := #[] }, mkConst name)

private def exports (env : Lean.Expr) (size : Nat) (out : Array (Nat × Nat × Quoted)) :
    Lean.Expr × Lean.Expr × Array (Nat × Quoted × (Lean.Expr → Lean.Expr)) :=
  go 0 out.size
where
  /-- The conjunction of the facts from `lo` to `hi`, its proof, and each
  fact with its projection. -/
  go (lo hi : Nat) : Lean.Expr × Lean.Expr × Array (Nat × Quoted × (Lean.Expr → Lean.Expr)) :=
    if _h : hi ≤ lo + 1 then
      let (n, pos, f) := out[lo]!
      (mkApp2 (mkConst ``Fact.Holds) env f.quote, .bvar (size - 1 - pos), #[(n, f, id)])
    else
      let mid := (lo + hi) / 2
      let (A, a, as) := go lo mid
      let (B, b, bs) := go mid hi
      (mkApp2 (mkConst ``And) A B, mkApp4 (mkConst ``And.intro) A B a b,
        as.map (fun (n, f, p) => (n, f, fun h => p (mkApp3 (mkConst ``And.left) A B h))) ++
        bs.map (fun (n, f, p) => (n, f, fun h => p (mkApp3 (mkConst ``And.right) A B h))))
  termination_by hi - lo

/-- Proves a run of facts of declaration `i`, the first numbered `n`, each
from facts before it, and exports the ones in `out`. The kernel keeps its
caches for the whole theorem, so one theorem proves the run. -/
def proveFacts (i n : Nat) (fs : Array Quoted) (out : Array Nat) : MetaM Unit := do
  let env := mkConst (nameAt "env" i)
  let mut haves := #[]
  for f in fs, pos in [0:fs.size] do
    let uses ← f.uses.mapM fun k =>
      if k < n then known i k else pure (fs[k - n]!, .bvar (pos - 1 - (k - n)))
    let (t, ht) ← table env uses
    haves := haves.push (mkApp2 (mkConst ``Fact.Holds) env f.quote,
      mkAppN (mkConst ``Fact.holds) #[env, t, ht, f.quote, reflTrue])
  let (type, body, projections) := exports env fs.size (out.map fun k => (k, k - n, fs[k - n]!))
  let value := haves.foldr (init := body) fun (t, h) body => .letE `h t h body true
  let run := nameAt s!"facts_{i}" n
  addThm run type value
  for (k, f, p) in projections do
    addThm (nameAt s!"fact_{i}" k) (mkApp2 (mkConst ``Fact.Holds) env f.quote) (p (mkConst run))

/-- Proves `step_i` from the facts in `uses`. -/
def proveStep (i : Nat) (uses : Array (Quoted × Lean.Expr)) : MetaM Unit := do
  let env := mkConst (nameAt "env" i)
  let next := mkConst (nameAt "env" (i + 1))
  let decl := mkConst (nameAt "decl" i)
  let (t, ht) ← table env uses
  addThm (nameAt "step" i) (mkApp3 (mkConst ``Step) env decl next) <|
    mkAppN (mkConst ``Step.of_checks) #[decl, env, next, t, ht, reflTrue,
      mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``ConLeche.Env) next]

end Certify

/-- `check_values a b` proves `step_i` for every definition, theorem and
axiom with `a ≤ i < b`, except the listed ones. -/
syntax "check_values " num num (" except " num+)? : command

open Certify Lean Elab Command in
elab_rules : command
  | `(check_values $a $b $[except $skip*]?) => liftTermElabM do
    let skip := (skip.getD #[]).map (·.getNat)
    let ds := stream.toArray
    for i in skip do
      unless a.getNat ≤ i && i < b.getNat && isValue ds[i]! do
        throwError "declaration {i} is not a value of this range"
    for i in [a.getNat:b.getNat] do
      if isValue ds[i]! && !skip.contains i then proveStep i #[]

open Certify Lean Elab Command in
/-- `check_facts i from n "…"` proves the listed facts of declaration `i`,
numbered from `n`. A line `= k …` closes a run and exports its facts `k …`. -/
elab "check_facts " i:num " from " n:num s:str : command => liftTermElabM do
  let mut dec : Decoder := {}
  let mut n := n.getNat
  for l in s.getString.splitOn "\n" do
    if l.isEmpty then continue
    if l.startsWith "=" then
      proveFacts i.getNat n dec.facts (((l.splitOn " ").drop 1).map (·.toNat!)).toArray
      n := n + dec.facts.size
      dec := { dec with facts := #[] }
    else dec ← dec.line l

open Certify Lean Elab Command in
/-- `check_step i using n …` proves `step_i` behind a table of facts. -/
elab "check_step " i:num " using " ns:num* : command => liftTermElabM do
  proveStep i.getNat (← ns.mapM (known i.getNat ·.getNat))

open Certify Lean in
/-- `check_blocks i …` proves `step_i` for inductive blocks. It needs the
`cbv_eval` rules for the checker's hash maps and its knot in scope. -/
macro "check_blocks " is:num* : command => do
  let name (kind : String) (i : Nat) := mkIdent (Stream.nameAt kind i)
  let steps ← is.mapM fun i => `(command| theorem $(mkIdent (`_root_ ++ Stream.nameAt "step" i.getNat)) :
    Step $(name "env" i.getNat) $(name "decl" i.getNat) $(name "env" (i.getNat + 1)) :=
      Step.of_block fun _ => by cbv)
  return ⟨mkNullNode steps⟩

end VLean.EndToEnd.Prelude
