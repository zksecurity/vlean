import Proof.K.Load.Segments
import Proof.K.Load.Composition
import Proof.K.CandidateSlots

/-! The command `certify_airs`. It decodes AIRs at elaboration time and
states each result as a term with shared nodes, `Loaded.air i`. It then cuts
the text at the borders of nodes and interactions, and adds one theorem per
segment. All results of the decoder in this file are untrusted. The kernel
compares every segment with the text of the exported file. -/

set_option autoImplicit false

namespace VLean.K.Load

/-- The strings of an AIR, chunk by chunk. -/
theorem texts_cons {g : List Piece} {gs : List (List Piece)} {c : String} {cs : List String}
    (first : text g = c) (second : gs.map text = cs) : (g :: gs).map text = c :: cs := by
  rw [List.map_cons, first, second]

theorem decode_of_texts {groups : List (List Piece)} {chunks : List String} {slots : Array SetupSlot}
    {air : Swirl.Air} (texts : groups.map text = chunks)
    (decoded : decodeAir (groups.map text).toArray slots = some air) :
    decodeAir chunks.toArray slots = some air := texts ▸ decoded

namespace Certify
open Lean Meta Elab Command

/-! ## Quotation -/

private def nat (n : Nat) : Lean.Expr := mkRawNatLit n
private def natT : Lean.Expr := mkConst ``Nat
private def boolT : Lean.Expr := mkConst ``Bool
private def exprT : Lean.Expr := mkConst ``Swirl.Expr
private def busT : Lean.Expr := mkConst ``Swirl.Interaction
private def pieceT : Lean.Expr := mkConst ``Piece
private def stringT : Lean.Expr := mkConst ``String

private def listT (ty : Lean.Expr) : Lean.Expr := mkApp (mkConst ``List [0]) ty
private def optionT (ty : Lean.Expr) : Lean.Expr := mkApp (mkConst ``Option [0]) ty
private def pairT (a b : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``Prod [0, 0]) a b
private def some' (ty x : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``some [0]) ty x
private def pair (a b x y : Lean.Expr) : Lean.Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) a b x y
private def refl (ty x : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``Eq.refl [1]) ty x
private def eq (ty x y : Lean.Expr) : Lean.Expr := mkApp3 (mkConst ``Eq [1]) ty x y
private def yes : Lean.Expr := refl boolT (mkConst ``true)

private def list (ty : Lean.Expr) (xs : Array Lean.Expr) : Lean.Expr :=
  xs.foldr (fun x t => mkApp3 (mkConst ``List.cons [0]) ty x t) (mkApp (mkConst ``List.nil [0]) ty)

private def node (c : Lean.Name) (args : Array Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst (``Swirl.Expr ++ c)) args

/-- A field literal, given by its representative. -/
private def field (n : Nat) : Lean.Expr :=
  let p := nat 2013265921
  let lt := mkApp4 (mkConst ``LT.lt [0]) natT (mkConst ``instLTNat) (nat n) p
  mkApp3 (mkConst ``Fin.mk) p (nat n)
    (mkApp3 (mkConst ``of_decide_eq_true) lt (mkApp2 (mkConst ``Nat.decLt) (nat n) p) yes)

/-! ## The decoder -/

/-- The digit values of an AIR's characters, and the end of each number. -/
private structure Tokens where
  digits : Array Nat
  values : Array Nat
  ends : Array Nat

private def digit (c : Char) : Nat :=
  let n := c.toNat
  if n ≥ 97 then n - 61 else if n == 95 then 63 else if n ≥ 65 then n - 55
    else if n ≥ 48 then n - 48 else 62

private def tokens (chunks : Array String) : Tokens := Id.run do
  let mut digits := #[]
  let mut values := #[]
  let mut ends := #[]
  let mut value := 0
  let mut factor := 1
  for chunk in chunks do
    for c in chunk.toList do
      let d := digit c
      digits := digits.push d
      value := value + d % 32 * factor
      factor := factor * 32
      if d < 32 then
        values := values.push value
        ends := ends.push digits.size
        value := 0
        factor := 1
  return { digits, values, ends }

/-- The segment that holds the digits from `a` to `b`. -/
private def Tokens.piece (t : Tokens) (a b : Nat) : Lean.Expr :=
  let s := (t.digits.extract a b).foldr (fun d acc => d + 64 * acc) 1
  pair natT natT (nat (b - a)) (nat s)

/-- The digit position after `k` numbers. -/
private def Tokens.stop (t : Tokens) (k : Nat) : Nat := if k == 0 then 0 else t.ends[k - 1]!

/-- One node, and how many numbers follow its tag. -/
private def quoteNode (nodes : Array Lean.Expr) (tag a b : Nat) (slot : Option SetupSlot) :
    Lean.Expr × Nat :=
  match slot with
  | some p => (node `param #[nat p.param], 1)
  | none => match tag with
    | 0 => (node `lit #[field a], 1)
    | 1 => (node `cur #[nat a], 1)
    | 2 => (node `next #[nat a], 1)
    | 3 => (node `pv #[nat a], 1)
    | 4 => (node `first #[], 0)
    | 5 => (node `last #[], 0)
    | 6 => (node `transition #[], 0)
    | 7 => (node `add #[nodes[a]!, nodes[b]!], 2)
    | 8 => (node `sub #[nodes[a]!, nodes[b]!], 2)
    | 9 => (node `mul #[nodes[a]!, nodes[b]!], 2)
    | _ => (node `neg #[nodes[a]!], 1)

/-- The trie of the nodes `i`, `i + step`, and so on. -/
private partial def quoteTable (nodes : Array Lean.Expr) (i step : Nat) : Lean.Expr :=
  if step ≥ nodes.size then
    mkApp (mkConst ``Table.leaf) (nodes[i]?.getD (node `first #[]))
  else
    mkApp2 (mkConst ``Table.fork) (quoteTable nodes i (2 * step)) (quoteTable nodes (i + step) (2 * step))

/-- A list read from the text, cut into runs. Each run has its first and last
number in the text, and its items. -/
private structure Run where
  first : Nat
  last : Nat
  items : Array Lean.Expr

/-- Largest number of nodes, and of numbers in a list, in one segment. -/
private def nodeLimit : Nat := 128
private def listLimit : Nat := 512

private def proof (name : Lean.Name) (type value : Lean.Expr) : CoreM Lean.Expr := do
  addDecl (.thmDecl { name, levelParams := [], type, value })
  return mkConst name

private def define (name : Lean.Name) (type value : Lean.Expr) : CoreM Lean.Expr := do
  addDecl (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  return mkConst name

/-- `Adds` for all runs of a list, one theorem for each. -/
private def addsList (base : Lean.Name) (toks : Tokens) (runs : Array Run)
    (ty step table size : Lean.Expr) (rule : Lean.Name) : CoreM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let mut proofs := #[]
  let adds := fun ds k es => mkAppN (mkConst ``Adds) #[ty, step, ds, k, es]
  for h : j in [:runs.size] do
    let run := runs[j]
    let p := toks.piece (toks.stop run.first) (toks.stop run.last)
    let es := list ty run.items
    let k := nat run.items.size
    let ds := mkApp2 (mkConst ``digits) (.proj ``Prod 0 p) (.proj ``Prod 1 p)
    let value := mkAppN (mkConst rule)
      #[table, size, k, p, es, yes, refl (optionT (listT ty)) (some' (listT ty) es)]
    proofs := proofs.push (p, k, es, ← proof (.num base j) (adds ds k es) value)
  let mut whole := mkApp2 (mkConst ``Adds.nil) ty step
  let mut ps := list pieceT #[]
  let mut total := nat 0
  let mut all := list ty #[]
  for (p, k, es, h) in proofs.reverse do
    whole := mkAppN (mkConst ``Adds.cons) #[ty, step, p, ps, k, total, es, all, h, whole]
    ps := mkApp3 (mkConst ``List.cons [0]) pieceT p ps
    total := mkApp2 (mkConst ``Nat.add) k total
    all := mkAppN (mkConst ``List.append [0]) #[ty, es, all]
  return (ps, all, whole)

/-- Certify the AIR with index `i`. -/
def air (i : Nat) (chunks : Array String) (slots : Array SetupSlot) : CoreM Unit := do
  let base := `VLean.K.Loaded ++ Lean.Name.mkSimple s!"a{i}"
  let toks := tokens chunks
  let v (j : Nat) : Nat := toks.values[j]?.getD 0
  let slotsE := mkApp (mkConst ``Generated.candidateSlots) (nat i)
  -- Nodes
  let size := v 1
  let mut at_ := 2
  let mut used := 0
  let mut nodes : Array Lean.Expr := #[]
  let mut starts := #[at_]
  let mut counts := #[0]
  for j in [:size] do
    let slot := slots[used]?.filter fun p => p.node == j
    let (e, k) := quoteNode nodes (v at_) (v (at_ + 1)) (v (at_ + 2)) slot
    nodes := nodes.push e
    at_ := at_ + 1 + k
    if slot.isSome then used := used + 1
    starts := starts.push at_
    counts := counts.push used
  let zeroAt := at_
  -- Zeros
  let mut zeroRuns := #[]
  let zeros := v at_
  at_ := at_ + 1
  for j in [:(zeros + listLimit - 1) / listLimit] do
    let n := min listLimit (zeros - j * listLimit)
    let items := (Array.range n).map fun k => nodes[v (at_ + k)]!
    zeroRuns := zeroRuns.push { first := at_, last := at_ + n, items }
    at_ := at_ + n
  let busAt := at_
  -- Interactions
  let sent := v at_
  at_ := at_ + 1
  let mut busRuns := #[]
  let mut first := at_
  let mut items := #[]
  for _ in [:sent] do
    let n := v (at_ + 3)
    let here := at_
    let message := (Array.range n).map fun k => nodes[v (here + 4 + k)]!
    items := items.push (mkApp4 (mkConst ``Swirl.Interaction.mk) (nat (v at_)) (list exprT message)
      nodes[v (at_ + 2)]! (nat (v (at_ + 1))))
    at_ := at_ + 4 + n
    if at_ - first ≥ listLimit then
      busRuns := busRuns.push { first, last := at_, items }
      first := at_
      items := #[]
  if at_ > first then busRuns := busRuns.push { first, last := at_, items }
  -- Definitions
  let table ← define (base ++ `table) (mkConst ``Table) (quoteTable nodes 0 1)
  let sizeE := nat size
  let nodesOf (n : Lean.Expr) := mkApp2 (mkConst ``Table.nodes) table n
  -- Node segments

  let answerT := pairT (listT exprT) natT
  let stateT := pairT (mkApp (mkConst ``Array [0]) exprT) natT
  let state (n u : Nat) := pair (mkApp (mkConst ``Array [0]) exprT) natT (nodesOf (nat n)) (nat u)
  let step := mkApp (mkConst ``nodeStep) slotsE
  let mut parts := #[]
  for j in [:(size + nodeLimit - 1) / nodeLimit] do
    let i := j * nodeLimit
    let k := min nodeLimit (size - i)
    let p := toks.piece (toks.stop starts[i]!) (toks.stop starts[i + k]!)
    let (a, b) := (counts[i]!, counts[i + k]!)
    let answer := some' answerT (pair (listT exprT) natT
      (mkApp3 (mkConst ``Table.slice) table (nat i) (nat k)) (nat b))
    let type := mkAppN (mkConst ``Span) #[stateT, step,
      mkApp2 (mkConst ``digits) (.proj ``Prod 0 p) (.proj ``Prod 1 p),
      nat i, nat k, state i a, state (i + k) b]
    let value := mkAppN (mkConst ``Span.of_nodes)
      #[table, slotsE, p, nat i, nat k, nat a, nat b, yes, refl (optionT answerT) answer]
    parts := parts.push (p, i, k, a, b, ← proof (.num (base ++ `nodes) j) type value)
  let mut spans := mkApp4 (mkConst ``Span.nodes_nil) table slotsE sizeE (nat used)
  let mut ns := list pieceT #[]
  let mut left := 0
  for (p, i, k, a, b, h) in parts.reverse do
    spans := mkAppN (mkConst ``Span.nodes_cons) #[table, slotsE, p, ns, nat i, nat (i + k), nat k, nat left,
      sizeE, nat a, nat b, nat used, h, refl natT (nat (i + k)), spans]
    ns := mkApp3 (mkConst ``List.cons [0]) pieceT p ns
    left := left + k
  -- Lists
  let arrayNodes := nodesOf sizeE
  let (zs, zeroList, zeroProof) ← addsList (base ++ `zeros) toks zeroRuns exprT
    (mkApp (mkConst ``refStep) arrayNodes) table sizeE ``Adds.of_refs
  let (bs, busList, busProof) ← addsList (base ++ `buses) toks busRuns busT
    (mkApp (mkConst ``busStep) arrayNodes) table sizeE ``Adds.of_buses
  let airE := mkApp3 (mkConst ``Swirl.Air.mk) (nat i) (list exprT (zeroRuns.flatMap (·.items)))
    (list busT (busRuns.flatMap (·.items)))
  let airC ← define (base ++ `air) (mkConst ``Swirl.Air) airE
  -- Chunks
  let mut texts := refl (listT stringT) (list stringT #[])
  let mut groups := list (listT pieceT) #[]
  let mut strings := list stringT #[]
  let mut stop := toks.digits.size
  for j in [:chunks.size] do
    let j := chunks.size - 1 - j
    let chunk := chunks[j]!
    let start := stop - chunk.length
    let g := list pieceT <| (Array.range ((chunk.length + 255) / 256)).map fun k =>
      toks.piece (start + 256 * k) (min stop (start + 256 * (k + 1)))
    let c := mkStrLit chunk
    let h ← proof (.num (base ++ `text) j) (eq stringT (mkApp (mkConst ``text) g) c) (refl stringT c)
    texts := mkAppN (mkConst ``texts_cons) #[g, groups, c, strings, h, texts]
    groups := mkApp3 (mkConst ``List.cons [0]) (listT pieceT) g groups
    strings := mkApp3 (mkConst ``List.cons [0]) stringT c strings
    stop := start
  let single (k : Nat) := toks.piece (toks.stop k) (toks.stop (k + 1))
  let decoded := mkAppN (mkConst ``decode_of_segments) #[groups, slotsE, table,
    nat i, sizeE, nat zeros, nat sent, nat used, toks.piece 0 (toks.stop 2), single zeroAt, single busAt,
    ns, zs, bs, zeroList, busList, yes, yes, yes, yes,
    refl (optionT (pairT natT natT)) (some' (pairT natT natT) (pair natT natT (nat i) sizeE)),
    spans, refl natT (nat used),
    refl (optionT natT) (some' natT (nat zeros)), zeroProof,
    refl (optionT natT) (some' natT (nat sent)), busProof]
  let arrayE := mkApp2 (mkConst ``List.toArray [0]) stringT strings
  let type := eq (optionT (mkConst ``Swirl.Air)) (mkApp2 (mkConst ``decodeAir) arrayE slotsE)
    (some' (mkConst ``Swirl.Air) airC)
  discard <| proof (base ++ `decoded) type
    (mkAppN (mkConst ``decode_of_texts) #[groups, strings, slotsE, airC, texts, decoded])

/-- `certify_airs a b` certifies the AIRs with index `a` to `b`. -/
elab "certify_airs " a:num b:num : command => liftCoreM do
  for i in [a.getNat : b.getNat + 1] do
    air i (Generated.encodedAirs[i]?.getD #[]) (Generated.candidateSlots i)

end Certify
end VLean.K.Load
