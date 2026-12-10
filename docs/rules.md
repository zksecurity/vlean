# vlean rule catalog

The native reference checker (`crates/vlean-refcheck`) and the circuit (`crates/vlean-circuit`)
implement this catalog; every rule of the inventory in section 14 has a display in sections 3 to 10.

The catalog covers the stores, structural relations, typing and definitional
equality, simple and inductive admission, and the batch boundary. Reduction
includes the pinned Nat accelerations, iota, projections, on-demand String
expansion and the two quotient eliminators. Section 9.4 specifies admission
and import of the four quotient constants. Section numbers `8.x` refer to `DESIGN.md`; the
subsection on projections and structure eta in section 8 is unnumbered for that reason.

Soundness target: the typing judgment `IsDefEq` of lean4lean (`Lean4Lean/Theory/Typing/Basic.lean`,
revision `67f63b0`), written `Γ ⊢ e ≡ e' : A` below, with `Γ ⊢ e : A` for `Γ ⊢ e ≡ e : A`.

## 1. Notation

```
rule-name
  premise        premise                 side condition
  ------------------------------------------------------
  conclusion @r
```

- `e = app f a` in a premise is a lookup of `e`'s store entry; it also names the children.
  Attributes (`lbr(e)`, `fvb(e)`, `lpb(e)`, `len(a)`) come from the same entry.
- `J(...) @<r` is a judgment premise whose rank is strictly below the conclusion's rank `r`.
  Every judgment premise is of this form; the checkers add the comparison.
- `F(...) @q` with `q < r` is a constant fact (`ConstType`, `ConstValue`, and for inductives
  `IndData`, `CtorData`, `RecData`, `RecK`) at admission rank `q`. Other ranked facts
  (`ProjCursor`, `EtaFields`, `OpenTele`, `FamilyHyps`, the nested facts, …) are premises like
  judgments and are defined with their rules. `[n]` after a premise is its index in the rule's
  `premises` array (section 14); displays without indices list their premises in index order.
- Unranked facts besides the structural relations: `Address(c)` (a slot's address, from its
  import or admission row), `RecItem(r, j, d)` (section 7.2), `FamilyTarget` (section 9.3),
  `AdmissionSpan` (section 9), and `BlockDone` (section 9.3).
- Structural relations (section 3) carry no rank.
- Comparisons of small numbers (`d >= fvb(e)`, `i < len(a)`) are range checks of the difference;
  both sides are range-checked values (section 12, item 6 of `DESIGN.md`).
- A premise marked *optional* is skipped when its two identifiers are equal: `Red(T, P)` when
  `T = P` (zero steps), `DefEq(A, B)` when `A = B`. There is no reflexivity rule for `Red` or
  `DefEq`; optional premises play its role.
- Identifiers are compared, never contents. Two identifiers for one term are harmless (section 8.4).
- **Subjects are closed.** Every expression field of a judgment message (`Check`, `Infer`, `Red`,
  `DefEq`) has `lbr = 0`. Every row that provides a judgment fact enforces this by a lookup of
  the field's store entry with `lbr = 0`, so individual rule displays do not repeat it.
  For example, `red-beta` cannot provide `Red(app (lam (sort 0) (bvar 0)) (bvar 0), bvar 0)`.
- **Preconditions of structural relations** are enforced on every row that provides the fact,
  including shortcut rows: `Inst(e, s, k)` requires `lbr(s) = 0`; `LInst(e, us)` and
  `LInstS(e, us)` require `fvb(e) = 0`; `Abs(e, s, d, k)` requires that the entries of `s` are free variables at levels
  `d + len(s) - 1, ..., d`.

## 2. Stores and attributes

All stores give identifiers `seq * N + tag` with `seq` strictly increasing along the valid rows of
each store AIR, and children with smaller identifiers than their parents (section 8.4).

### 2.1 Levels

Nodes: `zero`, `succ l`, `max a b`, `imax a b`, `param i`.

| Attribute | Definition |
|---|---|
| `lpb(l)` | `0` for `zero`; `i + 1` for `param i`; the maximum over children otherwise |
| `zero(l)` | the kernel's `normalizes_to_zero`: 1 for `zero`; 0 for `param` and `succ`; both children for `max`; the right child for `imax` |
| `positive(l)` | the kernel's `is_not_zero`: 1 for `succ`; 0 for `zero` and `param`; either child for `max`; the right child for `imax` |

### 2.2 Level arrays

Snoc cells (decision 36): `lnil` with `len = 0`, and `lsnoc(p, u)` with `len = len(p) + 1`. An
array is identified by its last cell; arrays share prefixes. `lpb(a)` is the maximum over entries.
Universe argument lists of constants are level arrays.

### 2.3 Expressions

Nodes: `bvar i`, `fvar(d, A)`, `sort l`, `const(c, us)` (a slot and a level array),
`app f a`, `lam A b`, `pi A b`, `let A v b`, and the projections and literals below.

| Attribute | `bvar i` | `fvar(d, A)` | `sort l` | `const(c, us)` | `app f a` | `lam A b`, `pi A b` | `let A v b` |
|---|---|---|---|---|---|---|---|
| `lbr` | `i + 1` | 0 | 0 | 0 | max | `max(lbr A, lbr b - 1)` (floored at 0) | `max(lbr A, lbr v, lbr b - 1)` |
| `fvb` | 0 | `d + 1` | 0 | 0 | max | max | max |
| `lpb` | 0 | `lpb A` | `lpb l` | `lpb us` | max | max | max |
| `ax` | empty | `ax A` | empty | axiom set of slot `c` | union | union | union |

A `fvar(d, A)` row requires `lbr(A) = 0` and `fvb(A) <= d`: a variable's type mentions only lower
variables. `ax` is the axiom-set identifier of section 8.4; the axiom-set store and its union
AIR are described in `DESIGN.md` section 11.7.

A projection stores an inductive slot, a field index, and an earlier target expression.
Its attributes are the target's attributes. The digest binds the owner address and field
index alongside the target digest. In a block-relative digest the target is hashed in
block-relative mode and the owner must be external to the block. Substitution, abstraction,
universe instantiation, and occurrence checking recurse into the target.

Natural literals carry the minimal little-endian base-`2^24` digit sequence. Strings
carry Unicode scalar values. The literal rows verify the inline header and every
subsequent hash chunk. Each expression row binds one packed digest. Its literal has
zero variable bounds and an empty axiom set.

### 2.4 Expression arrays

Snoc cells `nil` and `snoc(p, e)`, with `len`, and `lbr`, `fvb` as maxima over entries. Used for
substitutions, application spines, and (with inductives) telescopes.

### 2.5 Constant slots

A slot row `Slot(c, kind, u, t, v)` binds slot `c` to a declaration: its kind (axiom, definition,
theorem, opaque), number of universe parameters `u`, type `t`, and value `v` (a fixed dummy
identifier for axioms). Slot identifiers are unique by the store discipline, so a slot has exactly
one content. Every import row and admission row looks up its slot row; constant facts are keyed by
the slot.

Inductive, constructor, and recursor slots use the same fields, with no value. The import
openings in section 14.2 provide their rank-zero `ConstType` and the inductive facts `IndData`,
`CtorData`, `RecData`, `RecK`, and `RecItem`; the admission rules of sections 9.1 to 9.3 provide
them at an admission rank. Only definitions provide `ConstValue`. The four quotient kinds have no value and use the fixed interfaces in section 9.4.

## 3. Structural relations

Each is a function of its inputs, defined by recursion on store identifiers; facts are memoised
and need no rank (section 8.6). Where a rule list is not exhaustive, no fact exists for the missing
cases.

### 3.1 Array lookup

```
get-last      a = snoc(p, e)       i + 1 = len(a)             ==>  Get(a, i) = e
get-prev      a = snoc(p, tail)    i < len(p)    Get(p, i) = e    ==>  Get(a, i) = e
lget-last     a = lsnoc(p, e)      i + 1 = len(a)                ==>  LGet(a, i) = e
lget-prev     a = lsnoc(p, tail)   i < len(p)    LGet(p, i) = e   ==>  LGet(a, i) = e
```

### 3.2 Level substitution and instantiation

`LInstL(l, us) = l'` replaces every `param i` by `LGet(us, i)`, and `LInstA(vs, us) = vs'` maps
it over a level array, cell by cell. This positional substitution renames an inductive's
universe parameters into its recursor's scope (section 9), where the kernel uses the same
parameter names and does not instantiate; every instantiation the kernel performs is `LInstS`
(section 3.10):

```
linstl-skip    lpb(l) = 0                                          ==>  LInstL(l, us) = l
linstl-zero    l = zero                                            ==>  LInstL(l, us) = l
linstl-param   l = param i     LGet(us, i) = u                     ==>  LInstL(l, us) = u
linstl-succ    l = succ a      LInstL(a, us) = a'    l' = succ a'  ==>  LInstL(l, us) = l'
linstl-max     l = max a b     LInstL(a, us) = a'    LInstL(b, us) = b'    l' = max a' b'   ==>  LInstL(l, us) = l'
linstl-imax    likewise with imax
linsta-nil     vs = lnil       vs' = lnil                          ==>  LInstA(vs, us) = vs'
linsta-snoc    vs = lsnoc(p, u)    vs' = lsnoc(p', u')    LInstA(p, us) = p'    LInstL(u, us) = u'
               ==>  LInstA(vs, us) = vs'
```

`linstl-zero` is redundant with `linstl-skip` and allowed.

### 3.3 Universe instantiation of expressions

`LInst(e, us) = e'` replaces universe parameters inside a closed term (`fvb(e) = 0`; constant
types and values are closed):

```
linst-skip     lpb(e) = 0     fvb(e) = 0                        ==>  LInst(e, us) = e
linst-sort     e = sort l     LInstL(l, us) = l'     e' = sort l'          ==>  LInst(e, us) = e'
linst-const    e = const(c, vs)   LInstA(vs, us) = vs'   e' = const(c, vs')  ==>  LInst(e, us) = e'
linst-app      e = app f a    LInst(f, us) = f'   LInst(a, us) = a'   e' = app f' a'   ==>  ...
linst-lam, linst-pi, linst-let   likewise
linst-proj     e = proj(c, i, x)    LInst(x, us) = x'    e' = proj(c, i, x')         ==>  LInst(e, us) = e'
```

Every row requires `fvb(e) = 0` (section 1), so no fact exists for a term with free variables.
`LInst` never simplifies. The kernel's `instantiate_lparams`, used for the type of a constant,
the value of an unfolded definition, a recursor rule, a projection's constructor type and
nested specialization, is `LInstS` (section 3.10).

### 3.4 Instantiation of bound variables

`Inst(e, s, k) = e'`: `s` is an expression array with `lbr(s) = 0`; bound variable `k + j` becomes
`Get(s, j)` (entry 0 is the innermost binder, section 8.6):

```
inst-skip      lbr(e) <= k                                             ==>  Inst(e, s, k) = e
inst-var       e = bvar i     k <= i < k + len(s)     Get(s, i - k) = x     ==>  Inst(e, s, k) = x
inst-app       e = app f a    Inst(f, s, k) = f'   Inst(a, s, k) = a'   e' = app f' a'   ==>  Inst(e, s, k) = e'
inst-lam       e = lam A b    Inst(A, s, k) = A'   Inst(b, s, k+1) = b'   e' = lam A' b'   ==>  ...
inst-pi        likewise
inst-let       e = let A v b  Inst(A, s, k) = A'   Inst(v, s, k) = v'   Inst(b, s, k+1) = b'   ==>  ...
inst-proj      e = proj(c, i, x)    Inst(x, s, k) = x'    e' = proj(c, i, x')   ==>  Inst(e, s, k) = e'
```

`fvar`, `sort`, `const`, and literals have `lbr = 0` and are covered by `inst-skip`. A bound variable at
`k + len(s)` or above has no rule. Substituted values are closed, so no shifting exists.

### 3.5 Abstraction of free variables

`Abs(e, s, d, k) = e'`: `s` is an array of `n` free-variable nodes with fv-levels
`d + n - 1, ..., d` (entry `j` has level `d + n - 1 - j`); the node `Get(s, j)`, matched by
identifier, becomes `bvar(k + j)`:

```
abs-skip       fvb(e) <= d                                           ==>  Abs(e, s, d, k) = e
abs-hit        e = fvar(_, _)    Get(s, j) = e                         ==>  Abs(e, s, d, k) = bvar(k + j)
abs-keep       e = fvar(_, _)                                        ==>  Abs(e, s, d, k) = e
abs-app, abs-lam, abs-pi, abs-let    recursion as for Inst, k + 1 under a binder
abs-proj       e = proj(c, i, x)    Abs(x, s, d, k) = x'    e' = proj(c, i, x')   ==>  Abs(e, s, d, k) = e'
```

In `abs-hit` and `abs-keep` the source is `e = fvar(fv_level, A)`; `abs-hit` needs no bound on
`j` beyond the `Get` premise.

`abs-keep` makes `Abs` a relation, not a function: a prover may leave any variable in place. Every
caller therefore checks `fvb(e') <= d` on the result (section 8.5), which fails exactly when a
variable at level `d` or above survives, whether it was kept on purpose or was a second copy under
another identifier. With the check, the result is the abstraction of all variables at levels
`>= d`, each of which must be an entry of `s`.

### 3.6 Spines

```
spine-app      e = app f a    Spine(f) = (h, as)    as' = snoc(as, a)    ==>  Spine(e) = (h, as')
spine-head     e is not an application (its kind is not app)    as = nil   ==>  Spine(e) = (e, as)
```

Total and functional. Constructor and recursor rules can use it to inspect applications.

### 3.7 Digests

```
digest      D = H(e), the docs/hashing.md digest of e; no fvar occurs in e      ==>  Digest(e) = D
ldigest     D = the docs/hashing.md digest of the level l                       ==>  LDigest(l) = D
ladigest    D = the docs/hashing.md digest of the level list us                 ==>  LADigest(us) = D
bldigest    D = BH(block, e), the block-relative digest of e                    ==>  BlockDigest(e, block) = D
```

Each is a total function computed by recursion on the store; the row's only side condition is
that `D` equals the recomputed value. The circuit has no rows for these four names: other rules
look up the per-node digest buses (`ExprHash`, `LevelsHash`, `BlockHash`, `BlockAxioms`) directly. `H` has no case for `fvar` (declarations
are closed; bound variables do hash). A constant hashes with the address of its slot (`Address`,
provided by the slot's import or admission row). A projection hashes its owner's address, its
field index, and its target's digest. Below, `H(e)` always means this normal-mode digest.

`OpenExprHash`, on its own bus, is the open digest of section 10 (`docs/hashing.md` section 4.1).
Recursing into a carried type or any expression child uses the same open relation. EXPR_FVAR has
no provider on ExprHash or BlockHash. Closed reuse goes in one direction: a checked expression row
with fvb=0 and ExprHash(e,D) may provide OpenExprHash(e,D), but an open digest never satisfies a
closed-mode lookup. The occurrence still authenticates every reached public slot to the correct
import or admission basis.

`BH(block, e)` uses the same nodes and level digests, except that a constant whose slot occurs
in `block` hashes as `EXPR_SELF [p]; LADigest(us)` with `p` the first position of that slot in
`block` (universe arguments do not affect the match). A constant absent from `block` keeps its
normal address. A projection whose owner occurs in `block` has no block-relative digest; other
nodes recurse on their children. `BlockAxioms(block, e)` is the axiom set collected over the same
traversal: the union of `ax(c)` over the constants `c` of `e` that are not in `block`
(projection owners contribute nothing, as in Lean's `CollectAxioms`). Admission establishes that
`block` is the ordered array of the block's inductive types.

### 3.8 Level sign

Positive facts deciding whether a level is zero or positive under every assignment:

```
lz-zero     l = zero                                     ==>  LZero(l)
lz-max      l = max a b     LZero(a)    LZero(b)           ==>  LZero(l)
lz-imax     l = imax a b    LZero(b)                       ==>  LZero(l)
lp-succ     l = succ a                                   ==>  LPos(l)
lp-max-l    l = max a b     LPos(a)                        ==>  LPos(l)
lp-max-r    l = max a b     LPos(b)                        ==>  LPos(l)
lp-imax     l = imax a b    LPos(b)                        ==>  LPos(l)
```

A `param` is neither. These are the store's `zero` and `positive` attributes, the kernel's
`normalizes_to_zero` and `is_not_zero`.

### 3.9 Inductive structural relations

These relations serve inductive reduction (section 7), inductive admission (section 9), and the
nested translation (section 9.3). Every premise of a rule below is either a store lookup or a
fact of a structural relation on smaller identifiers, so the relations are memoised functions of
their inputs except where a rule says otherwise. Notation in addition to section 1:

- `[x = y]` is the bit `1` if the identifiers are equal and `0` otherwise; `a or b` is the bit
  `a + b - a·b`. Every bit in a premise is the output of a rule of the same relation, which
  produces only `0` or `1`, so these expressions stay bits.
- `kind(e)` reads the node kind of `e`'s entry. `const(c, _)` matches a constant of slot `c` at
  any universe array, `proj(c, i, x)` a projection with owner slot `c`, field index `i`, and
  target `x`.
- `name(c)`, `type(c)`, `u(c)`, `ax(c)`, `kind(c)` are the fields of slot `c`'s row.

#### Membership and occurrence

```
ind-member-nil     block = nil                                                   ==>  Member(c, block) = 0
ind-member-snoc    block = snoc(p, entry)    entry = const(t, _)    Member(c, p) = inner
                   bit = inner or [c = t]                                        ==>  Member(c, block) = bit

occurs-leaf        kind(e) ∈ {bvar, fvar, sort, nat, str}                        ==>  Occurs(e, block) = 0
occurs-const       e = const(c, _)    Member(c, block) = bit                     ==>  Occurs(e, block) = bit
occurs-app         e = app a b    Occurs(a, block) = left    Occurs(b, block) = right
                   bit = left or right                                           ==>  Occurs(e, block) = bit
occurs-lam         likewise with e = lam a b
occurs-pi          likewise with e = pi a b
occurs-let         e = let a v b    Occurs(a, block) = left    Occurs(v, block) = value
                   Occurs(b, block) = right    bit = left or value or right      ==>  Occurs(e, block) = bit
occurs-proj        e = proj(_, _, x)    Occurs(x, block) = bit                   ==>  Occurs(e, block) = bit

array-occurs-nil   xs = nil                                                      ==>  ArrayOccurs(xs, block) = 0
array-occurs-snoc  xs = snoc(p, e)    Occurs(e, block) = head    ArrayOccurs(p, block) = inner
                   bit = head or inner                                           ==>  ArrayOccurs(xs, block) = bit

contains-nil       xs = nil                                                      ==>  Contains(xs, x) = 0
contains-snoc      xs = snoc(p, tail)    Contains(p, x) = inner    bit = inner or [x = tail]
                                                                                 ==>  Contains(xs, x) = bit

scope-clear        by the kind of e:
                     const(c, _):        Member(c, hidden) = 0
                     proj(c, _, x):      Member(c, hidden) = 0    ScopeClear(x, hidden)
                     fvar(_, A):         ScopeClear(A, hidden)
                     app, lam, pi, let:  ScopeClear(y, hidden) for every child y
                     bvar, sort, nat, str: no premise                           ==>  ScopeClear(e, hidden)
```

`Member` scans an array of constant expressions for a slot; universe arguments do not matter.
`Occurs` is the kernel's `has_ind_occ` (`inductive.cpp`): a constant subterm whose slot is in the
array. A projection's owner is not a constant subterm, so `occurs-proj` looks only at the target,
as the kernel's `find` does; a free variable is an atom, its carried type is not visited.
`Contains` is membership by expression identifier. `ScopeClear` is stricter than `Occurs`: it also
rejects a hidden projection owner and visits the carried type of every free variable, so a term
with `ScopeClear(e, hidden)` mentions no hidden slot anywhere in its transitive support.

#### Arrays, applications, and closing

```
concat-nil         b = nil                                                       ==>  Concat(a, b) = a
concat-snoc        b = snoc(p, x)    Concat(a, p) = q    out = snoc(q, x)        ==>  Concat(a, b) = out
apps-nil           xs = nil                                                      ==>  Apps(f, xs) = f
apps-snoc          xs = snoc(p, x)    Apps(f, p) = g    out = app g x            ==>  Apps(f, xs) = out
reverse-nil        xs = nil                                                      ==>  ArrayReverse(xs, xs)
reverse-snoc       xs = snoc(p, x)    nil = nil    args = snoc(nil, x)
                   ArrayReverse(p, prev)    Concat(args, prev) = out             ==>  ArrayReverse(xs, out)
locals-after-nil   xs = nil                                                      ==>  LocalsAfter(xs, d)
locals-after-snoc  xs = snoc(p, x)    x = fvar(level, _)    level >= d    level >= fvb(p)
                   LocalsAfter(p, d)                                             ==>  LocalsAfter(xs, d)
lparams-nil        us = lnil                                                     ==>  LevelParams(us, start)
lparams-snoc       us = lsnoc(p, u)    u = param (start + len(p))    LevelParams(p, start)
                                                                                 ==>  LevelParams(us, start)

close-pi-nil       xs = nil    lbr(e) = 0                                        ==>  ClosePi(e, xs) = e
close-pi-snoc      xs = snoc(p, x)    x = fvar(d, A)    nil = nil    args = snoc(nil, x)
                   Abs(e, args, d, 0) = body    fvb(body) <= d    wrapped = pi A body
                   ClosePi(wrapped, p) = out    lbr(e) = 0    lbr(out) = 0       ==>  ClosePi(e, xs) = out
close-lam-nil      likewise with CloseLam
close-lam-snoc     likewise with CloseLam and wrapped = lam A body
```

`Apps(f, xs)` is `f xs_0 … xs_(n-1)`, left-associated. `ArrayReverse(xs, out)` is the reversal
of `xs`. `LocalsAfter(xs, d)` says that the entries of `xs` are free variables at strictly
increasing levels, all at least `d`. `LevelParams(us, start)` says that `us` is
`[param start, …, param (start + len(us) - 1)]`.

`ClosePi(e, xs)` and `CloseLam(e, xs)` abstract the entries of `xs` from the last to the first,
binding each with the type it carries; the result is `Π (x_0 : A_0) … (x_(n-1) : A_(n-1)), e`
with the variables replaced by bound variables. The check `fvb(body) <= d` is the caller check of
section 3.5: no variable at level `d` or above survives, so the abstraction of `x` is complete.
The carried types are copied syntactically; whether they are types is the caller's obligation.

#### Binder prefixes and bound-variable spines

```
lam-prefix-nil     no condition                                                  ==>  LamPrefix(t, e, 0) = e
lam-prefix-step    t = pi A t_body    e = lam A e_body    n > 0
                   LamPrefix(t_body, e_body, n - 1) = tail                       ==>  LamPrefix(t, e, n) = tail
bvar-app-nil       no condition                                                  ==>  BvarApp(head, head, index, 0)
bvar-app-snoc      e = app f a    a = bvar index    n > 0
                   BvarApp(f, head, index + 1, n - 1)                            ==>  BvarApp(e, head, index, n)
pi-tail-nil        no condition                                                  ==>  PiTail(t, 0) = t
pi-tail-step       t = pi _ body    n > 0    PiTail(body, n - 1) = tail          ==>  PiTail(t, n) = tail
lam-tail-nil       likewise with LamTail
lam-tail-step      likewise with LamTail and t = lam _ body
```

`LamPrefix(t, e, n) = tail` says that the first `n` lambda binders of `e` have the same domain
identifiers as the first `n` Pi binders of `t`, and `tail` is the body under them.
`BvarApp(e, head, index, n)` says that `e` is `head (bvar (index + n - 1)) … (bvar index)`.
`PiTail` and `LamTail` drop `n` syntactic binders without instantiating them.

#### Inductive applications, uniform occurrences, and binder annotations

Every slot, including imports and private or unexported block members, must use the
pinned Init v4.36.0 address if its name digest is reserved (DESIGN §8.10).
For each positive-rank slot, the slot store opens its name from the anonymous
prefix. Each component hashes its tagged length, at most six inline digits or
Unicode scalars, its prefix digest and the remaining packed blocks of eight.
The component depth and remaining length are range checked. Each completed
prefix must differ from the digest of the root name `_nested`. Inductive names must have at least one component so generated auxiliary types remain
under the reserved root. A macro-scoped inductive name requires a syntactic `sort` as the slot
type. Such a block has no parameters and cannot be a nested container. The
name is macro-scoped precisely when its last string component, ignoring trailing
numerals, is `_hyg`. An all-numeral name has no macro scopes. These checks keep
Lean’s index suffix at the end of every generated auxiliary type name. A later
component spelled `_nested` is permitted. Import openings bind the slot name through
the declaration address, the fixed quotient template, or the name payload of
the info.

For each public slot, the slot store provides one `PublicSlotName(slot, name)`
occurrence. The `public-slot-names` AIR consumes those occurrences in a valid
prefix with strictly increasing canonical name digests, compared over all
eight limbs. This covers admitted and imported public slots in the same proof,
including restored auxiliary recursors. The private members of nested
auxiliary families have no declaration in the kernel environment. Each
private family seal contributes one `PrivateFamilyUse(block, rank)` occurrence.
The completed nested admission consumes it using the shadow block and family
rank authenticated by `NestedMaps`.
Annotation recognition reads the slot address authenticated by admission or its
import core. The nested specification and scan read local public or shadow members at
positive admission ranks. The group rule can also match an imported target
through the rank-zero lookup `ConstType(target,u(target),out)`. External constructor types used in
copying come from a ranked `ConstType` premise.

<details>
<summary>Reserved Init v4.36.0 addresses in digest limb order (hexadecimal)</summary>

| Name | Address |
|---|---|
| `Nat` | `6f27acdb 3c422c6f 70f5b206 3f135a7f 4da7ddc8 3e1dbd47 03005878 2cddbd1a` |
| `Nat.zero` | `067e6509 08db2166 46b8bc92 4b7ceb5a 44c15b06 48b673e6 3da9baca 45bf84a1` |
| `Nat.succ` | `21ae843d 5dbcf1fd 2be6e1fb 13ec5ebf 43a3cebd 39a15439 5306a63b 4e5dddb6` |
| `Bool.true` | `443a8d30 676465b8 4b567077 380e8a18 2bbc15ca 705d46f7 18be376d 28225a46` |
| `Bool.false` | `461b5908 5896417f 0418f252 3a3d07bc 56c31c2e 606c5342 10b64047 6e43c708` |
| `String` | `41a5c923 2cb47539 692f326d 68784b8c 05d16014 2effddf0 584aa1bb 273d5518` |
| `String.ofList` | `58ec9073 41720b70 2a769c01 771f6ccf 692c0605 2a84f63f 28fee82a 1f518cf9` |
| `Char` | `7182936a 090895a6 6dc92e27 2d528e3c 4990d9c1 3ca14f64 4052a6d1 6cf88d7a` |
| `Char.ofNat` | `113b294c 08c147e5 317f9ac3 15e0c959 75c1a9eb 66c01ca1 20b45da3 22cb2990` |
| `List.nil` | `52ba2173 64fed005 5b60eff7 3ae070ff 5e064a91 511f1587 5a804fbc 4f807c67` |
| `List.cons` | `5c85deeb 42482d67 66ef167c 2d448f09 46449224 03682f5e 435a68a5 5dd4e83a` |
| `Eq` | `1fce7e6a 003340a7 377895d4 1d8aef50 456b219b 7235ee92 08db2519 42584c2e` |
| `eagerReduce` | `0e8f470a 2f2e059d 3c5cfabb 30d1e287 3f1cdc23 4069a875 3bc73d24 48a615da` |
| `Nat.add` | `40e8ae48 22a2b2e7 2a44915d 1dacf6ac 3466832e 29d3d493 48ba6008 605bf4cf` |
| `Nat.ble` | `230beea7 64cf0a0e 4fa955d1 7459b61e 1d94e64d 5cd366e7 1bfd2bc0 6d4e3f90` |
| `Nat.beq` | `14fe9ceb 42d5e7ee 060691d6 1b0bccac 04c7d843 44cc4b42 6bf67113 23e63b91` |
| `Nat.sub` | `1bbdfcc2 505c7d6b 25c9c152 609885ba 44ebfb94 61ba5dd9 2eec8d87 58fbe378` |
| `Nat.mul` | `57fef694 2235d878 52bf2adb 33ba01d8 1f66dc63 6944cf7c 4980f6d2 181735b7` |
| `Nat.div` | `14ed63ce 4e6be66e 6225147f 369c29eb 34006ce2 31b877af 5cad1c36 06f0f4be` |
| `Nat.mod` | `769ad618 208d9a10 13b2c440 60ffb9f6 0347989c 16accb02 67215258 32b45f78` |
| `Nat.gcd` | `3a77af57 4e1ec120 59a91a8e 5bd098d2 764467c1 0436b630 4c2ec55e 67419b46` |
| `Nat.pow` | `5887f1d7 1703deec 71c868e2 4f2c733d 0573de81 66f0abd9 1ec8e3ba 7034ce8b` |
| `Nat.land` | `3f20a2c0 13bd9e74 146c16ed 2595ef54 1a8f4edf 0e05fb0f 020066fa 513a4e34` |
| `Nat.lor` | `1f1115ec 047fc9fb 56dea3cf 6ae58e7a 4f667278 03a4a2fb 77164052 23e4686a` |
| `Nat.xor` | `76c03bcb 14f4990b 034d63ea 2142793a 4d0b75f9 204adcd9 31e65a9e 447636b3` |
| `Nat.shiftLeft` | `512f2d48 048553db 3732786b 086be7ba 6b5a482e 19b50257 25e6c991 0c330667` |
| `Nat.shiftRight` | `480fbffe 6e18345c 3a5b3f9c 66c267e0 08b4f45d 221d3e75 1702bea8 1739c84b` |
| `Quot` | `03622d01 51113bbf 3758a692 0c5f9530 754ef98c 7384ee41 714a8cf5 4b22aca8` |
| `Quot.mk` | `3f5a07b9 632e09d5 5ff56ac7 431eb793 52cc4cff 0554e551 216164a1 1e6deb89` |
| `Quot.lift` | `756fdd83 3267567b 6a6f3ef4 043dfbf5 0e19c261 22a84114 37955bd0 0ba36d5f` |
| `Quot.ind` | `27f293e5 1f8b01d3 60547bce 120922da 37c9962d 54677adc 5fa5dfcf 5031fc29` |
| `Quot.sound` | `194c418f 2ddc8880 28cf4061 091a7188 025ab097 36d184bb 490a0b51 2f7427c8` |
| `optParam` | `11f90570 550310ab 35ad0574 55463be3 565b668f 718c745b 23013038 5820da62` |
| `autoParam` | `14144818 47c8b2e3 12d35dec 5c33ff73 6b3cf551 54b0a32b 3d67c3f4 4b55144d` |
| `outParam` | `3ccec9b3 5afb3509 42a306ba 5249d5bf 0737354f 0db3e634 62b8fcdc 35010d8c` |
| `semiOutParam` | `05d0a43e 3b05b55b 0c8a73d7 40bce733 72122ec1 1751da93 2127f4d6 60560b04` |

</details>

```
ind-args-base      no condition                                                  ==>  IndArgs(params, params, block)
ind-args-snoc      args = snoc(p, x)    IndArgs(p, params, block)    Occurs(x, block) = 0
                                                                                 ==>  IndArgs(args, params, block)
ind-app            head = const(c, levels)    member = const(c, _)    Spine(e) = (head, args)
                   Get(block, i) = member    IndArgs(args, params, block)
                   len(args) = len(params) + nidx                                ==>  IndApp(e, block, i, levels, params, nidx)

uniform-plain      Occurs(e, block) = 0                                          ==>  Uniform(e, block, params, levels)
uniform-target     IndApp(e, block, i, levels, params, 0)                        ==>  Uniform(e, block, params, levels)
uniform-app        e = app a b    Uniform(a, …)    Uniform(b, …)                 ==>  Uniform(e, block, params, levels)
uniform-lam        likewise with e = lam a b
uniform-pi         likewise with e = pi a b
uniform-let        e = let a v b    Uniform(a, …)    Uniform(v, …)    Uniform(b, …)
                                                                                 ==>  Uniform(e, block, params, levels)
uniform-proj       e = proj(_, _, x)    Uniform(x, …)                            ==>  Uniform(e, block, params, levels)

annotation-leaf    Spine(e) = (h, args)    kind(h) != const                      ==>  Annotation(e) = e
annotation-const   Spine(e) = (h, args)    h = const(c, _)    (address(c), len(args)) ∉ W
                                                                                 ==>  Annotation(e) = e
annotation-step    Spine(e) = (h, args)    h = const(c, _)    (address(c), len(args)) ∈ W
                   Get(args, 0) = inner    inner < e    Annotation(inner) = out  ==>  Annotation(e) = out
```

`W = {(optParam, 2), (autoParam, 2), (outParam, 1), (semiOutParam, 1)}`, each constant identified by its pinned
Init v4.36.0 address. `Annotation(e)` is the kernel's
`consume_type_annotations`, which `mk_local_decl_for` applies to a binder domain before it makes
a local (`inductive.cpp`); the identifier comparison `inner < e` makes the recursion
well-founded.

`IndArgs(args, params, block)` says that `args` extends `params` by block-free entries.
`IndApp(e, block, i, levels, params, nidx)` is the kernel's `is_valid_ind_app(e, i)`: the
application of the `i`-th block member at universe array `levels` to exactly the entries of
`params` followed by `nidx` block-free indices (the kernel rejects block occurrences in indices,
lean4#2125). `Uniform(e, …)` checks the original syntax of a constructor field: every block
occurrence is the head of such an application with zero indices beyond the parameter prefix, at
the exact universe array; it is stricter than the kernel, which checks occurrences only after
head reduction (see `FamilyHyps`, section 9.3).

#### Streamed hash openings

These rules open object hashes (`docs/hashing.md` section 2) by streaming the payload from the
complete header. Here and below H(k, f…) with a numeric tag k is the state S_0 after the header
with tag k and fields f is absorbed from ZERO:

| Rule or cooperating rule rows | Hash premise |
|---|---|
| `block-type` | Supply exactly count ordered member-spec digests and absorb them from H(52,u,params,count). Combine the resulting structural root with the interface digest and check the member address. |
| `adm-direct`, `adm-direct-prop` | Start the two streams at H(53,n) and the full H(70,…,K,n), absorb the fields, and consume both final states. Bind K at the start to the value checked by the admission. |
| `adm-family-block` | Seed the group stream with the block header and require its final state to equal root. |
| `adm-family`, `family-ctor` | Seed the constructor streams with their complete spec and recursor headers. Absorb each completed spec into the running block state, including member zero. |
| `nested-spec-nil`, `nested-spec-ctor-nil`, `nested-spec-ctor-step` | Start with the block header and the spec header carrying the full constructor count. Carry that count with the hash witness and check it at the terminal position. |
| `nested-spec-member`, `nested-spec-root` | Absorb each terminal spec directly into the block state, then consume the terminal state as the root. |
| `adm-nested-block` | Start at the full original block header and compare the terminal publication state directly with the earlier root. |
| `nested-publish-type`, `nested-publish-aux` | Absorb the completed original spec, seed each inner chain by absorbing the type at its full recursor header, and publish the completed info. |
| `nested-publish-ctor`, `nested-publish-rule` | Extend the header-seeded prefix with the current rule. |
| Recursor import opening (section 10) | Absorb the type at the checked info header, then all numRules ordered rule digests. |

Streaming witness rows must bind all initial header fields, including fields determined at the
end of an admission. A prefix checked under another count or boolean cannot discharge the
terminal demand.

#### Block member addresses

```
ctor-parent        kind(c) = inductive    kind(k) = constructor
                   Address(c) = ADDR_MEMBER [0, i, 0]; root
                   Address(k) = ADDR_MEMBER [1, i, j]; root                      ==>  CtorOf(k, c, j)
block-type         len(specs) = count     root = hash(ADDR_BLOCK [u, params, count]; specs...)
                   kind(c) = inductive    u(c) = u    i < count
                   Address(c) = ADDR_MEMBER [0, i, 0]; BLOCK_INTERFACE(root, interfaces)
                                                                                ==>  BlockType(root, u, params, count, i, c)
```

`Address(c)` is the address fact of slot `c`, provided by its import opening or its admission
row (`docs/hashing.md` section 5). `CtorOf(k, c, j)` says that `k` is constructor `j` of the
inductive `c`: both addresses are member addresses under one block root at one type position
`i`. `BlockType` opens member `i` of an authenticated block from its ordered member-spec digests `specs`
and header (universe count, parameter count, number of types); `root` is computed, not a free
field. Both rules apply to imported and admitted slots. By collision resistance of the address
hash, these facts hold only for the block structure that the addresses commit to.

`TemplateAbsent` (nested translation) and `NatAdd` (literal arithmetic) are structural too; they
are displayed with their only users in sections 9.3 and 7.1.

### 3.10 Universe instantiation and level constructors

Lean's kernel instantiates universe parameters with `instantiate` (`kernel/level.cpp`), which
rebuilds a `max` or `imax` node with `mk_max` or `mk_imax` unless both instantiated children are
the very objects it started from (`update_max` tests pointer identity). The argument levels of
an instantiation come from the declaration being checked and share no object with the
environment's constant, so every node that mentions a parameter is rebuilt; a node without
parameters is kept. `LInstS`, `LInstLS`, and `LInstAS` are that instantiation as local rules: the
recursion of `LInst`, `LInstL`, and `LInstA` (sections 3.2 and 3.3), except that a `max` or `imax`
node with `lpb > 0` is rebuilt through `LMaxS` or `LIMaxS`, which are exactly the kernel's
`mk_max` and `mk_imax`. `LOffset` peels successors. Like every structural relation they are
memoised facts without rank, defined by recursion on store identifiers.

```
linsts-skip     lpb(e) = 0                                                       ==>  LInstS(e, us) = e
linsts-sort     e = sort l     LInstLS(l, us) = l'     e' = sort l'                  ==>  LInstS(e, us) = e'
linsts-const    e = const(c, vs)    LInstAS(vs, us) = vs'    e' = const(c, vs')      ==>  LInstS(e, us) = e'
linsts-app      e = app f a    LInstS(f, us) = f'    LInstS(a, us) = a'    e' = app f' a'   ==>  LInstS(e, us) = e'
linsts-lam, linsts-pi, linsts-let, linsts-proj    likewise, as linst-*

linstls-skip    lpb(l) = 0                                                       ==>  LInstLS(l, us) = l
linstls-param   l = param i    LGet(us, i) = u                                   ==>  LInstLS(l, us) = u
linstls-succ    l = succ a     LInstLS(a, us) = a'    l' = succ a'               ==>  LInstLS(l, us) = l'
linstls-max     l = max a b    lpb(l) > 0    LInstLS(a, us) = a'    LInstLS(b, us) = b'    LMaxS(a', b') = l'
                ==>  LInstLS(l, us) = l'
linstls-imax    likewise with imax and LIMaxS
linstas-nil     vs = lnil    vs' = lnil                                          ==>  LInstAS(vs, us) = vs'
linstas-snoc    vs = lsnoc(p, u)    vs' = lsnoc(p', u')    LInstAS(p, us) = p'    LInstLS(u, us) = u'
                ==>  LInstAS(vs, us) = vs'

loffset-base    kind(l) != succ                                                  ==>  LOffset(l) = (l, 0)
loffset-succ    l = succ a     LOffset(a) = (base, k)                            ==>  LOffset(l) = (base, k + 1)

lmax-explicit   LOffset(a) = (za, ka)    LOffset(b) = (zb, kb)    za = zero    zb = zero
                out = a if ka >= kb, out = b if ka < kb                          ==>  LMaxS(a, b) = out
lmax-same                                                                        ==>  LMaxS(a, a) = a
lmax-zero-l     a = zero                                                         ==>  LMaxS(a, b) = b
lmax-zero-r     b = zero                                                         ==>  LMaxS(a, b) = a
lmax-absorb-r   b = max x y    a = x or a = y                                    ==>  LMaxS(a, b) = b
lmax-absorb-l   a = max x y    b = x or b = y                                    ==>  LMaxS(a, b) = a
lmax-offset     LOffset(a) = (base, ka)    LOffset(b) = (base, kb)
                out = a if ka >= kb, out = b if ka < kb                          ==>  LMaxS(a, b) = out
lmax-plain      out = max a b    kind(a) != zero    kind(b) != zero
                LOffset(a) = (base_a, ka)    LOffset(b) = (base_b, kb)    base_a != base_b
                if b = max x y: a != x, a != y        if a = max x y: b != x, b != y
                                                                                 ==>  LMaxS(a, b) = out

limax-pos       positive(b)    LMaxS(a, b) = out                                 ==>  LIMaxS(a, b) = out
limax-zero-r    b = zero                                                         ==>  LIMaxS(a, b) = b
limax-zero-l    a = zero                                                         ==>  LIMaxS(a, b) = b
limax-one-l     a = succ z     z = zero    not positive(b)                       ==>  LIMaxS(a, b) = b
limax-same                                                                       ==>  LIMaxS(a, a) = a
limax-plain     out = imax a b    not positive(b)    kind(b) != zero    kind(a) != zero
                a is not succ zero    a != b                                     ==>  LIMaxS(a, b) = out
```

Side conditions. `x = zero`, `l = succ a`, `out = max a b` are lookups of the store entry, as
in section 1; `kind(l) != succ` reads the kind of `l`'s entry. `a = x or a = y` compares
identifiers, as the single constraint `(a - x)(a - y) = 0`. `ka` and `kb` are range-checked
naturals; the choice of `out` is a witness bit with `kb <= ka` on one side and `ka < kb` on
the other, both range checks of the difference (section 1), so the result is determined by the
offsets. `positive(b)` is the level store's `positive` attribute, the kernel's `is_not_zero`,
which the store computes from the children and the prover cannot choose. `p != q` is an `LLt`
fact (section 5) in either direction, chosen by a witness bit (`d_base`, `d_al`, `d_ar`, `d_bl`,
`d_br`, `d`); `LLt` is a strict order on structures, so it shows that the levels differ even
where a prover stores one structure under two identifiers.

**Exactness.** The kernel's order of tests is: `mk_max` takes `explicit` (both arguments are
numerals `succ^k zero`, then the deeper one), `same`, `zero-l`, `zero-r`, `absorb-r`,
`absorb-l`, `offset` (equal bases after peeling successors, then the larger offset), and
otherwise the plain node; `mk_imax` takes `pos`, `zero-r`, `zero-l` or `one-l`, `same`, and
otherwise the plain node. Every rule concludes the kernel's result (up to identifiers of equal
structures) whenever its premises hold, even if an earlier branch applies too:

| Rule | Why it agrees with the kernel |
|---|---|
| `lmax-explicit` | first branch |
| `lmax-same` | the explicit branch returns the first of two equal numerals |
| `lmax-zero-l`, `lmax-zero-r` | the explicit and same branches return the other argument, or an equal one |
| `lmax-absorb-r`, `lmax-absorb-l` | a child is never equal to its parent; the zero branch returns the same result |
| `lmax-offset` | earlier branches with equal bases return the argument with the larger offset; a proper successor of a base is not a child of it |
| `lmax-plain` | distinct bases exclude the explicit, same and offset branches; the kind and child conditions exclude the others |
| `limax-pos`, `limax-zero-r`, `limax-zero-l`, `limax-same` | each is the kernel's branch or gives the same result as an earlier one |
| `limax-one-l` | for a positive `b` the kernel returns `max 1 b`, so `b` is required not positive |
| `limax-plain` | the conditions exclude every earlier branch |

The honest tracer records exactly the branch that the port's `mk_max` and `mk_imax` take and
refuses to emit if the certified result differs from the port's `instantiate_lparams`. The
reference checker's test `accepted_combination_rows_are_the_kernels_constructors` checks every
accepted row of these rules against a transcription of `mk_max` and `mk_imax`.

**Level equivalence.** Each rule is also a semantic identity: for every assignment `ρ` of
natural numbers, `[out]ρ = max([a]ρ, [b]ρ)` for `LMaxS(a, b) = out` and `[out]ρ = imax([a]ρ,
[b]ρ)` for `LIMaxS(a, b) = out`. By induction, `LInstLS(l, us) = l'` implies `[l']ρ = [l]σ` with
`σ(i) = [LGet(us, i)]ρ`, so `LInstS(e, us)` is the pure substitution `LInst(e, us)` with every
level replaced by an equivalent level.

**Model.** The kernel's result depends on pointer sharing, which a declaration's content does
not fix: when the argument levels are the very objects of the constant's type, `update_max`
keeps a node and does not simplify it. These rules model the run in which no such object is
shared, which is the case when a declaration's own levels are freshly allocated, as when it is
built from an export.

## 4. Judgments

| Judgment | Message | Reading |
|---|---|---|
| `Check(e, T)` | `(e, T, r)` | `e` is well-typed and has type `T` |
| `Infer(e, T)` | `(e, T, r)` | if `e` is well-typed, `T` is its type |
| `Red(e, e')` | `(e, e', r)` | if `e` is well-typed, `e'` is well-typed and definitionally equal to `e`, reached by catalog head steps at symbolic parameters (DESIGN 8.14.2) |
| `DefEq(a, b, m)` | `(a, b, m, r)` | if `a` and `b` are well-typed, they are definitionally equal; the mode `m` is 1 when the derivation uses no exemption that eager reduction removes (section 7.4) |
| `LvlLeq(u, ku, v, kv)` | `(u, ku, v, kv, r)` | with `ku = kv = 0`, the kernel's `is_geq(v, u)` (section 5), which implies `u <= v` under every assignment of the universe parameters |
| `LvlEqA(us, vs)` | `(us, vs, r)` | the level arrays have equal lengths and pairwise equivalent entries |

`ku`, `kv` are natural offsets carried by the judgment format; every rule concludes them zero.
`LvlLeq(u, v)` abbreviates `LvlLeq(u, 0, v, 0)`.

Decision 95 defines validity of an exported judgment by finite derivability from constant facts of valid declarations in the catalog of the tree’s kernel key. The readings in the table, typed DefEq and structural support inclusion are corollaries of that derivability.

The unsplit typing and conversion argument uses positional universe parameters
as variables at a count covering every level in the finite derivation and in
its support. LvlLeq quantifies over natural assignments. For Check and Infer
the claimed typing is parametric, and DefEq on typed subjects has a common
type. Level substitution transports the typed judgments under the assumptions
of §7. A directed head step can depend on the symbolic zero flag. Its
specialization need not be a head step (DESIGN §8.14.2).

**Free variables.** A node denotes its structure. Identifiers only select rows.
The key of fvar(d,A) is d and the structural type A, recursively, before any
universe assignment. Duplicate expression or type ids do not create a second
variable. Two convertible types need not have identical structure. A judgment about terms with free variables is read in every well-formed
context that contains the variables reached from the terms of the fact through their nodes and
carried types. Among these variables, the telescope preserves fv-level order. Variables at equal
levels have types over strictly lower levels, so they can occur in either order. Other entries
can occur anywhere the telescope stays well-formed. Each carried type must be a type in the
context below its entry. The typing and comparison rules open binders whose
domains are known, or assumed by the conclusion, to be types. Admission also
constructs locals for motives, minors, major premises and induction hypotheses;
their types come from the checked recursor construction in section 9.

**Context extension.** Interpret a term by mapping each distinct structural free variable in its
transitive support to a distinct entry of a well-formed target telescope, preserving the order
of the used fv-levels. The support includes occurrences inside carried types. At each mapped
entry the type is the translation of that variable's carried type using the earlier entries.
Entries unused by the term may be anywhere in the target telescope. Bound indices keep their
lexical depths. A free variable mapped to an entry `i` places from the end translates under
`k` lexical binders to bound index `i + k`, with the last telescope entry at distance zero.

The context-extension argument is as follows.

1. Inserting target telescope entries without altering the interpretation of the original
   entries replaces every free occurrence's distance by the distance to the same entry in the
   extended telescope. Recursing through the term, including carrying the increased cutoff in a
   binder body, gives exactly the lift in lean4lean's `Ctx.LiftN` for each insertion.
   `IsDefEq.weakN` and `HasType.weakN` therefore transport judgments across these insertions.
   A premise quantified over all well-formed realizations of its support can also be applied
   directly in an ambient telescope by restricting the structural variable assignment to that support.
2. For a binder with domain `A`, choose `x = fvar(d, A)` with `d` at least the `fvb` of
   the binder subjects. Their support, including carried types and the domain, has levels
   strictly below `d`. Extend the target telescope by the translated domain and map `x` to
   its last entry. Existing entries outside the support need no assignment. At lexical depth
   `k`, `Inst(b, [x], 0)` replaces the occurrence at index `k` by `x`; under translation
   that free occurrence again has index `k`. Indices below `k` are kept and all prior mapped
   free variables are one entry farther away. Constructors recurse at the same depth on their
   ordinary children and at `k + 1` on binder bodies. This gives the translation of the
   original body in the extended context.
3. For closing a body type `B_prime` with `lbr = 0`, `Abs(B_prime, [x], d, 0) = B` turns
   the exact node `x` into index `k` under `k` binders. The condition `fvb(B) <= d`
   excludes every surviving variable at or above `d`, including any other id with the same
   level as `x` and any such variable in a carried type. Old bound variables have indices below
   `k`. Thus opening the result restores the input by induction on the structural derivation,
   up to the term represented by any duplicate store ids. The two translations in the extended
   context agree. The argument includes let bodies by traversing the type and value at depth
   `k` and the body at `k + 1`; erasing a let by substitution commutes with this translation.

For availability of the premise contexts, `Check(e,T)`, `Infer(e,T)` and `Red(e,T)`
each preserve the inclusion `support(T) ⊆ support(e)` in a derivation without judgment assumptions, or when its judgment assumptions satisfy the same inclusion. The structural claim uses closed declaration interfaces. Validity of declarations is needed for the semantic typing argument. Inclusion follows by rank induction.
Constant types and values are closed before universe substitution. Application and zeta
substitute a subterm, and head reduction preserves support by its premise or composes two
support-preserving steps. Typing a variable reads its carried type. Sort and pi produce a sort.
Lambda typing opens the body with only the new variable and then abstracts it, and let typing
checks or infers the body after replacing the binder by the value. The additional comparison
subjects in the equality rules are subterms, these types or reducts, or terms opened with the
rule's fresh variable. The domain's typing premise, or inversion of the assumed typing of a
subject for a conditional rule, justifies extending the context. This is a paper argument for
the binder correspondence. Lean4Lean's pinned weakening lemmas were checked with `#print axioms`
and have no `sorryAx` dependency.

**Conditional premises** (section 8.7). A rule concluding `Check` uses an `Infer`, `Red`, or
`DefEq` premise only about: the subject or type of one of its own `Check` premises; a sub-term of
such a term, opened with the rule's own fresh variables; the result of a `Red` premise from such a
term. A rule concluding `Infer`, `Red`, or `DefEq` may also use conditional premises about
sub-terms and reducts of its own subjects. Each rule below says which case applies.

### 4.1 Transport across a judgment boundary

This paper argument uses the metatheory assumptions and sorry-dependent lemmas listed in the proof audit of section 7. Follow both operands into all carried types. Equality of completed typed
openings implies structural equality of the operands and their supports
under the binding assumption. For any well-formed realization assign equal
keys to the same context entry in both pieces. The translation at a free
occurrence is then the same index under the same lexical depth. This proves
transport by induction on the nodes. The support invariant is unconditional,
including for an ill-typed subject; rank-zero imports supply it as part of
validity. No assumption about an unused local enters the statement.

For each conditional rule start with a well-typed translated subject (both
subjects for DefEq). Invert that typing in this very context. Applying the
ordinary rank induction there avoids reasoning backwards from typing after
identification to typing before it.

- Store recursion and Inst commute with structural interpretation. Levels,
  level inequalities and substitutions on closed constant types cannot inspect
  a local id. Check/infer-fvar recover the type in the key. Sort, constant,
  literal, application, projection and let rules read children, types or reducts;
  substituting the rule's actual argument introduces only its support.
- Check/infer-lam and -pi open at d above every previous support level,
  including carried types. Hence a (level,type) key for the new local is fresh
  even if there are duplicate ids elsewhere. The opened body has the lexical
  translation of the old body under one additional entry. Abs matches the
  actual id. An unmatched duplicate at d survives a keep and violates the
  result fvb bound. ClosePi and CloseLam repeat this single-binder argument;
  an abs-skip cannot hide such an occurrence. DefEq-lam, -pi and -eta use the
  common fresh local over both subjects; eta also compares the domains.
- Beta, zeta, delta and application reduction preserve that translation by
  substitution or composition. Iota and projection select from the checked
  constructor spine or instantiate the checked rule rhs. Nat, quotient and
  String rules test addressed heads, digits or syntax and judgments about
  operands. DefEq congruence, symmetry, reduction, irrelevance, structure eta
  and unit rules only require *positive* equality matches. An exact id match
  implies equal interpretation. Where ids differ an optional premise is still
  needed. None of these steps licenses dropping a typing antecedent. In
  particular substitution alone would not prove a conditional rule if collapsing
  locals made an originally ill-typed subject well-typed.
- Empty/direct blocks inspect closed syntax; staged OpenTele compares shared
  parameters by positive match and opens new binders above the cursor and
  prefix. LocalsAfter strictly separates parameters, fields, motives, minors,
  indices, recursive arguments and hypotheses in the required sequences.
  IndApp, Apps, LamPrefix, exact eta and nested restoration use positive
  matches. Closing motives, minor types, recursive calls, right-hand sides
  and nested recipes uses the same checked abstraction. ScopeClear follows
  carried types as well as projection owners. A declaration slot, private
  shadow or universe parameter is never compared by a free-variable key.
- Contains([y],x) returns 0 for distinct ids, even if both denote fvar(d,A).
  Its literal contract is membership by id. The positive case of FamilyFields
  therefore witnesses real visibility. For the converse at a completed
  family-ctor, every result index occurs in Apps(motive,result_indices) in
  minor_result. ClosePi over fields followed by hypotheses has to abstract
  every occurrence of the field at d. LocalsAfter separates these binders
  strictly by level. A distinct id y at the same level cannot be abstracted
  by a higher hypothesis or by a different field and fails fvb≤d at x.
  Thus id membership cannot miss a semantically equal variable among the
  indices at an accepted seal. A standalone Contains row can miss it and
  must never be used as a proof of structural disequality.
- For infer-app the typing assumption on the application gives typing of
  both children. Infer supplies the function type, Red its Pi view, and
  Inst the translated codomain. For infer-lam and infer-pi inversion makes
  the domain a type, so the extended context for the fresh key exists;
  infer-let substitutes the actual typed value. Infer-proj reads the type of
  the typed target and instantiates the authenticated constructor telescope.
  The Check forms obtain the corresponding domain and argument facts from
  positive premises. For defeq-irrel both types come from typed subjects;
  reducing the first type's sort to Prop and comparing the types allows proof
  irrelevance. Defeq-red chains through the typed reduct; defeq-app and the
  binder rules compare typed subexpressions; structure eta checks the typed
  fields or the zero-field case. No comparison substitutes a prover-selected
  ill-typed middle term. Reduction starts with the translated well-typed
  redex. Beta and zeta substitute its own argument or value; delta instantiates
  the authenticated body. Iota instantiates the closed rule rhs with prefix,
  fields and tail. For K-like iota no new fields enter the result; eta uses
  projections of the target. Literal helpers produce closed literals or their
  fixed expansions, and quotient reduction applies the subject's function
  to its exposed representative. Transitivity of Red uses preservation at
  the first step. These are the conversion and preservation
  assumptions (section 7), applied in the realized context. No additional
  claim about unique typing in Lean is needed.

## 5. Universe levels

The kernel compares universe levels by normal forms (`kernel/level.cpp`): `is_equivalent(a, b)`
is `normalize(a) == normalize(b)`, and `is_geq(a, b)` runs `is_geq_core` on `normalize(a)` and
`normalize(b)`, normalizing again at every recursive call. K reproduces both functions; it does
not decide the semantic order of levels. The kernel sorts universe parameters by name, which an
address does not bind; K orders `param i` by its position `i`. K's verdict on a declaration is
therefore the kernel's verdict on the same content with universe parameters named in the order of
their positions, and, for an inductive, after the name `u` that the kernel gives the eliminator's
universe parameter. Lean 4.36.0 accepts `T.{u,v} : Sort (max u (v+1)) → Sort (imax u (v+1))`
and rejects the same declaration with the parameter names swapped.

**Order.** `LLt(a, b)` is `is_norm_lt(a, b)`, which compares the bases of `a` and `b` after
peeling successors: by kind in the kernel's order `zero < max < imax < param`, parameters by
position, `max` and `imax` nodes by their left children and then by their right children, and
equal bases by offset.

```
llt-offset    LOffset(a) = (base, ka)    LOffset(b) = (base, kb)    ka < kb           ==>  LLt(a, b)
llt-zero      LOffset(a) = (x, ka)    LOffset(b) = (y, kb)    x = zero    kind(y) != zero
              ==>  LLt(a, b)
llt-max       as llt-zero with    x = max _ _    y = imax _ _ or param _              ==>  LLt(a, b)
llt-imax      as llt-zero with    x = imax _ _    y = param _                          ==>  LLt(a, b)
llt-param     as llt-zero with    x = param i    y = param j    i < j                  ==>  LLt(a, b)
llt-lhs       as llt-zero with    x = K p q    y = K p' q'    K is max or imax    LLt(p, p')
              ==>  LLt(a, b)
llt-rhs       as llt-zero with    x = K p q    y = K p q'    K is max or imax    LLt(q, q')
              ==>  LLt(a, b)
```

`is_norm_lt` is a strict total order on structures: every derivable `LLt(a, b)` holds, and then
`a` and `b` differ. `llt-rhs` needs equal left children by identifier, so a second identifier
for one structure can only make a fact underivable.

**Normal form.** `LNorm(l) = n` is `normalize(l)`. With `LOffset(l) = (r, k)`: a `zero` or
`param` base is its own normal form; for `r = imax a b` the result is `succ^k` of `mk_imax` of
the normal forms of `a` and `b`; for a `max` node `r` it is the kernel's fold of `rargs`.
`LFlat(m, t)` says that `t` is a leaf of the `max` tree of `m` (`push_max_args`), and
`LArg(r, x)` that `x` is one of the kernel's `args` for `r`: a leaf of the normal form of a leaf
of `r`.

```
lflat-leaf    kind(t) != max                                                      ==>  LFlat(t, t)
lflat-l       m = max a b    LFlat(a, t)                                          ==>  LFlat(m, t)
lflat-r       m = max a b    LFlat(b, t)                                          ==>  LFlat(m, t)
lnorm-arg     r = max _ _    LFlat(r, t)    LNorm(t) = nt    LFlat(nt, x)         ==>  LArg(r, x)

lnorm-atom    LOffset(l) = (r, k)    r = zero or r = param _                      ==>  LNorm(l) = l
lnorm-imax    LOffset(l) = (r, k)    r = imax a b    LNorm(a) = a'    LNorm(b) = b'
              LIMaxS(a', b') = m    LOffset(m) = (c, km)    LOffset(n) = (c, km + k)   ==>  LNorm(l) = n
lnorm-max     LOffset(l) = (r, k)    r = max _ _    LNList(r, k, args) = (n, first, maxoff)
              LDom(r, args)                                                        ==>  LNorm(l) = n

lnlist-one    args = lsnoc(lnil, x)    LArg(r, x)    LOffset(x) = (c, kx)    LOffset(out) = (c, kx + k)
              ==>  LNList(r, k, args) = (out, x, kx)
lnlist-snoc   args = lsnoc(p, x)    p != lnil    LNList(r, k, p) = (o, y, m)    LArg(r, x)
              LOffset(x) = (c, kx)    LOffset(y) = (c_y, ky)    LLt(c, c_y)
              LOffset(xs) = (c, kx + k)    LMaxS(xs, o) = out    maxoff = max(kx, m)
              m < kx if c = zero                       ==>  LNList(r, k, args) = (out, x, maxoff)

ldom-max      m = max a b    LDom(a, args)    LDom(b, args)                       ==>  LDom(m, args)
ldom-leaf     kind(t) != max    LNorm(t) = nt    LDomN(nt, args)                  ==>  LDom(t, args)
ldomn-max     m = max a b    LDomN(a, args)    LDomN(b, args)                     ==>  LDomN(m, args)
ldomn-leaf    kind(a) != max    LGet(args, i) = x    LOffset(a) = (c, ka)    LOffset(x) = (c_x, kx)
              ka <= kx    c_x = c or c = zero                                    ==>  LDomN(a, args)
```

`args` holds the kernel's `rargs` from the largest to the least, so the last cell is the least
argument and `LNList` folds `mk_max` from the right as `mk_max(buffer)` does. These rows force
`args` to be exactly `rargs`: consecutive bases are strictly increasing, so the entries have
distinct bases in the kernel's sorted order; each entry is an argument (`LArg`); every argument
is dominated (`LDom`, `LDomN`), so every base occurs and its entry has the largest offset of its
base. A numeral is kept only when no other entry has an offset as large (the `lnlist-snoc`
condition, on the least entry); a numeral that is dropped is dominated by an entry with an
offset at least its own, as the kernel requires. The output is the fold with `k` successors on
every entry, through the exact `LMaxS` of section 3.10, including its simplification when an
entry is a successor of the fold of the entries after it.

**Comparison.** `LvlLeq(u, 0, v, 0)` is `is_geq(v, u)`: each rule normalizes both sides,
`LNorm(v) = n1` and `LNorm(u) = n2`, and is one branch of `is_geq_core(n1, n2)`. Its premises are
again `is_geq` facts, which normalize again.

```
geq-eq        LNorm(v) = n    LNorm(u) = n                                         ==>  LvlLeq(u,0,v,0) @r
geq-zero      LNorm(u) = n2    n2 = zero                                           ==>  LvlLeq(u,0,v,0) @r
geq-max-r     n2 = max a b    LvlLeq(a,0,n1,0) @<r    LvlLeq(b,0,n1,0) @<r         ==>  LvlLeq(u,0,v,0) @r
geq-max-l     kind(n2) != max    n1 = max a b    c = a or c = b    LvlLeq(n2,0,c,0) @<r
              ==>  LvlLeq(u,0,v,0) @r
geq-imax-r    n2 = imax a b    LvlLeq(a,0,n1,0) @<r    LvlLeq(b,0,n1,0) @<r        ==>  LvlLeq(u,0,v,0) @r
geq-imax-l    kind(n2) not max or imax    n1 = imax a b    LvlLeq(n2,0,b,0) @<r    ==>  LvlLeq(u,0,v,0) @r
geq-offset    kind(n2) not max or imax    kind(n1) != imax
              LOffset(n1) = (b1, k1)    LOffset(n2) = (b2, k2)    b1 = b2 or b2 = zero    k2 <= k1
              ==>  LvlLeq(u,0,v,0) @r
geq-succ      kind(n2) not max or imax    kind(n1) != imax
              LOffset(n1) = (b1, k)    LOffset(n2) = (b2, k)    k > 0    LvlLeq(b2,0,b1,0) @<r
              ==>  LvlLeq(u,0,v,0) @r
```

The kind conditions reproduce the fall-through of `is_geq_core`: a `max` or `imax` right side
returns its conjunction, a `max` left side returns only on success, and the offset comparison is
reached when neither side is an `imax` and the right side is not a `max`. `geq-succ` does not
show that the offset comparison failed: where that comparison applies with equal offsets it
succeeds too.

**Consumers.** Level equality is `is_equivalent`: `defeq-sort` (the kernel's
`quick_is_def_eq` on two sorts), `lvleqa-snoc` (`is_def_eq` on universe lists) and the mutual
universe check of `adm-family` (`check_inductive_types`) look up `LNorm(u) = n` and `LNorm(v) = n`
with one `n`, and skip the lookups for equal identifiers. `defeq-const` compares the universes
of a definition or a theorem only when they are identical, because the kernel unfolds such a
constant before it compares universes. `ctor-field` and `family-fields-snoc` require
`LvlLeq(l_a, 0, l, 0)`, the `is_geq` of `check_constructors`; `family-fields-prop` covers its
`normalizes_to_zero` alternative. Proof irrelevance and theorem admission require the store's
`zero` attribute of the sort's level, which is the kernel's `is_prop`.

**Well-foundedness.** Order the unranked facts by the identifier of their first argument, then,
for a `max` node, `LDom` before `LNList` before `LNorm`, and for any other node `LNorm` before
`LDom`. Every premise above is smaller in that order: `lnorm-max` with `l = succ^k r` uses `r <= l`
and a `max` node `r`; `LArg(r, x)` normalizes a leaf strictly below `r`; `ldom-leaf` normalizes
its own non-`max` subject; `LNList` recurses on the array prefix, and `LDomN`, `LFlat`, `LLt`
and `LOffset` recurse on children.

## 6. Typing

Every typing rule has a `Check` form and an `Infer` form. `Infer` forms omit the checks of
arguments and binder domains, as the kernel's infer-only mode does.

```
check-fvar     e = fvar(d, A)                                                   ==>  Check(e, A) @r

check-sort     e = sort l     T = sort (succ l)                                 ==>  Check(e, T) @r

check-const    e = const(c, us)     ConstType(c) = (n, t) @q     q < r
               len(us) = n     LInstS(t, us) = T                                ==>  Check(e, T) @r

check-app      e = app f a
               Check(f, F) @<r     Red(F, P) @<r (optional)     P = pi A B
               Check(a, A') @<r    DefEq(A', A, 1) @<r (optional)
               Inst(B, [a], 0) = R                                              ==>  Check(e, R) @r
check-app-open as check-app, using DefEq(A', A, 0) and requiring a different shape or
               head address than the pinned eagerReduce applied to two arguments

check-lam      e = lam A b
               Check(A, S) @<r     Red(S, sort u) @<r (optional)
               x = fvar(d, A)      d >= fvb(e)
               Inst(b, [x], 0) = b'      Check(b', B') @<r
               Abs(B', [x], d, 0) = B    fvb(B) <= d     P = pi A B             ==>  Check(e, P) @r

check-pi       e = pi A b
               Check(A, S) @<r     Red(S, sort u) @<r (optional)
               x = fvar(d, A)      d >= fvb(e)
               Inst(b, [x], 0) = b'      Check(b', S') @<r    Red(S', sort v) @<r (optional)
               LIMaxS(u, v) = w     T = sort w                                  ==>  Check(e, T) @r

check-let      e = let A v b
               Check(A, S) @<r     Red(S, sort u) @<r (optional)
               Check(v, V) @<r     DefEq(V, A) @<r (optional)
               Inst(b, [v], 0) = b'      Check(b', T) @<r                       ==>  Check(e, T) @r
```

`[x]` is the one-entry array `snoc(nil, x)`. Every subject has `lbr = 0` (section 8.7); the rules
above preserve it, and admission requires it of declarations.

The `Infer` forms keep the store lookups, structural premises, and freshness conditions of the
`Check` forms and drop the checks of arguments and binder domains:

```
infer-fvar     as check-fvar, concluding Infer(e, A) @r
infer-sort     as check-sort, concluding Infer(e, T) @r
infer-const    as check-const, concluding Infer(e, T) @r
infer-app      e = app f a    Infer(f, F) @<r    Red(F, P) @<r (optional)    P = pi A B
               Inst(B, [a], 0) = R                                              ==>  Infer(e, R) @r
infer-lam      e = lam A b    x = fvar(d, A)    d >= fvb(e)    Inst(b, [x], 0) = b'
               Infer(b', B') @<r    Abs(B', [x], d, 0) = B    fvb(B) <= d    P = pi A B   ==>  Infer(e, P) @r
infer-pi       as check-pi with Infer(A, S) @<r and Infer(b', S') @<r, keeping both optional Red premises
infer-let      e = let A v b    Inst(b, [v], 0) = b'    Infer(b', T) @<r          ==>  Infer(e, T) @r
infer-check    Check(e, T) @<r                                                  ==>  Infer(e, T) @r
```

Premise indices: `infer-app` 0 and 1, `infer-lam` 0, `infer-pi` 0 to 3 as `check-pi`,
`infer-let` 0.

### 6.1 Literals

```
check-nat      kind(e) = nat    W(e) ≤ 2^24    T = const(c, us)    us = lnil
               Address(c) = the pinned address of Nat    ConstType(c) = (0, t) @<r   ==>  Check(e, T) @r
check-string   kind(e) = str    T = const(c, lnil)    Address(c) = pinned String
               ConstType(c) = (0, t) @<r  ==>  Check(e, T) @r
infer-nat      as check-nat, concluding Infer(e, T) @r
infer-string   as check-string, concluding Infer(e, T) @r
```

For natural typing, W(e) ≤ 2^24 in the word measure of section 7.1.
The literal's digits or characters are valid by the literal store (section 2.3). The type
constant is authenticated by its address (`docs/hashing.md`), so it is the imported `Nat` or
`String` whatever slot carries it; `ConstType` at a lower rank makes it a constant of the
environment. This is the kernel's `infer_lit`, `mk_constant(Nat)` or `mk_constant(String)`.

### 6.2 Projections

Write `np = len(params)`, `ni = len(indices)`, and `zero(l)` for the level store's
`normalizes_to_zero` attribute (section 2.1).

The zero flag is complete for equivalence to zero at the given symbolic
parameter count. Zero has the flag. A successor is positive and a parameter
can be assigned one. A max is identically zero exactly when both arguments
are. An imax is identically zero exactly when its right argument is, since
a positive right argument is a lower bound for its value. This proves the
claim by structural induction. Thus a sort obtained from derived Infer and
Red on a parametrically well-typed family has the kernel's zero flag, using
unique typing and sort injectivity. A negative flag permits some assignment
to zero out the level as well as another assignment to make it positive
when the level is, for example, a parameter. For a generically well-typed
family, uniqueness of typing identifies this inferred sort with the owner's
instantiated result sort. The zero test then makes the same choice as the
symbolic kernel. For a data owner the constructor universe bound puts each
field in a sort no larger than its result. A specialization making that result
Prop therefore also makes each field a proof. This argument applies to the
data-mode projection cursor and to the projections inserted by eta-data.
It relies on the catalog's inductive-model and unique-typing obligations.

```
check-proj
  target and owner
    e = proj(c, i, x)    head = const(c, us)    u(c) = u    len(us) = u
    Check(x, S) @<r                                                  [0]
    Red(S, family) @<r (optional)                                    [1]
    Spine(family) = (head, type_args)    Concat(params, indices) = type_args
    IndData(c) = (np, ni, 1, rec) @<r                                [2]
  constructor
    CtorOf(k, c, 0)    CtorData(k) = (np, nf) @q    ConstType(k) = (u, ctor_ty) @q    q < r
                                                                     [3], [4], same rank q
    i < nf    LInstS(ctor_ty, us) = shifted
  field
    Concat(params, fields) = args    len(fields) = i
    ProjResult(c, x, family, shifted, args, np, T) @<r               [5]
  ------------------------------------------------------------------------------
  Check(e, T) @r

infer-proj     as check-proj with Infer(x, S) @<r as premise [0], concluding Infer(e, T) @r

proj-cursor-nil
  args = nil    cursor = t    prop ∈ {0, 1}
  ------------------------------------------------------------------------------
  ProjCursor(c, x, np, prop, t, args, cursor) @r

proj-cursor-param
  args = snoc(p, arg)    init = pi A body    len(p) < np    prop ∈ {0, 1}
  ProjCursor(c, x, np, prop, t, p, init) @<r                         [0]
  len(one) = 1    one = snoc(_, arg)    Inst(body, one, 0) = cursor
  ------------------------------------------------------------------------------
  ProjCursor(c, x, np, prop, t, args, cursor) @r

proj-cursor-field
  as proj-cursor-param, with len(p) >= np instead of len(p) < np, and
  arg = proj(c, len(p) - np, x)    prop = 1 implies lbr(body) = 0

proj-cursor-proof
  as proj-cursor-field without the lbr condition, and
  prop = 1    Infer(A, S) @<r [1]    Red(S, sort) @<r (optional) [2]    sort = sort l    zero(l) = 1

proj-result-data
  Infer(family, S) @<r [0]    Red(S, sort) @<r (optional) [1]    sort = sort l    zero(l) = 0
  ProjCursor(c, x, np, 0, t, args, cursor) @<r                       [2]
  cursor = pi T _
  ------------------------------------------------------------------------------
  ProjResult(c, x, family, t, args, np, T) @r

proj-result-proof
  Infer(family, S) @<r [0]    Red(S, sort) @<r (optional) [1]    sort = sort l    zero(l) = 1
  ProjCursor(c, x, np, 1, t, args, cursor) @<r                       [2]
  cursor = pi T _
  Infer(T, S_field) @<r [3]    Red(S_field, sort_field) @<r (optional) [4]
  sort_field = sort l_field    zero(l_field) = 1
  ------------------------------------------------------------------------------
  ProjResult(c, x, family, t, args, np, T) @r
```

`ProjCursor(c, x, np, prop, t, args, cursor)` walks the constructor type `t` (instantiated at
the owner's universes): each step needs a syntactic Pi and instantiates its body with the next
entry of `args`, first the `np` parameter arguments of the target's type, then the projections
`proj(c, 0, x)`, `proj(c, 1, x)`, … of the earlier fields. `ProjResult` then reads the domain of
field `i`. `prop` records whether the target's type is a proposition; `proj-result-data` and
`proj-result-proof` fix it from the target type's sort, so a cursor of the wrong mode does not
match.

**Soundness.** This is the kernel's `infer_proj` (`type_checker.cpp`): the target's type reduces
to an application of the owner `c` with `np + ni` arguments; `c` has exactly one constructor (the
kernel allows indices and recursion, and so does `IndData(c) = (np, ni, 1, rec)`); the
constructor type, instantiated at the owner's universes and parameters, is walked with the
earlier fields replaced by projections of `x`. `CtorOf(k, c, 0)` and the constructor facts at one
admission rank fix the constructor's type and counts. If the target's type is a proposition
(`zero(l) = 1`, the kernel's `is_prop` up to normalization), the selected field must be a proof
and every earlier field on which the remaining type depends must be a proof; the rules allow a
non-proof earlier field only when the body does not depend on it (`lbr(body) = 0`). The kernel
also whnf-reduces the constructor type before each binder; the rules need syntactic binders,
which is stricter. For a well-typed projection, inversion gives the target's type, which fixes
the same binder of the only constructor, and substitution with earlier well-typed projections
gives the dependent result type.

**Conditional premises.** `check-app`: `F` is the type of the checked `f`, `P` a reduct of `F`, `A`
a sub-term of `P`, `A'` the type of the checked `a`. `check-lam`, `check-pi`: `S` and `S'` are types
of checked terms. `check-let`: `V` is the type of the checked `v`, `A` is a checked type. No `Check`
rule in the basic typing group has an `Infer` premise; `check-proj` consumes Infer through `ProjResult` (section 6.2).

**Soundness against lean4lean** (by induction on derivations; `Γ` is the context of section 4):

- `check-fvar`: lean4lean's `bvar` rule after reading the context as a telescope.
- `check-sort`: `sortDF` with `l ≈ l`. For any parameter count at least the judgment’s own
  `lpb` (including its context), `l.WF` holds at that count. To interpret a derivation,
  first take a count large enough for every premise. Admission bounds `lpb` of the
  admitted type and value by `u`. Instantiate with `VLevel.params u`: this fixes
  parameters below `u` and substitutes `zero` at every index at or above `u`, leaving the
  admitted type and value unchanged. Every replacement is well formed at `u`, so
  `IsDefEq.instL` and `HasType.instL` preserve the equality and typing judgments
  for closed unconditional typing and equality conclusions. Conditional open
  judgment imports keep their positional parameters unchanged at each use.
  Specialization can make a previously ill-formed local context well formed,
  so this argument cannot instantiate such a conditional assumption.
- `check-const`: `constDF` with `ls = ls'`; the constant fact comes from an import row (valid by
  the batch's hypothesis) or from an admission row of smaller rank (valid by induction), and
  `LInst` is `instL`.
- `check-app`: `appDF` with `defeqDF` to move `a` from `A'` to `A` and `f` from `F` to `P`
  (`Red` gives `F ≡ P`).
- `check-lam`, `check-pi`: `lamDF`, `forallEDF`, through the context-extension lemma of section 4
  (opening with a fresh `x` and abstracting with the `fvb` check is extending `Γ` by `A`).
- `check-let`: lean4lean has no `let`; the translation of `let A v b` is `b[v]` (decision 17), and
  the rule checks exactly `b[v]` after checking `A` is a type and `v : A`.
- Infer forms: if the subject is well-typed, inversion of `IsDefEq` gives the omitted premises, and
  then the `Check` argument applies. Uniqueness of types up to `≡`
  (`Lean4Lean/Theory/Typing/UniqueTyping.lean`) makes "its type" well-defined up to `defeqDF`.
  Section 7 records the outstanding injectivity obligations behind the cited uniqueness and
  conversion lemmas.

## 7. Reduction

```
red-beta       e = app f a     f = lam A b     Inst(b, [a], 0) = e'            ==>  Red(e, e') @r
red-zeta       e = let A v b   Inst(b, [v], 0) = e'                            ==>  Red(e, e') @r
red-delta      e = const(c, us)   ConstValue(c) = v @q   ConstType(c) = (n, _) @q   q < r
               len(us) = n     LInstS(v, us) = e'    NatOp(c, 0, 0)            ==>  Red(e, e') @r
red-app        e = app f a     Red(f, f') @<r     e' = app f' a                ==>  Red(e, e') @r
red-trans      Red(e, e1) @<r    Red(e1, e2) @<r                               ==>  Red(e, e2) @r
```

`ConstValue` exists only for definitions: theorems and opaque constants are never unfolded
(decision 6, section 5.5). `NatOp(c, 0, 0)` excludes the pinned primitives that the kernel
evaluates (section 7.4). They unfold only through `red-delta-nat-*`, applied to two arguments,
so `red-app` cannot lift an unfolding of the bare constant to an application, and in a
comparison through `defeq-delta-nat`.

**Soundness.** `red-beta` is lean4lean's `WHRed` beta step, `red-delta` uses the definition's
unfolding equation at `us`, and `red-app` reduces the head of an application. Zeta is the identity
under the let translation. The conditional reading needs every step on a well-typed expression
to preserve its type and induce definitional equality. `red-trans` composes these equalities.
The cited results `WHRed.hasType`, `WHRedS.hasType`, and `WHRed.defeq`
(`Typing/HeadReduction.lean`) assume a well-formed environment (`VEnv.WF`) and a context of types
(`OnCtx Γ (env.IsType U)`). The argument extends the hypothesized valid import environment
by induction on admission rank (section 9) and uses the context extension in section 4.
For constructor iota, soundness also uses the validated inductive computation rule.

**Proof audit.** At lean4lean `67f63b0` with Lean `v4.33.0-rc2`, the weak-head reduction
results above and `ParRed.defeq` all depend on `sorryAx`, alongside `propext` and `Quot.sound`.
The same is true of `IsDefEq.uniq`, `IsDefEqU.defeqDF`, and `IsDefEq.trans_l`. The soundness
arguments for the Infer forms and for definitional equality in sections 6 and 8 use the
unique-typing and conversion results. The dependency audit reaches these direct `sorryAx` uses.

- `VEnv.IsDefEqU.sort_inv` and `VEnv.IsDefEqU.forallE_inv_stratified` in
  `Typing/Injectivity.lean`. The latter also feeds `IsDefEqU.forallE_inv`, used in the beta
  case of `ParRed.defeq`. A sorry-free account of sort and pi injectivity for the fragment,
  with environment hypotheses sufficient for its valid imports, is needed for both unique
  typing and subject reduction.
- `VInductDecl.WF` and `VEnv.addInduct` in `Inductive.lean`, and `VEnv.addInduct_WF`
  in `Typing/InductiveLemmas.lean`. The pinned `VEnv.WF` itself depends on the unfinished
  inductive definitions. The full environment model for valid inductive, constructor, and
  recursor imports therefore remains unfinished. The checkers check each such import's
  committed interface and replay a batch conditional on that import's validity.

The upstream dependency audit can be reproduced with
`lake build Lean4Lean.Theory.Typing.HeadReduction` and `lake env lean Audit.lean` at the
pinned revision, with the following contents in `Audit.lean`.

```lean
import Lean4Lean.Theory.Typing.HeadReduction
#print axioms Lean4Lean.VEnv.WHRed.hasType
#print axioms Lean4Lean.VEnv.WHRedS.hasType
#print axioms Lean4Lean.VEnv.WHRed.defeq
#print axioms Lean4Lean.VEnv.ParRed.defeq
#print axioms Lean4Lean.VEnv.IsDefEq.uniq
#print axioms Lean4Lean.VEnv.IsDefEqU.defeqDF
#print axioms Lean4Lean.VEnv.IsDefEq.trans_l
#print axioms Lean4Lean.VEnv.WF
#print axioms Lean4Lean.VEnv.IsDefEq.weakN
#print axioms Lean4Lean.VEnv.HasType.weakN
```

### 7.1 Natural-number addition

`digit(x, i)` is the `i`-th little-endian base-`2^24` digit of the literal `x`, and `0` at or past
its length `len(x)` (literal digits are canonical, section 2.3).

```
nat-add-nil    kind(a) = kind(b) = kind(sum) = nat                             ==>  NatAdd(a, b, sum, 0, 0)
nat-add-snoc   kind(a) = kind(b) = kind(sum) = nat    NatAdd(a, b, sum, i, carry)
               da = digit(a, i)    db = digit(b, i)    ds = digit(sum, i)
               carry ∈ {0, 1}    next ∈ {0, 1}    da + db + carry = ds + next · 2^24
                                                                               ==>  NatAdd(a, b, sum, i + 1, next)

red-nat-ble-{true,false}
               e = app (app (const(c, lnil)) a) b    Address(c) = pinned Nat.ble
               e' = const(result_slot, lnil)    Address(result_slot) = pinned Bool.{true,false}
               ConstType(c) = (0, t) @<r    ConstType(result_slot) = (0, result_type) @<r
               operands a ↠ A, b ↠ B (below)    A, B, gap are valid natural literals
               true:  NatAdd(A, gap, B, max(len(A), len(gap), len(B)), 0)
               false: NatAdd(B, gap, A, max(len(A), len(gap), len(B)), 0)    len(gap) > 0
               ==> Red(e, e') @r

red-nat-zero   e = nat([])    e' = const(c, lnil)
               Address(c) = pinned Nat.zero    ConstType(c) = (0, t) @<r
               ==> Red(e, e') @r

red-nat-succ   e = nat(ds)    W(e) ≤ 2^24    pred = nat(ps)    one = nat([1])
               head = const(c, lnil)    e' = app head pred
               Address(c) = pinned Nat.succ    ConstType(c) = (0, t) @<r
               NatAdd(pred, one, e, max(len(ps), 1, len(ds)), 0)
               ==> Red(e, e') @r

red-nat-beq-true, red-nat-beq-less, red-nat-beq-greater
               as for ble with pinned Nat.beq. True requires the same canonical literal A = B.
               Both other cases return Bool.false. A positive literal gap satisfies
               A + gap = B (less) or B + gap = A (greater).

red-nat-sub, red-nat-sub-trunc
               e = app (app (const(c, lnil)) a) b    Address(c) = pinned Nat.sub
               ConstType(c) = (0,t) @<r    operands a ↠ A, b ↠ B
               W(e') ≤ 2^24    ordinary: B + e' = A    truncated: A + gap = B, gap > 0, e' = nat([])

Every sum in these rules uses NatAdd over all three literal lengths, with zero
initial and final carries. In B + e' = A, each carry is the borrow in A - B
at the next limb. The equation determines the ordinary difference. A positive
gap proves strict order, which determines truncated subtraction and the false
equality result. Identical canonical operands give the true equality result.

red-nat-succ-lit
               e = app head a    head = const(c, lnil)
               Address(c) = pinned Nat.succ    ConstType(c) = (0, t) @<r
               Red(a, a_whnf) @<r (optional) [1]    Red(pred, a_whnf) @<r (optional) [2]    one = nat([1])
               pred and e' are canonical natural literals    W(e') ≤ 2^24
               NatAdd(pred, one, e', max(len(pred), 1, len(e')), 0)
               ==> Red(e, e') @r

red-nat-add    e = app f b    f = app op a    op = const(c, lnil)
               Address(c) = the pinned address of Nat.add    ConstType(c) = (0, t) @<r   [2]
               operands a ↠ A [0, 3], b ↠ B [1, 4]
               kind(A) = kind(B) = kind(e') = nat    W(e') ≤ 2^24    n = max(len(A), len(B), len(e'))
               NatAdd(A, B, e', n, 0)                                          ==>  Red(e, e') @r
```

An operand `a ↠ A` of a binary rule is the pair of optional premises `Red(a, a_whnf)` and
`Red(A, a_whnf)` (likewise `b`, `B` with `b_whnf`), where A is a canonical literal. The premise
indices are 0 and 1 for the two `Red(a, ·)` premises and, after the constant premises, 3 and 4
(4 and 5 for the Boolean results). From a literal the only reduction steps are `red-nat-zero`
and `red-nat-succ`, so `a_whnf` is A, the constant `Nat.zero` (A = 0), or `Nat.succ` applied to
the literal A − 1 with W(A) ≤ 2^24. In each case the kernel's `whnf(a)` is A or `Nat.zero`, which
`reduce_nat` reads as the value of A: it evaluates `Nat.succ` of a literal within the numeral
bound. An operand is never related to its literal by an arbitrary equality.

`NatAdd` is structural. The chain starts and ends
with carry zero and covers every digit of the operands and the result, so `e'` is the literal of
`A + B`. This is the kernel's `reduce_bin_nat_op` for `Nat.add` after `whnf` of both
arguments; the operand premises give `a ≡ A` and `b ≡ B`, and `Nat.add A B ≡ A + B` holds
for the literal values by the pinned `Nat.add`'s definition (the address authenticates it).

For every binary primitive below, the semantic premise is its closed-literal
equation in the pinned kernel's `reduce_nat` implementation. Its address
fixes the declaration and the operand reductions transport that equation to
the application by congruence. Division and modulus use the kernel's
Euclidean operations, including their zero-divisor cases. This argument
uses the pinned primitive semantics directly. The unary branch accelerates
only `Nat.succ`. The equation `Nat.log2 0 = 0` follows by ordinary reduction
of the exported definition.

The empty canonical digit sequence denotes zero. For a successor the digit chain proves
that the predecessor plus one is the literal. Pinning the constructor and its empty universe
list identifies Lean's `nat_lit_to_constructor` step. The same expansion followed by
`defeq-red` witnesses literal comparisons in `is_def_eq_offset`.

The circuit constrains every natural field to [0,2^28). The reference checker
uses its 30-bit natural field profile and evaluates integer arithmetic directly.
In both checkers split digits, carries, indices and offsets are nonnegative.
The pinned 64-bit runtime charges one 8-byte word for a scalar and eight
bytes per used GMP limb for a large natural. For a canonical value X, let
W(X)=max(1,ceil(bit_length(X)/64)). Both successor directions require
`NatBounded` on the successor literal (`e` in the expansion, `e′` in evaluation).
Every binary Nat primitive with a numeric result requires `NatBounded(e′)`,
which enforces W(e′) ≤ 2^24. Structural witnesses such as Bézout products can be larger.
Lean bounds a literal when inferring its type. Its literal-to-constructor expansion
can rely on the literal already being bounded. K checks the expanded literal explicitly.
Lean also bounds the actual results of successor, addition,
subtraction and multiplication. Power and nonzero left shift use the count and
size estimates below. Division, modulus, gcd, bitwise operations and right shift
preserve the operand size bound. Section 7.4 states where a derivation must
evaluate an operation, so that these guards apply where Lean evaluates it. A literal header
authenticates its high digit and length. Its byte count before word rounding
is three times the number of lower digits plus the byte length of the high
digit (one for zero). A remainder in [0,7] ties this count to 8 W(X).

The complete carry chain in `red-nat-succ-lit` uniquely determines the literal result of successor.

For `Nat.ble` the chain proves either `A + gap = B` or `B + gap = A` with a positive gap.
These are the true and false cases of the pinned Boolean comparison on naturals.
The ranked operand reductions transport the result to the actual arguments.

#### Schoolbook multiplication

`red-nat-mul` opens the two applications, empty universe list, pinned Nat.mul
address, ConstType and optional operand DefEq premises as for subtraction.
It requires NatProduct(A,B,e'). Every literal below is canonical. Write L =
2^24 and H = 2^12. Digits outside a literal are zero.

* `nat-product-start` establishes prefix (a,b,len(a),0).
  `nat-product-step` consumes prefix (a,b,i+1,U), with i < len(a).
  It reads d=a[i] and consumes the complete inner chain for (b,U,V,d),
  establishing prefix (a,b,i,V). `nat-product-complete` consumes the
  prefix at 0, optionally exchanging the two input IDs.
* `nat-product-inner-start` establishes position 0 with carry zero.
  `nat-product-inner-step` at j consumes carry c and authenticates
  u=U[j−1] (zero at j=0), b=b[j], v=V[j]. It requires
  u + d b + c = v + L n and publishes carry n at j+1.
  The caller requires final carry zero at max(len(U)+1,len(b),len(V)).
  Thus V=L U+d b. Induction on the suffix of processed digits gives
  the unique schoolbook product.
* Each d and b is split into two 12-bit halves. With d=al+H ah and
  b=bl+H bh, require al bh+ah bl = l+H h, with l < H and h < 2H.
  Require u+c+al bl+H l = v+L k and n=k+h+ah bh. The carry c and n
  are 24-bit, k is in [0,3], and every witness is nonnegative. Both
  sides of each equation are below 2^27, so they hold over integers.
* `nat-product-small` checks the same limb equation with u=c=n=0 at
  position zero and all three lengths at most one. It produces the
  product in one helper row.

#### Euclidean division and modulus

`red-nat-div` and `red-nat-mod` open the pinned Nat.div or Nat.mod
application and its operand and constant premises as for multiplication.
They require NatProduct(B,q,product), complete NatAdd(product,rem,A) and
complete NatAdd(rem,gap,B) with positive gap. The result is q for division
and rem for modulus. The equations force A=B q+rem with 0 ≤ rem < B,
which has exactly one solution. The `red-nat-div-zero` and `red-nat-mod-zero`
cases require a canonical empty B. Division returns the canonical empty
literal and modulus returns A.

#### Greatest common divisor

`red-nat-gcd-left` and `red-nat-gcd-right` open the pinned Nat.gcd
with the same argument and constant premises as multiplication. With G=e',
both require NatProduct(G,x,A), NatProduct(G,y,B), NatProduct(u,A,ua)
and NatProduct(v,B,vb). Left requires complete NatAdd(vb,G,ua), right
requires complete NatAdd(ua,G,vb). Thus G divides both operands, and
every common divisor divides G through the signed integer combination.
These conditions determine the gcd. If one operand is zero they force the
other as result. If both are zero the combination forces G=0.

#### Bitwise conjunction, disjunction and exclusive or

`red-nat-land`, `red-nat-lor` and `red-nat-xor` use the common binary
application and ranked operand premises, with the corresponding pinned
address. Their NatLogic chain binds the two operand IDs, output ID and
operation code (0, 1 or 2). It starts at 0 with `nat-logic-nil` and
requires `nat-logic-step` for each position below the maximum of all three
lengths. Each step authenticates the three zero-extended digits, splits
both input digits into 24 boolean bits and checks their recompositions.
For each pair x,y it recombines xy, x+y−xy or x+y−2xy, respectively,
into the authenticated output digit. These equations fix every result bit.

#### Natural powers

Both reduction forms open the pinned Nat.pow with the binary argument
premises and authenticate the 32-bit exponent K as two zero-extended
digits lo and hi (length at most two, hi below 256).
`red-nat-pow-base` opens A as zero or one. An empty exponent returns
literal one, otherwise it returns A. `red-nat-pow` requires
W(A) K ≤ 2^24 and the completed NatPower(A,lo,hi,R) relation. To
check the bound, split W and K at 12 bits after checking hi ≤ 1.
In their product the cross coefficient is at most 4096 and the high
coefficient at most one. These bounds keep the recombined sum below 2^26.

`nat-power-zero` starts at exponent zero with literal one.
`nat-power-even` and `nat-power-odd` authenticate K=2P+b>0
with one carry between the 24-bit low part and 8-bit high part.
The previous fact is NatPower(A,Plo,Phi,U). Even requires
NatProduct(U,U,R), odd requires NatProduct(U,U,S) and NatProduct(S,A,R).
P is strictly smaller than K. Induction gives R=A^K, including 0^0=1.

#### Shifts

`red-nat-shift-left` and `red-nat-shift-right` bind the corresponding
primitive and operand literals as for multiplication. Authenticate B=24q+s,
0 ≤ s < 24. Split the 28-bit q at 24 bits, carry the low product plus s
into the high part, and compare both parts separately to B's digits.
Left requires 8 W(A) + 3q + floor(s/8) + 1 ≤ 2^27. This also bounds B
below 2^32. Right requires q < len(A). An empty A in
`red-nat-shift-left-zero` returns zero for any B. In
`red-nat-shift-right-zero` require B ≥ 24 len(A), compared as two
base-2^24 digits or by B having more than two digits, and return zero.

A `nat-shift-nil` row starts the authenticated prefix of output digits at
zero for fixed A,R,q,s and direction. Each `nat-shift-left` or
`nat-shift-right` row reads two adjacent zero-extended input digits.
Left reads j=i−q and j−1, and right reads j=i+q and j+1. Negative
indices return zero. Split each digit into low and high parts at 24−s bits
(left) or s bits (right), constraining both parts below the corresponding
powers of two. Left returns low(j)·2^s+high(j−1). Right returns
high(j)+low(j+1)·2^(24−s). These Euclidean splits are unique. Left checks
len(A)+q+1 digits and right checks len(A)−q, requiring len(R) at most
the checked count. This covers every potentially nonzero output bit.

### 7.2 Iota reduction

```
red-iota
  recursor application
    head = const(r, us)    kind(r) = recursor    len(us) = u(r)
    Spine(e) = (head, args)
    RecData(r) = (len(prefix), len(indices)) @<r                      [0]
    Concat(prefix, indices) = before_major    through_major = snoc(before_major, major)
    Concat(through_major, tail) = args
  major premise
    Red(major, major_reduced) @<r (optional)                          [1]
    Spine(major_reduced) = (ctor_head, ctor_args)    ctor_head = const(k, _)    kind(k) = constructor
    Concat(ctor_prefix, fields) = ctor_args
  computation rule
    public(r)    public(k)    rhs mentions no private slot
    lbr(rhs) = 0    fvb(rhs) = 0    lpb(rhs) <= u(r)
    RecItem(r, j, hash(REC_RULE [len(fields)]; Address(k), H(rhs)))
  result
    LInstS(rhs, us) = rhs_shifted    Apps(rhs_shifted, prefix) = prefix_app
    Apps(prefix_app, fields) = field_app    Apps(field_app, tail) = e'
  ------------------------------------------------------------------------------
  Red(e, e') @r

red-iota-k
  as red-iota, with the major premise group replaced by
    Spine(major_reduced) = (ctor_head, ctor_args)    ctor_head = const(k, levels)    kind(k) = constructor
    Concat(ctor_prefix, fields) = ctor_args    len(fields) = 0    j = 0
    RecK(r, len(ctor_args)) @q0                                       [1], q0 the rank of [0]
    Infer(major, major_type) @<r                                      [2]
    Red(major_type, family) @<r (optional)                            [3]
    family_head = const(family_slot, levels)    kind(family_slot) = inductive
    Spine(family) = (family_head, family_args)
    Concat(ctor_args, family_indices) = family_args    len(family_indices) = len(indices)
    CtorOf(k, family_slot, 0)
    DefEq(major, major_reduced, 1) @<r (optional)                     [4]

red-iota-eta
  as red-iota, with Red(major, major_reduced) [1] replaced by
    Red(major, eta_target) @<r (optional)                             [1]
    EtaMajor(eta_target, major_reduced) @<r                           [2]
    Stuck(eta_target, 1) @<r                                          [3]
```

`public(c)` says that the slot store does not mark `c` private: `c` is not a member of the
private family of a nested admission (section 9.3).

`RecItem(r, j, d)` is an unranked fact: recursor `r`'s computation rule at position `j` has the
digest `d`. Import rows provide the rule items of an imported recursor from its opened info: the
ordered rule digests are absorbed into the complete import chain with fixed multiplicity one, so
no unused branch can publish a rule. Admission rows provide those of an admitted recursor
(`adm-direct`, `family-ctor`, `nested-publish-ctor`, `nested-publish-rule`, section 9), each
bound to the constructor at its exact position. `RecData(r) = (nprefix, nindices)` gives the
number of parameters, motives, and minors and the number of indices; `RecK(r, np)` exists only
for a recursor with the K flag.

**Soundness.** `red-iota` is the kernel's `inductive_reduce_rec` (`inductive.h`): the major
premise sits immediately after the parameters, motives, minors, and indices; after head reduction
it is an application of a constructor `k`; the rule for `k` is instantiated at the recursor's
universes, applied to the prefix, to the constructor's last `nfields` arguments, and to the
arguments after the major premise. The rule item binds the right-hand side and field count to
`k`'s address at its position, and the admission of `r` validated that rule (the computation rule
of Lean's construction), so `e ≡ e'` by the recursor's computation equation. Because
`len(fields)` is in the digest, the field split is the rule's. For a natural literal major, the optional reduction premise can end with
`red-nat-zero` or `red-nat-succ`. A `Nat.succ` constructor is allowed in `red-iota` only for a
literal major premise, which the kernel expands without evaluating; any other major that
reduces to `Nat.succ X` uses `red-iota-succ`, with the evidence of section 7.4.
A String literal uses the String-specific iota rule below.

`red-iota-k` is the kernel's `to_cnstr_when_K`: for a K recursor (one type in `Prop` with one
constructor without fields), the major premise is replaced by the constructor applied to the
parameters of the major's type. The replacement's universes and parameter arguments are read
from the inferred major type's inductive application. `CtorOf(k, family_slot, 0)` ties the head
of that application to the replacement constructor, which the authenticated rule item already
ties to the recursor, so the major's type is the recursor's own inductive.

**Why `red-iota-k` has no type-equality premise.** The kernel's `to_cnstr_when_K` checks
`is_def_eq(infer_type(major), infer_type(replacement))` and relies on proof irrelevance for the
rest. The rule instead requires `DefEq(major, replacement)`, and that premise implies the type
equality for every term the conclusion is about:

- `DefEq` is conditional on both subjects being well typed (section 8). When `e` is well typed
  so is its major premise, and the replacement is well typed too: its universes and parameters
  are read from the major's type, whose head is the constructor's own inductive (`CtorOf`), and
  `k` takes exactly those parameters and no fields.
- Every `DefEq` rule preserves "equal well-typed terms have equal types". `defeq-irrel`, the rule
  an honest certificate uses here, requires `DefEq(P, Q)` between the two inferred types.
  `defeq-unit` and `defeq-struct` apply only to unindexed inductives and compare the inferred
  types (`DefEq(T, B)` and `DefEq(A, B)`). `defeq-app`, `defeq-lam`, `defeq-pi`, `defeq-proj`,
  `defeq-const`, and `defeq-sort` relate equal heads and componentwise-equal arguments, so the
  types agree by induction and unique typing. `defeq-eta` requires `DefEq(A, A')` between the
  domains (section 8) and equal bodies. `defeq-symm` is symmetric, and `defeq-red` composes with a
  `Red` step, which preserves types on well-typed terms. In particular no rule relates a proof of
  `I ps is` to `k ps` without comparing their types, so a proof of an index instance other than
  the constructor's indices is never replaced.

Any new `DefEq` rule must preserve "equal well-typed terms have equal types" (the typed reading
of section 8, where `DefEq(a, b)` on well-typed terms means `a ≡ b : A` for one `A`); otherwise
`red-iota-k` needs the kernel's explicit type-equality premise.

`red-iota-eta` is the kernel's `to_cnstr_when_structure`: a major premise of a non-recursive,
unindexed structure type that is not a proposition is expanded to the constructor applied to the
parameters and the projections of the major (`EtaMajor`, end of section 8). The kernel expands
only the `whnf` of the major, and only when that is not a constructor application, so
`Stuck(eta_target, 1)` certifies both (section 7.4). The rule item's
constructor `k` is the structure's only constructor, so the structure is the recursor's major
inductive, as the kernel requires.

### 7.3 Projection reduction

```
red-proj       e = proj(c, i, x)    Red(x, major) @<r (optional) [0]
               CtorData(k) = (np, nf) @<r [1]    i < nf    CtorOf(k, c, j)
               Spine(major) = (head, args)    head = const(k, _)
               Get(args, np + i) = e'                                           ==>  Red(e, e') @r
```

This is the kernel's `reduce_proj`: once the target reduces to a constructor application, the
projection is the argument at the parameter count plus the field index. `CtorOf` binds the
constructor to the projection's owner, and `CtorData` fixes its parameter and field counts.

### 7.4 Evaluation guards and the kernel's reduction order

The pinned kernel's `reduce_nat` acts on a *primitive application*: one of the fourteen pinned
binary primitives of section 7.1 applied to exactly two arguments, or `Nat.succ` applied to one,
with an empty universe list. It puts each argument in weak head normal form with `whnf`, the
first one first, and evaluates when both are literals or `Nat.zero`. It refuses the declaration
when a guard fires: a `Nat.pow` exponent or nonzero `Nat.shiftLeft` amount beyond 32 bits, the
power or shift size estimate, or a successor, sum, difference or product result beyond the
numeral limit. `whnf` calls `reduce_nat` on every `whnf_core` result before it unfolds a
definition. `lazy_delta_reduction` calls it on both compared terms before every delta step, but
only when neither has a free variable or in eager mode.

The order of `is_def_eq_core(t, s)` decides where those calls happen. After `quick_is_def_eq`
(equal terms, lambdas, pis, sorts, literals), both terms go through `whnf_core` with
`cheap_proj = true`. Then come `is_def_eq_proof_irrel` and `lazy_delta_reduction`, the
constant, free-variable and projection comparisons, and `whnf_core` with `cheap_proj = false`.
Only then come `is_def_eq_app`, eta, structure eta, String literal expansion and the unit-like
test. `whnf_core` performs beta, zeta and projection steps, and recursor and quotient
reductions: with `cheap_proj = true` it puts a projected term through `whnf_core`, otherwise
through `whnf`, and it always puts a recursor's or quotient eliminator's major premise through
`whnf`. It neither unfolds definitions nor calls `reduce_nat` at the head. So the kernel computes
`whnf` of a major premise, and through it `reduce_nat`, before it compares anything. A K
derivation that compares a term without reducing it must show that the kernel's `whnf_core`
leaves that term unchanged, or the kernel may have evaluated inside it.

`m_eager_reduce` (eager mode) is set only around the comparison `is_def_eq(a_type, d_type)` that
`infer_app` makes in checking mode when the argument is `eagerReduce _ _`, and it stays set for
everything that comparison computes.

`NatOp(c, k, x)` is an unranked fact of the slot store. `k` is the class of the slot's
authenticated address: 1 to 14 for the binary primitives in the order of
`vlean_hash::reserved::nat_primitive_addresses`, 15 for `Nat.succ`, and 0 for every other
slot. The store compares the first limb with each pinned address (the first limbs are
distinct), selects at most one, and compares the full digest. Each slot has exactly one class,
and a slot of nonzero class is public.
`x` is 1 when the slot's kind is recursor, `Quot.lift` or `Quot.ind`, and 0 otherwise.

```
red-delta-nat-left
               e = app f b    f = app op a    op = const(c, lnil)    NatOp(c, k, _)    1 ≤ k ≤ 14
               ConstValue(c) = v @q    ConstType(c) = (0, t) @q    q < r
               e' = app f' b    f' = app v a    LInstS(v, lnil) = v
               Red(a, w) @<r (optional) [2]    Stuck(w, n) @<r [3]               ==>  Red(e, e') @r
red-delta-nat-right
               as red-delta-nat-left, with the first argument a literal operand instead:
               Red(a, a_whnf) @<r (optional) [2]    Red(A, a_whnf) @<r (optional) [3]
               A a canonical literal    Red(b, w) @<r (optional) [4]    Stuck(w, n) @<r [5]
                                                                                ==>  Red(e, e') @r

stuck-fvar     Spine(w) = (head, args)    head = fvar(_, _)                    ==>  Stuck(w, 1) @r
stuck-const    Spine(w) = (head, args)    head = const(c, us)    kind(c) ∈ {axiom, opaque}
                                                                                ==>  Stuck(w, 1) @r
stuck-proj     Spine(w) = (head, args)    head = proj(c, i, x)
               Red(x, m) @<r (optional) [0]    Stuck(m, 1) @<r [1]               ==>  Stuck(w, 1) @r
stuck-rec      Spine(w) = (head, args)    head = const(r, us)    kind(r) = recursor
               public(r)
               RecData(r) = (len(prefix), len(indices)) @<r [0]
               Concat(prefix, indices) = before    through = snoc(before, major)    Concat(through, tail) = args
               Red(major, m) @<r (optional) [1]    Stuck(m, 1) @<r [2]
               Infer(major, T) @<r [3]    Red(T, F) @<r (optional) [4]
               Spine(F) = (const(I, ls), _)    kind(I) = inductive    public(I)
               IndData(I) = (np, ni, nc, rec) @<r [5]    nc ≠ 1                  ==>  Stuck(w, 1) @r
stuck-rec-one  as stuck-rec, with nc = 1 instead of nc ≠ 1, and
               CtorOf(k, I, 0)    public(k)    CtorData(k) = (np, nf) @<r [6]    nf ≥ 1
               if ni = 0 and rec = 0:  Infer(F, S) @<r [7]    Red(S, sort l) @<r (optional) [8]
                                       l the level node zero                    ==>  Stuck(w, 1) @r
stuck-rec-opaque
               the public recursor application, RecData [0], Red(major, m) [1] as stuck-rec, and
               RecK(r, np) @<r [3] with Stuck(m, 1) @<r [2],
               or Spine(m) = (const(d, _), _) with kind(d) = theorem              ==>  Stuck(w, 1) @r
stuck-quot     Spine(w) = (head, args)    head = const(c, us)    kind(c) ∈ {Quot.lift, Quot.ind}
               through = snoc(prefix, major)    Concat(through, tail) = args
               len(prefix) = 5 for Quot.lift, 4 for Quot.ind
               Red(major, m) @<r (optional) [0]    Stuck(m, n) @<r [1]          ==>  Stuck(w, 1) @r
stuck-succ     w = app head v    head = const(c, lnil)    NatOp(c, 15, _)
               Red(v, m) @<r (optional) [0]    Stuck(m, n') @<r [1]              ==>  Stuck(w, 0) @r
```

Every `Stuck` subject has no loose bound variables. `public` is as in section 7.2.

`Stuck(w, n)` says that the kernel's `whnf(w)` is `w` and that `w` is neither a literal nor
`Nat.zero`. `n = 1` says moreover that `w` is not a constructor application. Each rule except
`stuck-rec-opaque` is the case of `whnf` (`type_checker.cpp`, `whnf`, `whnf_core`, `reduce_nat`,
`unfold_definition`) that returns its argument:

- A free-variable head: K has no let-bound free variables, so `whnf_core` leaves the spine,
  `reduce_nat` sees no constant head and `unfold_definition` finds none.
- An axiom or opaque head: neither is a recursor or quotient, so `whnf_core` leaves the spine;
  the kernel's `is_delta` uses `has_value()`, which holds for definitions and theorems only.
  The pinned primitives are definitions, so `reduce_nat` does not apply. A theorem head is
  excluded because the kernel unfolds theorems and K never does.
- A projection head: `whnf_core` puts the subject in `whnf` (`reduce_proj` with
  `cheap_proj = false`) and projects only from a string literal or a constructor application.
  `Stuck(m, 1)` excludes both.
- A recursor head: `inductive_reduce_rec` puts the major premise in `whnf` and finds a rule only
  for a constructor application, after expanding a literal. Two steps can replace a major premise
  that is not a constructor application, and both need an inductive with exactly one
  constructor. `to_cnstr_when_K` runs first, for a K-like recursor: a proposition whose one
  constructor has no fields. `to_cnstr_when_structure` runs after `whnf`, for a structure-like
  inductive (one constructor, no indices, not recursive) whose major type is outside
  `Prop` according to `is_prop`. `stuck-rec` excludes one constructor. `stuck-rec-one` allows it when the
  constructor has a field, so the recursor is not K-like, and when the inductive has indices, is
  recursive, or has the sort `sort zero`. The literal zero required by K suffices for the
  kernel's normalized `is_prop` test. The major's inferred type has the
  recursor's major inductive as its head when the recursor application is well typed.
- A quotient eliminator: `quot_reduce_rec` puts the argument at position 5 (`Quot.lift`) or 4
  (`Quot.ind`) in `whnf` and reduces only an application of `Quot.mk` to three arguments. No
  `Stuck` rule has a `Quot.mk` head.
- `Nat.succ v`: `reduce_nat` puts `v` in `whnf`, which is not a literal or `Nat.zero` by the
  premise, and returns no result; a constructor does not unfold.

`stuck-rec-opaque` is not such a case. It covers what K does not compute: for a K-like
recursor, the comparison in `to_cnstr_when_K` of the major's type with the type of the
constructor, which K would need to show fails; and for a major premise that reduces to a
theorem application, the kernel's unfolding of the theorem in `whnf`. Honest Init
declarations need it: 24 of the 11,194 Init units of the review census use it, for example
`WellFounded.fixF_eq` and `BitVec.iunfoldr.eq_test`. The kernel can reduce such an application
where K claims `Stuck`, and a guard can fire in that computation. The end of this section lists
this as a residual.

For a premise `Red(a, w)` with `Stuck(w, n)`, the kernel's `whnf(a)` is not a literal: K's
reduction steps are kernel head steps, so `whnf(a)` and `w` have a common reduct, and every
reduct of `w` keeps its stuck head (or, for `Nat.succ`, its stuck argument). `red-delta-nat-left`
is therefore the kernel's `unfold_definition` after `reduce_nat` found a first argument that is
not a literal, and `red-delta-nat-right` after it found a literal first argument and a second
argument that is not one. The first argument is checked first because `reduce_nat` computes its
`whnf` before it looks at the second, and that computation could itself be refused. The
conclusion is the unfolding equation of the pinned definition, so soundness is that of
`red-delta`.

```
shape-const    Spine(e) = (head, args)    head = const(c, us)    NatOp(c, k, 0)
               not (1 ≤ k ≤ 14 and len(args) = 2)    not (k = 15 and len(args) = 1)
                                                                                ==>  Shape(e)
shape-other    Spine(e) = (head, args)    head a free variable, sort, pi, literal or String
               literal, or a lambda with len(args) = 0                          ==>  Shape(e)

normal-shape   Shape(e)    l ∈ {1, 2}                                           ==>  Normal(e, l) @r
normal-stuck   Stuck(e, n) @<r [0]    l ∈ {1, 2}                                ==>  Normal(e, l) @r
normal-partial-rec
               Spine(e) = (head, args)    head = const(c, us)    kind(c) = recursor    public(c)
               RecData(c) = (np, ni) @<r [0]    len(args) ≤ np + ni    l ∈ {1, 2}
                                                                                ==>  Normal(e, l) @r
normal-partial-quot
               Spine(e) = (head, args)    head = const(c, us)    l ∈ {1, 2}
               kind(c) = Quot.lift and len(args) ≤ 5, or kind(c) = Quot.ind and len(args) ≤ 4
                                                                                ==>  Normal(e, l) @r
normal-proj    Spine(e) = (head, args)    head = proj(s, i, x)    Normal(x, 1) @<r [0]
               Spine(x) = (x_head, _)    x_head neither a String literal nor a constructor
                                                                                ==>  Normal(e, 1) @r
```

`Shape(e)` is unranked: `e`'s head leaves it unchanged under `whnf_core` in both projection
modes, and `e` is not a primitive application, so `reduce_nat(e)` returns no result without
reading an argument. The test of shape uses only the constant's slot class and kind. It does
not take a ranked member fact and can inspect an expression in the staged private family.
A constant that is not an eliminator is not reduced by `whnf_core`, which
unfolds nothing. A free variable has no let value in K. A sort, pi or literal head, and a lambda
without arguments, are values of `whnf_core`. Any other head is a beta, zeta, projection,
recursor or quotient redex candidate and has no `Shape`.

`Normal(e, l)` says that the kernel's `whnf_core(e)` returns `e` without refusing, with
`cheap_proj = true` for `l = 1` and `cheap_proj = false` for `l = 2`. `whnf(e) = e` implies both
(`normal-stuck`). `inductive_reduce_rec` returns at once when the application stops before the
major premise, and `quot_reduce_rec` when it has at most `mk_pos` arguments (`normal-partial-*`).
With `cheap_proj = true`, `reduce_proj` puts the projected term through `whnf_core` and projects
only from a constructor application or a String literal (`normal-proj`, level 1 only).

```
nat-safe-red   Red(e, w) @<r [0]                                                ==>  NatSafe(e, w) @r
nat-safe-stuck e = app head w    Stuck(e, 0) @<r [0]                            ==>  NatSafe(e, w) @r
```

`NatSafe(e, w)` says that the kernel's `reduce_nat(e)` returns without refusing. Every
reduction of a primitive application starts with a rule of section 7.1, which checks the guards
of the evaluation, or with `red-delta-nat-*`, which certifies that `reduce_nat` returns no
result. No other reduction step applies: `red-app` needs a reduction of the partial application
and finally `red-delta` of the constant, which `NatOp(c, 0, 0)` excludes, and a constructor does
not unfold. A primitive application with no reduction is a stuck `Nat.succ` application, whose
`Stuck(e, 0)` certifies that `reduce_nat` returns no result. The witness `w` differs from `e` in
both cases; it lets a consumer omit the premise exactly when it is not needed.

**Modes.** `DefEq(a, b, m)` carries a mode. Every `DefEq` rule row has a Boolean field
`strict`. It provides `DefEq(a, b, 0)`, and also `DefEq(a, b, 1)` when `strict = 1`, and its own
`DefEq` premises ask for mode `strict`. A row that takes one of the free-variable exemptions
below must have `strict = 0`. So a mode-1 fact holds in eager mode, where lazy delta calls
`reduce_nat` regardless of free variables, and every fact holds outside it. Consumers:

- `check-app` asks for mode 1, which is valid for any argument. `check-app-open` asks for mode 0
  and proves that its argument is not `eagerReduce _ _`, the kernel's `is_eager_reduce` test:
  the argument is not an application of an application of the constant with the pinned
  `eagerReduce` address.
- `check-let`, the admission rules and `open-tele-snoc` ask for mode 0: the kernel makes these
  comparisons outside any eager scope.
- `red-iota-k`, `red-quot-lift`, `red-quot-ind` and `eta-fields-snoc` ask for mode 1, because
  `Red` and `EtaFields` facts carry no mode and can serve an eager comparison.
- A `DefEq` judgment crosses a batch boundary in mode 1: the export needs a mode-1 fact, and the
  import provides both modes.

A strict fact serves a consumer outside eager mode. Where eager mode evaluates a primitive
application with a free variable beside it, the kernel outside eager mode unfolds the
application instead. This assumes that nothing along that unfolding refuses where the
evaluation did not. The evaluations on that path have smaller operands.

```
defeq-app      as in section 8, and Shape(a), Shape(b)
defeq-app-ev   as defeq-app, without Shape, and for each subject s ∈ {a, b}:
               if s is a primitive application, NatSafe(s, s_safe) @<r [2 for a, 3 for b],
                 present exactly when s_safe ≠ s, required when (fvb(a) = fvb(b) = 0 or
                 strict = 1) unless both subjects are Nat.succ applications;
               otherwise Normal(s, 2) @<r [4 for a, 5 for b]                    ==>  DefEq(a, b, strict) @r
defeq-red      as in section 8, and Shape(b) when DefEq(a', b) is omitted (a' = b)
defeq-red-ev   as defeq-red, without Shape; when a' = b, either
               a proof b:  Normal(b, 1) @<r [4]    Infer(b, P) @<r [5]    Infer(P, S) @<r [6]
                           Red(S, sort l) @<r (optional) [7]    l the level node zero
               or  Red(b, b_full) @<r (optional) [8]  and
                 if b_full is a primitive application, NatSafe(b_full, b_safe) @<r [2], present
                   exactly when b_safe ≠ b_full, required unless b_full is a Nat.succ application
                   and a a positive literal, or strict = 0 and fvb(b_full) > 0;
                 otherwise Normal(b_full, 2) @<r [3]                              ==>  DefEq(a, b, strict) @r
defeq-delta-nat
               Apps(op, args) = a    op = const(c, lnil)    NatOp(c, k, _)    1 ≤ k ≤ 14    len(args) ≤ 2
               ConstValue(c) = v @<r [0]    ConstType(c) = (0, t) @<r [1]    LInstS(v, lnil) = v
               Apps(v, args) = a'    DefEq(a', b, strict) @<r (optional) [2]
               if len(args) = 2:  fvb(a) + fvb(b_full) > 0  and  strict = 0
               Red(b, b_full) @<r (optional) [5], and
                 if b_full is a primitive application, NatSafe(b_full, b_safe) @<r [3], required
                   when fvb(a) = fvb(b_full) = 0 or strict = 1;
                 otherwise Normal(b_full, 2) @<r [4]                              ==>  DefEq(a, b, strict) @r
red-iota       as in section 7.2, and a Nat.succ constructor (NatOp(k, 15, _)) only for a literal major
red-iota-succ  as red-iota, with NatOp(k, 15, _) and NatSafe(major_reduced, major_safe) @<r [2]
                                                                                ==>  Red(e, e') @r
```

Each comparison rule now states what the kernel has in hand when it compares:

- `defeq-app` and `defeq-app-ev` are the kernel's congruence: `is_def_eq_app`, or the
  same-head argument comparison of a lazy delta step. Both run after `whnf_core` left both
  terms unchanged. `Shape` gives that, and so does `Normal(s, 2)` with the second mode's
  `whnf_core`. A primitive application is unchanged by its head. Before the delta step
  `lazy_delta_reduction` calls `reduce_nat` on both terms when the pair is closed or in eager
  mode, unless `is_def_eq_offset` decides two `Nat.succ` applications. A primitive subject then
  needs `NatSafe`.
- `defeq-red` reduces `a` and compares the result with `b`. While the premise `DefEq(a', b)` is
  present, that derivation relates `b` itself. Where the derivation ends (`a' = b`), the kernel
  compares its reducts of `a` with its `whnf_core` of `b`. A one-sided delta step also tries
  `try_unfold_proj_app`, which takes `b` through the full `whnf_core`. So `defeq-red-ev`
  certifies `b_full`, the kernel's full `whnf_core(b)`. That is either a primitive application,
  which every lazy delta iteration with a closed pair passes to `reduce_nat` (offset: a positive
  literal against `Nat.succ`), or `Normal(b_full, 2)`. A free variable of `b_full` exempts the
  row outside eager mode: the kernel's term on that side stays `b_full` while it reduces `a`. A
  free variable of `a` exempts nothing. Lazy delta can drop it before it reaches `b_full`, and
  the kernel then evaluates `b_full` with both terms closed (`ordDropFvar` in
  `tests/lean/NatGuardOrder.lean`). A proof `b` is compared by `is_def_eq_proof_irrel`, which
  decides before lazy delta, so only the first `whnf_core` matters. K requires the level node `zero`, which suffices for Lean's normalized `is_prop` test.
- `defeq-delta-nat` unfolds a primitive at the head of `a` without evaluating it. That is the
  kernel's delta step: `reduce_nat(a)` returns nothing for fewer than two arguments, and is
  skipped for an open pair outside eager mode. Its other side is treated as in `defeq-red-ev`.
  `Red` gets no unguarded primitive unfolding, because `red-app` would lift it into a `whnf`
  context.
- `defeq-irrel` and `defeq-proj` need `Normal(·, 1)` of both subjects. `defeq-eta` (the
  non-lambda side), `defeq-struct` and `defeq-unit` need `Normal(·, 2)`.
  The first `whnf_core` pass uses cheap projections. The quick comparison decides pairs
  of lambdas or pairs of pis before proof irrelevance, so `defeq-irrel` excludes both.
  After proof irrelevance, lazy delta unfolds definitions and theorems at either head.
  The full `whnf_core` pass then restarts comparison if it changes either side. When the
  application comparison fails, eta compares one lambda with a non-lambda of pi type, and
  structure eta compares a term with a fully applied constructor of a nonrecursive structure.
  The unit-like test follows String expansion and compares types at a fieldless structure.
  In these three late rules K authenticates the relevant spines and excludes definition and
  theorem heads. A lambda in eta and the saturated constructor in structure eta meet this
  condition by shape. `defeq-string` reaches
  its other side through a reduction of the expansion. `defeq-lam`, `defeq-pi`, `defeq-sort` and
  `defeq-const` relate terms `whnf_core` leaves unchanged by their shape. `defeq-symm` inherits
  its premise.
- `red-iota-eta` requires `Stuck(eta_target, 1)`: `inductive_reduce_rec` puts the major in
  `whnf` and expands it by structure eta only when the result is not a constructor
  application (section 7.2).

Each other `DefEq` rule either reduces a side through `Red`, whose steps on a primitive
application are evaluations or `red-delta-nat-*`, or compares terms that the rules above certify.
The detection of a primitive application in `shape-const`, `defeq-*-ev`, `defeq-delta-nat` and
`red-iota` is deterministic: it reads the subject's function node, that node's function node, the
constant's level list and the slot's `NatOp` class, all through recorded store rows.

`inductive_reduce_rec` puts the major premise in `whnf`, whose `reduce_nat` evaluates a
`Nat.succ` application. It expands a literal major without evaluating, which `red-iota` keeps.

**What this guarantees.** In an accepted derivation, every comparison K makes without reducing a
side relates terms that the kernel's `whnf_core` leaves unchanged at that point. The full
`whnf_core` applies for congruence, eta, structure eta and the unit-like test, the cheap one for
proof irrelevance and projections, and the reduct `b_full` where a reduction ends at the other
side. Every primitive application that K evaluates, unfolds, compares, or reduces as a
`Nat.succ` major premise passes `reduce_nat` without a refusal wherever the kernel calls it there:
in `whnf` always, and in lazy delta for a closed pair or in eager mode. K unfolds a primitive only
where `reduce_nat` returns no result or lazy delta skips it. A mode-1 fact uses no free-variable
exemption, and an `eagerReduce` argument's type is compared only through mode-1 facts.

**What it does not guarantee.** Each case below lets K admit a declaration that Lean 4.36.0
refuses. The kernel's verdicts are in `tests/lean/NatGuardKernel.lean`, and the tests in
`crates/vlean-circuit/tests/kernel/tests/nat_guard_review.rs` show K admitting them.

- *The fixed search.* K's derivation need not follow the kernel's choices. These include the
  side that the reducibility hints unfold first (hints are not hashed), the arguments of two
  applications of one definition that lazy delta compares and then abandons, a structure eta or
  unit-like test that fails, the type comparison inside `is_def_eq_proof_irrel`, and the
  reductions that `infer_type` makes inside a comparison. A guard can fire in a computation K
  does not contain. Example: `revI`,
  `f (Nat.pow 2 4294967296) = f (Nat.pow 2 (Nat.succ 4294967295))` with `f := fun _ => 0`,
  which Lean refuses with `regular` hints and accepts with `abbrev` hints.
- *K-like recursors.* `to_cnstr_when_K` compares the major premise's type with the type of the
  constructor application before it puts the major in `whnf`. K certifies neither that
  comparison nor its failure, so `stuck-rec-opaque` claims `Stuck` for a K-like recursor whose
  major is stuck. Example: `ordEqRecBig`,
  `∀ h : Nat.pow 2 4294967296 = 0, Eq.rec 0 h = Eq.rec (0 + 0) h`; the kernel evaluates the
  power when it compares `0` with it.
- *Theorem unfolding.* K never unfolds a theorem (DESIGN §5.5), but the kernel's `whnf` does.
  `stuck-rec-opaque` claims `Stuck` for a recursor whose major premise reduces to a theorem
  application. Example: `ordThmMajor`, `Eq.rec 1 (T y h) = Eq.rec (0 + 1) (T y h)` for a theorem
  `T` whose body is a recursor application on `Nat.pow 2 4294967296`.
- *Argument comparison before the unit-like test.* In `verUnitApp`, Lean compares the arguments
  of the two applications before it can use the fieldless result type. K takes `defeq-unit`.
- *Let-bound variables.* In `verLet`, Lean compares a let variable with a copy of its value.
  K substitutes the value before checking the body.
- *Congruence and function heads.* In `verPrefix`, K relates the function parts by unfolding
  and then compares the applications. Lean unfolds the complete applications first.
  The verdicts and regression tests for these cases and the K-like recursor case are in
  `tests/lean/NatGuardVerifyKernel.lean` and `crates/vlean-circuit/tests/kernel/tests/nat_guard_verify.rs`.

**Completeness.** For `stuck-rec-one` and the proof case of `defeq-red-ev`, K requires
a literal zero sort level. Lean accepts any level that normalizes to zero, including
`imax 1 0`.

## 8. Definitional equality

```
defeq-symm     DefEq(b, a) @<r                                                 ==>  DefEq(a, b) @r
defeq-red      Red(a, a') @<r     DefEq(a', b) @<r (optional)                  ==>  DefEq(a, b) @r
defeq-app      a = app f x     b = app g y     DefEq(f, g) @<r (opt.)   DefEq(x, y) @<r (opt.)   ==>  DefEq(a, b) @r
defeq-lam      a = lam A s     b = lam A' t    DefEq(A, A') @<r (opt.)
               z = fvar(d, A)     d >= fvb(a), fvb(b)
               Inst(s, [z], 0) = s'     Inst(t, [z], 0) = t'     DefEq(s', t') @<r (opt.)   ==>  DefEq(a, b) @r
defeq-pi       likewise with pi
defeq-sort     a = sort u     b = sort v     LNorm(u) = n     LNorm(v) = n          ==>  DefEq(a, b) @r
defeq-const    a = const(c, us)   b = const(c, vs)   LvlEqA(us, vs) @<r
               us = vs if c is a definition or a theorem                     ==>  DefEq(a, b) @r
defeq-eta      a = lam A s     f is a non-lambda
               Spine(f) = (f_head, f_args)    f_head is neither a definition nor a theorem
               Infer(f, F) @<r     Red(F, P) @<r (opt.)     P = pi A' B
               DefEq(A, A') @<r (opt.)
               z = fvar(d, A)     d >= fvb(a), fvb(f)     y = app f z
               Inst(s, [z], 0) = s'     DefEq(s', y) @<r (opt.)                ==>  DefEq(a, f) @r
defeq-irrel    a and b are neither a pair of lambdas nor a pair of pis
               Infer(a, P) @<r     Infer(P, S) @<r     Red(S, sort l) @<r (opt.)
               zero(l)     Infer(b, Q) @<r     DefEq(P, Q) @<r (opt.)          ==>  DefEq(a, b) @r
```

`defeq-const` requires the same slot. There is no transitivity rule (section 8.7, decision 16);
equalities chain only through `defeq-red` and `defeq-symm`.

**Modes and the kernel's order.** In this section a `DefEq(a, b)` premise or conclusion of a rule
row stands for `DefEq(a, b, strict)` with the row's Boolean field `strict`. The row provides its
conclusion in mode 0, and also in mode 1 when `strict = 1` (section 7.4). Except in
`eta-fields-snoc`, which asks for mode 1, a `DefEq` premise of this section asks for the row's
own mode. The rules also require what the kernel's `is_def_eq_core` has computed before it
compares (section 7.4). `defeq-app` requires `Shape(a)` and `Shape(b)`. `defeq-red` requires
`Shape(b)` when it omits `DefEq(a', b)`. `defeq-irrel` and `defeq-proj` require `Normal(a, 1)` and
`Normal(b, 1)` as their last premises. `defeq-eta` requires `Normal(f, 2)`, and `defeq-struct` and
`defeq-unit` require `Normal(a, 2)` and `Normal(b, 2)`. `defeq-app-ev`, `defeq-red-ev` and
`defeq-delta-nat` (section 7.4) carry evaluation evidence instead.

**Conditional premises.** All are about sub-terms or reducts of the subjects, or types of them:
`defeq-lam` opens both bodies with one fresh `z` whose type `A` is a type if `a` is well-typed;
`defeq-eta` opens `a`'s body with `z : A` and compares it with `app f z`, which is well-typed in
the extended context because `A ≡ A'` and `f : pi A' B`; `defeq-irrel` uses only types of the
subjects and their sorts.

**Why `defeq-eta` has the premise `DefEq(A, A')`.** Without it, a function `f` of type `pi A' B`
with `A' ≢ A` could be equated with `lam A s` whenever `app f z` reduces to `s'` by steps that are
valid on the ill-typed term `app f z` (for example, `f` a constant that unfolds to `lam A' s`). The
two sides are well-typed with different types, so they are not equal. Lean's kernel compares the
domains in the same place: `try_eta_expansion` builds `lam A' (app f (bvar 0))` and compares
lambdas, which compares domains.

**Soundness.** `defeq-symm`: `symm`. `defeq-red`: `trans` with the `Red` step. `defeq-app`,
`defeq-lam`, `defeq-pi`: `appDF`, `lamDF`, `forallEDF` (with `defeqDF` and unique typing to align
the types). `defeq-sort`: `sortDF` with `≈` from equal normal forms (`normalize` preserves the value
under every assignment). `defeq-const`:
`constDF`. `defeq-eta`: `eta` after aligning `A` and `A'`. `defeq-irrel`: `proofIrrel`, since `P`
is a proposition (`S ≡ sort 0` because `zero(l)` gives `l ≈ 0`) and `a, b : P` (`Q ≡ P`). Section 7 records the
remaining injectivity obligations behind the unique-typing and conversion steps.

### Projections, structure eta, and unit-like types

`np = len(params)`; `zero(l)` is the level store's `normalizes_to_zero` attribute.

```
defeq-proj       a = proj(c, i, x)    b = proj(c, i, y)    DefEq(x, y) @<r (optional) [0]
                                                                                ==>  DefEq(a, b) @r

eta-fields-nil   fields = nil    exact ∈ {0, 1}                                 ==>  EtaFields(c, a, fields, exact) @r
eta-fields-snoc  fields = snoc(p, value)    proj = proj(c, len(p), a)    exact ∈ {0, 1}
                 EtaFields(c, a, p, exact) @<r [0]    exact = 1 implies proj = value
                 DefEq(proj, value) @<r (optional) [1]                          ==>  EtaFields(c, a, fields, exact) @r

defeq-struct
  Spine(a) = (a_head, a_args)    a_head is neither a definition nor a theorem
  Infer(a, A) @<r [0]    Infer(b, B) @<r [1]    DefEq(A, B) @<r (optional) [2]
  constructor application
    Spine(b) = (head, args)    head = const(k, _)    Concat(params, fields) = args
    CtorOf(k, c, 0)    IndData(c) = (np, 0, 1, 0) @<r [3]    CtorData(k) = (np, len(fields)) @<r [4]
  EtaFields(c, a, fields, 0) @<r                                     [5]
  ------------------------------------------------------------------------------
  DefEq(a, b) @r

eta-major
  Infer(a, A) @<r [0]    Red(A, family) @<r (optional) [1]
  Spine(family) = (family_head, params)    family_head = const(c, us)
  constructor application, as defeq-struct, with head = const(k, us) and premises [2], [3]
  EtaFields(c, a, fields, 1) @<r [4]    EtaData(family) @<r [5]
  ------------------------------------------------------------------------------
  EtaMajor(a, b) @r

eta-data         Infer(family, S) @<r [0]    Red(S, sort) @<r (optional) [1]
                 sort = sort l    zero(l) = 0                                   ==>  EtaData(family) @r

defeq-unit
  Spine(a) = (a_head, a_args)    Spine(b) = (b_head, b_args)
  neither head is a definition or theorem
  Infer(a, A) @<r [0]    Red(A, T) @<r (optional) [1]
  Spine(T) = (head, params)    head = const(c, levels)    len(levels) = u(c)
  CtorOf(k, c, 0)    IndData(c) = (np, 0, 1, 0) @<r [2]    CtorData(k) = (np, 0) @<r [3]
  Infer(b, B) @<r [4]    DefEq(T, B) @<r (optional) [5]
  ------------------------------------------------------------------------------
  DefEq(a, b) @r
```

The `eta-data` test uses the same completeness lemma as section 6.2 at the original
parameter count. Its negative flag can change upon specialization.

`EtaFields(c, a, fields, exact)` says that entry `n` of `fields` equals `proj(c, n, a)`:
definitionally when `exact = 0`, as the same identifier when `exact = 1`. In `eta-major`, the
constructor's universe array `us` is the family's, and the family is the structure applied to
exactly its parameters, so `b` is the kernel's `expand_eta_struct` of `a`; `EtaData` excludes a
proposition, as `to_cnstr_when_structure` does. `IndData(c) = (np, 0, 1, 0)` says that `c` has no
indices, one constructor, and is not recursive (the kernel's `is_non_rec_structure`).

**Soundness.** `defeq-proj` is congruence for projections (the kernel's `lazy_delta_proj_reduction`
compares targets; the projection's typing fixes the owner). `defeq-struct` is the kernel's
`try_eta_struct_core`: `b` is the constructor applied to `np + nf` arguments, the types of `a` and
`b` are definitionally equal, and every field of `b` equals the corresponding projection of `a`;
structure eta then gives `a ≡ k params (proj 0 a) … ≡ b`. `defeq-unit` is the kernel's
`is_def_eq_unit_like`: the type of `a` reduces to a unit-like structure applied to its parameters
(one constructor without fields), and `b` has the same type, so both equal `k params` by
structure eta with zero fields. `eta-major` gives `a ≡ b` by structure eta, and `b` is a
constructor application, so `red-iota-eta` may compute with it.

### String literal expansion

```
string-list-nil    i=length(s), xs=List.nil.{0} Char             ==> StringList(s,i,xs)
string-list-cons   scalar(s,i)=d, StringList(s,i+1,tail),
                   xs=List.cons.{0} Char (Char.ofNat (nat d)) tail ==> StringList(s,i,xs)
string-expand      Check(s,T), StringList(s,0,list),
                   expanded=String.ofList list                   ==> StringExpansion(s,expanded)
```

For a literal s of length n in Unicode scalar values, StringList(s,i,xs)
identifies the list representing its suffix from i. At i=n the list is
exactly `List.nil.{0} Char`. The cons case opens `List.cons.{0} Char
(Char.ofNat d) tail`, requires StringList(s,i+1,tail) at a smaller
rank and looks up scalar(s,i) in the authenticated literal store.
The Nat literal d has no digits for zero and exactly one digit equal to the
scalar otherwise. The heads of Char, Char.ofNat and String.ofList have empty
universe lists. Each constructor or function used here has the fixed Init
address and supplies its type at a strictly smaller rank. Thus induction
on the certificate rank and the authenticated position fixes the entire list,
including repeated scalars and the empty list.

`string-expand` checks the literal's type at a lower rank and wraps
StringList(s,0,list) in exactly `String.ofList list`. It provides only
StringExpansion(s,expanded). Three rules consume that judgment.
`defeq-string` requires its right side to apply a lower-ranked, address-pinned String.ofList
head to one argument and checks optional lower-ranked reduction of the
expansion and equality to the right side. Symmetry permits either
orientation. Both major-premise rules certify any reduction to the
literal and from its expansion to the constructor. `red-proj-string`
then applies the ordinary projection premises, and `red-iota-string`
the ordinary iota premises. Each conclusion follows by substituting the
kernel's literal representation at the corresponding operation.

```
defeq-string
  StringExpansion(a, expanded) @<r [0]
  b = app(const(c, lnil), argument)    Address(c) = address(String.ofList)
  ConstType(c, 0, type(c)) @<r [3]
  Red(expanded, normalized) @<r (optional) [1]
  DefEq(normalized, b) @<r (optional) [2]                     ==> DefEq(a, b) @r

red-proj-string
  as red-proj, replacing its Red(x, major) with
    Red(x, s) @<r (optional) [0]    StringExpansion(s, expanded) @<r [2]
    Red(expanded, major) @<r (optional) [3]                    ==> Red(e, e') @r

red-iota-string
  as red-iota, replacing its Red(major, major_reduced) with
    Red(major, s) @<r (optional) [1]    StringExpansion(s, expanded) @<r [2]
    Red(expanded, major_reduced) @<r (optional) [3]            ==> Red(e, e') @r
```

## 9. Admission

```
admission-span   0 < first < last < 2^rank_bits                                 ==>  AdmissionSpan(owner, first, last)
```

`AdmissionSpan(owner, first, last)` reserves the rank interval `[first, last]` for an inductive
admission (sections 9.1 to 9.3). It is unranked and produces no
constant or admission fact. Besides these staged intervals, every rank `q` of an `adm-axiom`,
`adm-def`, `adm-thm`, `adm-opaque` or section 9.4 quotient admission row is a
point interval `[q, q]` (the circuit's row `AdmissionSpan(0, q, q)` with owner `0`, which those
rows look up). Global condition: all intervals of a batch, staged and point, are strictly
disjoint (the reference checker sorts them; the circuit's span table is sorted with
`last < next first`). A point interval can serve several independent admissions at the same
rank, because no premise can use a fact of that rank. Every staged row requires its own span,
so nothing else is admitted inside the interval.

An admission row for slot `c` with `Slot(c, kind, u, t, v)` has an admission rank `q`; all its
judgment premises have rank below `q`; it provides its constant facts at rank `q`, and
`Admitted(c, kind)` with the axiom-set identifier of the declaration.

```
adm-axiom      Slot(c, axiom, u, t, _)     lbr(t) = 0   fvb(t) = 0   lpb(t) <= u
               Check(t, S) @<q     Red(S, sort l) @<q (opt.)
               ------------------------------------------------------------
               ConstType(c) = (u, t) @q        Admitted(c) @q      ax = ax(t) ∪ {c}

adm-def        Slot(c, definition, u, t, v)   t as for axioms   lbr(v) = 0   fvb(v) = 0   lpb(v) <= u
               Check(t, S) @<q     Red(S, sort l) @<q (opt.)
               Check(v, V) @<q     DefEq(V, t) @<q (opt.)
               ------------------------------------------------------------
               ConstType(c) = (u, t) @q    ConstValue(c) = v @q    Admitted(c) @q    ax = ax(t) ∪ ax(v)

adm-thm        as adm-def with kind theorem, plus  zero(l);  provides no ConstValue
adm-opaque     as adm-def with kind opaque;  provides no ConstValue
```

The value's `Check` cannot use `ConstType(c)`: that fact has rank `q`, and the premise has rank
below `q`. So no declaration is used in its own admission (section 8.3).

`adm-thm` accepts a type whose sort is `sort l` with `l` equivalent to zero; Lean's `is_prop`
also tests the sort level up to normalization.

**Soundness.** By induction on admission rank: when the row is valid, `t` is a closed type with
declared universe parameters (`IsType ... [] t`, which is `VConstant.WF`), the value has type `t`
(`VDefEq.WF` for the unfolding equation of a definition), and a theorem's type is a proposition.
These are the conditions under which lean4lean's environment extension is well-formed.

**Inductive members.** The rules of sections 9.1 to 9.3 admit blocks of inductive types, their
constructors, and their recursors (slot kinds `inductive`, `constructor`, `recursor`, which carry
no value). "Publishes `m` with info `I` as `(ρ, i, j)` under `root` with axiom set `ax`" abbreviates:
`m`'s slot has rank `q` and no value; `ax(m) ≡ ax` (equal axiom-set digests);
`Address(m) = hash(ADDR_MEMBER [ρ, i, j]; BLOCK_INTERFACE(root, interfaces))` for public members,
the slot's address and an `Address` fact; the row provides `ConstType(m) = (u(m), type(m)) @q`, `Admitted(m) @q`, and the export core
`hash(CORE; Address(m), I, digest(ax))`. Roles are `0` inductive, `1` constructor, `2` recursor
(`docs/hashing.md` section 5.2). Every member type is closed with `lpb <= u(m)` by the slot
checks. The constant facts of a member are `IndData(c) = (np, ni, nctors, is_rec)`,
`CtorData(k) = (np, nfields)`, `RecData(r) = (np + nmotives + nminors, ni)`, `RecK(r, np)` (only
for a K recursor), and the rule items `RecItem(r, j, rule)` (section 7.2).

Public inductive admissions have distinct ranks. Each rank opens one ordered interface
commitment, and each public member emits
its coordinates, slot and exact info fields to the interface table. Each recursor rule also
emits its constructor slot, field count, and right-hand-side expression. The interface tables
re-hash these terms using local positions for slots of this admission rank and ordinary addresses
for other slots. The group fold consumes each member once and checks the commitment supplied by
the certificate's `inductive-interfaces` row. Private families use the structural root during
nested compilation.

### 9.1 A constructor-free block

```
adm-empty
  slots
    kind(c) = inductive    type(c) = sort l    kind(r) = recursor    u(r) = u(c) + 1
    name(r) = name(c).rec
  recursor type
    type(r) = pi motive result    motive = pi I (sort (param 0))    I = const(c, us)
    len(us) = u(c)    LevelParams(us, 1)
    result = pi I (app (bvar 1) (bvar 0))         (the same node I as the motive's domain)
    rec_S = sort _    Check(type(r), rec_S) @<q [0]
  publication, with root = hash(ADDR_BLOCK [u(c), 0, 1]; hash(IND_SPEC [0]; name(c), H(type(c))))
    AdmissionSpan(nil, first, q)    NestedStageSlot(nil, c, first, q)    NestedStageSlot(nil, r, first, q)
    publishes c with INFO_IND [u(c), 0, 0, 0, 0]; name(c), H(type(c)) as (0, 0, 0) under root, axiom set ∅
    publishes r with INFO_REC [u(r), 0, 0, 1, 0, 0, 0]; name(r), H(type(r)) as (2, 0, 0) under root, axiom set ∅
  ------------------------------------------------------------------------------
  IndData(c) = (0, 0, 0, 0) @q        RecData(r) = (1, 0) @q
```

`adm-empty` admits one inductive `c` with no term parameters, indices, or constructors, and its
recursor `r : (motive : I → Sort (param 0)) → (major : I) → motive major`, where `I` is `c` at the
original universe parameters shifted by one. `name(c).rec` appends the string component `rec`.
The type `sort l` is well formed by the sort rule because the slot checks bound its universe
parameters. The extra universe of the recursor is allowed because Lean permits large elimination
for an inductive with zero constructors at every result sort (`elim_only_at_universe_zero`);
there are no computation rules and no K-like reduction. The block address uses only the
inductive's name and sort, so the recursor type, which refers to `c` by its address, cannot make
the hash cyclic. Either, both, or neither member may appear in the batch export tree.

### 9.2 Direct constructors in a singleton block

`adm-direct` (positive result sort) and `adm-direct-prop` (proposition) admit one sort-valued
inductive `c` with zero parameters and indices, at least one constructor, and its recursor `r`.
Write `n = len(ctors)`, `prop = 0` for `adm-direct` and `1` for `adm-direct-prop`, and, for
`j < n`, `C_j = Get(ctors, j)` and `rhs_j = Get(rules, j)`.

```
ctor-field
  kind(c) = inductive    type(c) = sort l_i    LPos(l_i)
  lbr(A) = 0    fvb(A) = 0    lpb(A) <= u(c)    ax(A) ≡ ∅
  self = const(c, _)    block = snoc(_, self)    len(block) = 1    Occurs(A, block) = 0
  Annotation(A) = A    sort_a = sort l_a
  Check(A, S) @<r [0]    Red(S, sort_a) @<r (optional) [1]    LvlLeq(l_a, 0, l_i, 0) @<r [2]
  ------------------------------------------------------------------------------
  CtorField(c, k, A) @r

adm-direct, adm-direct-prop
  interface
    kind(c) = inductive    type(c) = sort l    LPos(l) if prop = 0, LZero(l) if prop = 1
    kind(r) = recursor    name(r) = name(c).rec
    n = len(ctors) = len(rules) > 0
    large = 1 if prop = 0;  large = [n = 1] if prop = 1
    u(r) = u(c) + large
    len(levels) = u(c)    LevelParams(levels, 0)
    rec = const(r, rec_levels)    len(rec_levels) = u(r)    LevelParams(rec_levels, 0)
  motive
    type(r) = pi motive rest_0    motive = pi I (sort m)    I = const(c, shifted)
    len(shifted) = u(c)    LevelParams(shifted, large)    m = param 0 if large, zero otherwise
  constructor j, for every j < n
    C_j = const(k_j, shifted)    Get(ctors, j) = C_j    kind(k_j) = constructor    u(k_j) = u(c)
    the names of c, r, k_0, …, k_(n-1) are pairwise distinct
    type(k_j) has one of three forms, with Self = const(c, levels):
      nullary     type(k_j) = Self
      recursive   type(k_j) = pi D B    D = B = Self               (one node)
      field       type(k_j) = pi A B    B = Self    A != B    prop = 0
                  CtorField(c, k_j, A) @<first    LInst(A, shifted) = A'
    minor and rest: rest_j = pi minor_j rest_(j+1), and LamPrefix(type(r), rhs_j, n + 1) = body_j,
    with minor_j and body_j as in the table below; for a recursive constructor the call is
      BvarApp(call, rec, 0, n + 2)
    DirectRuleCheck(rec, C_j, rhs_j, n, nfields_j) @q    NestedStageSlot(ctors, k_j, first, q)
  major
    rest_n = pi I (app (bvar (n + 1)) (bvar 0))                    (the motive's node I)
  publication, see below
  ------------------------------------------------------------------------------
  IndData(c) = (0, 0, n, is_rec) @q    RecData(r) = (n + 1, 0) @q    CtorData(k_j) = (0, nfields_j) @q
  RecK(r, 0) @q if K    RecItem(r, j, rule_j)
```

| Form of `type(k_j)` | `minor_j` | `body_j` |
|---|---|---|
| nullary | `app (bvar j) C_j` | `bvar (n - 1 - j)` |
| recursive | `pi I (pi (app (bvar (j+1)) (bvar 0)) (app (bvar (j+2)) (app C_j (bvar 1))))` | `lam I (app (app (bvar (n-j)) (bvar 0)) call)` |
| field | `pi A' (app (bvar (j+1)) (app C_j (bvar 0)))` | `lam A' (app (bvar (n-j)) (bvar 0))` |

In the recursive row, `I` is the motive's node (the minor's field domain and the body's lambda
domain are that identifier); in the field row, `A'` is the shifted field type. `call` is
`rec (bvar (n+1)) … (bvar 0)`: the recursor at the identity universe array applied to the motive,
the `n` minors, and the field.

Publication. With `nfields_j = 0` for a nullary constructor and `1` otherwise,
`is_rec = 1` if some constructor is recursive, `K = prop ∧ n = 1 ∧ k_0 nullary`,
`Hself = hash(EXPR_SELF [0]; LADigest(levels))`, and `R_j` equal to `Hself`,
`hash(EXPR_PI; Hself, Hself)`, or `hash(EXPR_PI; H(A), Hself)` for the three forms:

```
  root = hash(ADDR_BLOCK [u(c), 0, 1]; hash(IND_SPEC [n]; name(c), H(type(c)), name(k_0), R_0, …, name(k_(n-1)), R_(n-1)))
  rule_j = hash(REC_RULE [nfields_j]; Address(k_j), H(rhs_j))
  AdmissionSpan(ctors, first, q)    rec_S = sort _    Check(type(r), rec_S) @<q [0]
  NestedStageSlot(ctors, c, first, q)    NestedStageSlot(ctors, r, first, q)
  publishes c   with INFO_IND [u(c), 0, 0, n, is_rec]; name(c), H(type(c))                     as (0, 0, 0)
  publishes k_j with INFO_CTOR [u(c), 0, nfields_j]; name(k_j), H(type(k_j))                     as (1, 0, j)
  publishes r   with INFO_REC [u(r), 0, 0, 1, n, K, n]; name(r), H(type(r)), rule_0, …, rule_(n-1)   as (2, 0, 0)
  all under root, with axiom set ∅
```

`R_j` is the block-relative digest of `type(k_j)` (section 3.7): the identity instance of `c`
hashes as `EXPR_SELF [0]`, and the field type `A` has no occurrence of `c` (`ctor-field`), so
its normal and block-relative digests agree. The block address depends only on names and
block-relative types, not on member addresses, so it is computed before the rule digests that
use `Address(k_j)`.

The constructor group is checked for every `j` in order, by internal circuit rows (`direct-start`
and one row per constructor; not certificate rows) whose spec and rule chains are streamed as in
section 3.9. The name table `direct-ctor-name` is strictly ordered by inductive slot and name
digest, which makes the constructor names distinct; each step also requires
`name(k_j) ≠ name(c)` and `name(k_j) ≠ name(r)`.

`ctor-field(c, k, A)` proves that a nonrecursive field type is closed under the inductive's
universes, has an empty axiom set, does not mention `c` (the occurrence check uses a singleton
array of a constant of `c`), and lives in a sort below the positive result sort. Its row does not
read `k`; the constructor step consumes the fact for its own `(c, k_j, A)` at a rank below `q`.

**Soundness.** The three constructor shapes are well formed and strictly positive at the
identity universe array, and a direct recursive field `I` fits the inductive's own universe. The
recursor type, minors, and computation rules are Lean's construction (`mk_rec_infos`,
`declare_recursors`, `mk_rec_rules` in `inductive.cpp`) specialised to these shapes: one motive,
one minor per constructor in declared order, the induction hypothesis `motive x` for the
recursive field, and the rule `fun motive minors x => minor_j x (rec motive minors x)`. A
positive-sort block eliminates into any universe; a proposition with one constructor also does,
because its only field, if any, is recursive and so a proof; a proposition with several
constructors eliminates only into `Prop`, with the unshifted levels and a motive into `Sort 0`
(the kernel's `elim_only_at_universe_zero`). K is set exactly for a proposition with one nullary
constructor (`init_K_target`). The block and every member have an empty axiom set.

**Generated recursor checks.** The kernel's `check_recursors` (`inductive.cpp`) runs after
every member of the block is declared, so its environment holds the types, constructors and
recursors of the block. It checks (1) each recursor type with the type checker, and (2) for
each constructor, that the inferred type of the recursor applied to the parameters, motives,
minors, the constructor's result indices and the constructor applied to its parameters and
fields is definitionally equal to the inferred type of the weak-head reduct of that
application. K requires both before publication, on every inductive admission path. Every
admission of an inductive block therefore reserves an interval `[first, q]`; a direct block
uses its constructor array as owner, and `adm-empty` the empty array. The `ctor-field` facts a
direct block consumes have rank below `first`. The publication rows authorize
`nested-stage` rows (section 9.3) for their exact members, which provide each member's
constant type at a rank strictly between `first` and `q`. The recursor type check and the
computation checks consume these provisional types.

```
recursor-rule
  rec = const(r, ls)    Apps(rec, prefix) = rec_applied    Apps(rec_applied, indices) = at_indices
  lhs = app at_indices major
  LInstS(rhs, ls) = rhs_shifted    LamTail(rhs_shifted, len(binders)) = rhs_tail
  ArrayReverse(binders) = reversed    Inst(rhs_tail, reversed, 0) = reduct
  Infer(lhs, expected) @<r [0]    Infer(reduct, actual) @<r [1]
  DefEq(actual, expected, 0) @<r (optional) [2]
  ------------------------------------------------------------------------------
  RecursorRuleCheck(rec, prefix, indices, major, binders, rhs) @r

recursor-direct-rule
  len(indices) = 0    len(prefix) = count + 1    len(fields) = nfields
  Concat(prefix, fields) = binders    LocalsAfter(binders, 0)    CloseLam(rhs_open, binders) = rhs
  Apps(entry, fields) = major
  RecursorRuleCheck(rec, prefix, indices, major, binders, rhs) @r
  ------------------------------------------------------------------------------
  DirectRuleCheck(rec, entry, rhs, count, nfields) @r
```

`recursor-rule` is the kernel's check (2) for one rule. The application `lhs` is the kernel's
`mk_app(rec_pre, it_indices, intro_app)`, at the recursor's own universe parameters. The reduct
is the iota step `inductive_reduce_rec` takes followed by the beta steps of `whnf_core`: `rhs` is
instantiated at the recursor constant's universes as `instantiate_lparams` does, and its lambda
prefix is instantiated with the same locals in reverse binder order. The result is the minor
local applied to the fields and recursive calls, so `whnf` stops there. Both `Infer` premises are
infer-only, as the kernel's two `infer` calls are. Its facts carry the rank of the publication
that consumes them and are not judgments. `recursor-direct-rule` opens a direct rule over fresh
locals whose types are its lambda domains: by `LamPrefix`, the recursor type's motive and minor
domains, followed by the shifted field domain. A direct block has no parameters or indices.
Each family constructor requires `recursor-rule` for its rule, prefix, result indices and
constructor application (section 9.3). Neither rule reads a provisional reduction fact.

### 9.3 Staged inductive blocks

A staged admission admits a mutual block of `m` inductive types with shared parameters, their
constructors, and one recursor per type, over a reserved rank interval `[first, q]`
(`AdmissionSpan(block, first, q)`). `block` is the ordered array of the types, each entry a
constant with the empty universe array, so the owner is the same in every universe scope. The
types are formed at `first` (`adm-family-type`). The seal fixes a rank `ready` with
`first <= ready < q`. Every premise of the inductive telescope and constructor checks of
`adm-family` and `family-ctor` (`[0]` to `[1]` and `[0]` to `[4]`) has rank at most `ready`,
so those checks see only earlier admissions and the provisional types, as the kernel's
`check_inductive_types` and `check_constructors` see only the types. Each `adm-family` and
`family-ctor` row provides `NestedStageSlot(block, s, ready, q)` for its recursor or
constructor `s`, so the provisional facts of constructors and recursors are provided only at
ranks strictly between `ready` and `q` (later rows may also consume them; they carry the type
that the publication at `q` checks). Against them, each `adm-family` requires `Check(type(r), rec_S)` `[2]` and each
`family-ctor` requires the `recursor-rule` of its rule at `q` (section 9.2, generated
recursor checks). The private family of a nested translation is admitted by the same rows, so
the checks also cover the recursors of the auxiliary block, which the kernel checks in its
auxiliary environment. The restored public block is checked again at the nested seal.

Notation: `np = len(params)`, `ni = len(indices)`; `zero(l)` and `positive(l)` are the level
store's `normalizes_to_zero` and `is_not_zero` attributes (section 2.1), which the prover cannot
choose. `K = (block, rec_entries, params, shifted, prefix, motives)` is the key of the
recursive-field fold.

#### Type formation and telescopes

```
adm-family-type
  kind(c) = inductive    rank(c) = last    Get(block, i) = entry    entry = const(c, lnil)
  AdmissionSpan(block, r, last)    BlockDone(block, r, last, kind) for kind family or nested
  Occurs(t, block) = 0    with t = type(c)
  sort is a sort node    Check(t, S) @<r [0]    Red(S, sort) @<r (optional) [1]
  ------------------------------------------------------------------------------
  FamilyType(block, c, last) @r        ConstType(c) = (u(c), t) @r

open-tele-nil
  xs = nil    domains = nil    raw ∈ {0, 1}    lbr(t) = 0
  ------------------------------------------------------------------------------
  OpenTele(t, block, params, raw, index_start, xs, domains, t) @r

open-tele-snoc
  OpenTele(t, block, params, raw, index_start, p, previous_domains, cursor) @<r   [0]
  pi = pi A body    raw = 1 implies cursor = pi
  Red(cursor, pi) @<r (optional)                                     [1]
  Annotation(A) = stripped    domains = snoc(previous_domains, A)
  shared = [len(p) < len(params)]
    shared = 1:  Get(params, len(p)) = x    Occurs(A, block) = 0
    shared = 0:  X = stripped
  DefEq(A, X) @<r (optional)                                         [2]
  A ≠ X: X_sort is a sort node    Check(X, X_type) @<r [3]    Red(X_type, X_sort) @<r (optional) [4]
  index_domain = [index_start ≠ 0 and len(p) + 1 ≥ index_start]
  index_domain = 1: A_sort is a sort node    Check(A, A_type) @<r [5]    Red(A_type, A_sort) @<r (optional) [6]
  x = fvar(d, X)    d >= fvb(t)    d >= fvb(pi)    d >= fvb(p)
  nil = nil    args = snoc(nil, x)    xs = snoc(p, x)    Inst(body, args, 0) = result
  lbr(t) = 0    lbr(result) = 0
  ------------------------------------------------------------------------------
  OpenTele(t, block, params, raw, index_start, xs, domains, result) @r
```

`adm-family-type` checks formation of type `i` before the interval's first rank `r = first`
and provides the provisional `ConstType` there. It requires the completion `BlockDone` of the
same interval, by a family seal or a nested seal, so the provisional fact cannot survive a missing
or invalid block. The type mentions no type of the block (the kernel checks the types before it
declares them).

`OpenTele` opens a prefix of Pi binders: `xs` are the opened locals, `domains` the original binder
domains in order, and the last argument the instantiated body. In raw mode (`raw = 1`) every
binder is syntactic; otherwise a head reduction may expose it, as the kernel's `whnf` before each
binder of an inductive type or a recursive field. The local of an entry covered by `params` is the
shared parameter local at that position, whose carried type may differ from the domain up to
definitional equality (the kernel's `is_def_eq(binding_domain(type), get_param_type(i))`), and
whose domain must be block-free. Any other local is fresh and carries the domain with Lean's
binder annotations stripped (the kernel's `mk_local_decl_for`, `consume_type_annotations`).
The carried annotation is checked as a type when it differs from the original domain.
Only the former opening sets `index_start` to the actual parameter count plus one, including
when no parameters are shared. It also checks each original index domain as a type.
The shape of the final cursor and any remaining domain checks are obligations of the caller.

#### Constructor fields

```
family-fields-nil
  fields = nil    domains = nil
  ------------------------------------------------------------------------------
  FamilyFields(block, fields, domains, result_indices, l) = 1 @r

family-fields-snoc
  fields = snoc(p, x)    kind(x) = fvar    domains = snoc(previous_domains, A)
  FamilyFields(block, p, previous_domains, result_indices, l) = prefix_erasable @<r   [0]
  sort = sort field_level    Check(A, S) @<r [1]    Red(S, sort) @<r (optional) [2]
  LvlLeq(field_level, 0, l, 0) @<r                                   [3]
  Contains(result_indices, x) = visible
  erasable = prefix_erasable ∧ (zero(field_level) ∨ visible = 1)
  ------------------------------------------------------------------------------
  FamilyFields(block, fields, domains, result_indices, l) = erasable @r

family-fields-prop
  as family-fields-snoc with premises [0] to [2], and LZero(l) instead of the LvlLeq premise
```

`FamilyFields` checks that every field domain is a type whose sort fits the result universe `l`,
unless `l` normalizes to zero (the kernel's `check_constructors`: `is_geq(m_result_level,
sort_level(s)) || normalizes_to_zero(m_result_level)`; `LvlLeq` is the kernel's `is_geq`,
section 5). `erasable` records the kernel's single-constructor elimination
criterion (`elim_only_at_universe_zero`): every field is a proof or occurs literally among the
result indices.

#### Recursive fields

```
family-hyps-nil
  fields = nil    domains = nil    hyps = nil    calls = nil    recursive_fields = nil
  ------------------------------------------------------------------------------
  FamilyHyps(K, min_depth, fields, domains, hyps, calls, recursive_fields) = 0 @r

family-hyps-plain
  fields = snoc(previous_fields, x)    kind(x) = fvar    domains = snoc(previous_domains, domain)
  FamilyHyps(K, min_depth, previous_fields, previous_domains, hyps, calls, recursive_fields) = prior_rec @<r   [0]
  Occurs(domain, block) = 0    LocalsArrayAbsent(recursive_fields, [domain])
  ------------------------------------------------------------------------------
  FamilyHyps(K, min_depth, fields, domains, hyps, calls, recursive_fields) = prior_rec @r

family-hyps-erased
  fields = snoc(previous_fields, x)    kind(x) = fvar    domains = snoc(previous_domains, domain)
  FamilyHyps(K, min_depth, previous_fields, previous_domains, hyps, calls, recursive_fields) = prior_rec @<r   [0]
  recursive field view, premises [1], [2]
  Occurs(terminal, block) = 0
  LocalsArrayAbsent(recursive_fields, argument_domains)    LocalsArrayAbsent(recursive_fields, [terminal])
  ------------------------------------------------------------------------------
  FamilyHyps(K, min_depth, fields, domains, hyps, calls, recursive_fields) = 1 @r

family-hyps-rec
  fields = snoc(previous_fields, x)    kind(x) = fvar    domains = snoc(previous_domains, domain)
  hyps = snoc(previous_hyps, h)    calls = snoc(previous_calls, recur_call)
  recursive_fields = snoc(previous_recursive_fields, x)
  FamilyHyps(K, min_depth, previous_fields, previous_domains, previous_hyps, previous_calls,
             previous_recursive_fields) = prior_rec @<r              [0]
  LocalsArrayAbsent(previous_recursive_fields, argument_domains)
  LocalsArrayAbsent(previous_recursive_fields, [terminal])
  recursive field view, premises [1], [2]
  target
    FamilyTarget(K, target, ind_const, motive, rec_applied, nidx)    ind_const = const(_, levels)
    Concat(params, recursive_indices) = full_recursive_indices
    Apps(ind_const, full_recursive_indices) = terminal
    IndApp(terminal, block, target, levels, params, nidx)
  induction hypothesis
    Apps(x, args) = argument    Apps(motive, recursive_indices) = motive_at_ix
    hyp_body = app motive_at_ix argument    ClosePi(hyp_body, args) = hyp_ty    h = fvar(_, hyp_ty)
  recursive call
    Apps(rec_applied, recursive_indices) = rec_at_ix    call_body = app rec_at_ix argument
    CloseLam(call_body, args) = recur_call
  ------------------------------------------------------------------------------
  FamilyHyps(K, min_depth, fields, domains, hyps, calls, recursive_fields) = 1 @r

recursive field view (family-hyps-erased, family-hyps-rec)
  Occurs(domain, block) = 1    Uniform(domain, block, params, shifted)
  nil = nil    OpenTele(domain, block, nil, 0, 0, args, argument_domains, cursor) @<r   [1]
  Red(cursor, terminal) @<r (optional)                               [2]
  LocalsAfter(args, min_depth)    ArrayOccurs(argument_domains, block) = 0
```

`FamilyTarget(K, target, ind_const, motive, rec_applied, nidx)` is an unranked fact provided by the
`adm-family` row of member `target` (below): its inductive constant at the shared universe array,
its motive local, its recursor applied to the shared prefix, and its index count.

`FamilyHyps` folds the fields of one constructor in order. A field without block occurrence is
nonrecursive and contributes nothing. Any other field must satisfy `Uniform` on its original
syntax and, opened with head reductions, end in a terminal that is either block-free (the
occurrence was erased by reduction: no hypothesis, but the field still counts as recursive) or
the application `IndApp` of a block member to the shared parameters and block-free indices, with
block-free argument domains throughout. This is the kernel's strict positivity check
`check_positivity` (whnf, no occurrence in a Pi domain, `is_valid_ind_app` at the end), and
the recursive flag is the kernel's syntactic `is_rec`. For a recursive field
`x : Π args, I_target params is`, the induction hypothesis is
`h : Π args, motive_target is (x args)` and the matching recursor call is
`λ args, rec_target params motives minors is (x args)` (the kernel's `mk_rec_infos` and
`mk_rec_rules`). The hypothesis and call reuse the same opened locals and indices, and the call
uses the full recursor universe array.

The fold also carries the recursive locals so far. The absence checks inspect a later plain
domain as written and a later erased or recursive field through its opened argument domains
and reduced terminal. Closing the walked function does not remove any earlier field level,
since its argument levels lie above all field levels. Erased fields are checked but add no
recursive local. `LocalAbsent(d, e)` checks for occurrences of free-variable level `d` among
syntax children, not in carried free-variable annotations, and may stop at `fvb(e) ≤ d`.
`LocalArrayAbsent` and `LocalsArrayAbsent` lift this check to term and recursive-local arrays.
Lookups with no recursive locals or no subject terms are vacuous.

#### Members and constructors

```
adm-family
  block context
    the fields rec_entries, params, shifted, prefix, motives, minors, l, large, first, ready, ax
      equal those of the adm-family-block row completing (block, q)     (a family seal only)
    FamilyType(block, c, q) @first    the ranks of premises [0] and [1] are at most ready
  member i
    Get(block, i) = ind_entry = const(c, lnil)    Get(rec_entries, i) = rec_entry = const(r, lnil)
    Get(motives, i) = motive
    kind(c) = inductive    kind(r) = recursor    large ∈ {0, 1}    u(r) = u(c) + large
    name(r) = name(c).rec
  type telescope
    len(shifted) = u(c)    LevelParams(shifted, large)    LInst(type(c), shifted) = t_shifted
    ind_const = const(c, shifted)
    Concat(params, indices) = full_indices    LocalsAfter(full_indices, 0)
    shared_params = nil if i = 0, shared_params = params if i > 0
    OpenTele(t_shifted, block, shared_params, 0, np + 1, full_indices, domains, terminal) @<q   [0]
    result_sort = sort result_level    Red(terminal, result_sort) @<q (optional)          [1]
    LNorm(result_level) = n    LNorm(l) = n    (both omitted when result_level = l)
  constructors
    n = len(ctors) = len(rhses)    offset is the member's first minor (adm-family-block)
    has_k = [zero(l) ∧ len(block) = 1 ∧ n = 1 ∧ constructor 0 has no fields]
  recursor type
    rec_const = const(r, rec_levels)    len(rec_levels) = u(r)    LevelParams(rec_levels, 0)
    motive = fvar(md, motive_ty)    fvb(params) <= md
    major = fvar(ad, major_type)    fvb(prefix) <= ad    fvb(full_indices) <= ad
    LocalsAfter(indices, fvb(prefix))    Apps(ind_const, full_indices) = major_type
    motive_sort = sort m    m = param 0 if large = 1, m = zero if large = 0
    motive_tail = pi major_type motive_sort    ClosePi(motive_tail, indices) = motive_ty
    Apps(motive, indices) = at_major    conclusion = app at_major major
    major_array = snoc(_, major)    len(major_array) = 1    Concat(indices, major_array) = major_args
    ClosePi(conclusion, major_args) = rec_body    ClosePi(rec_body, prefix) = type(r)
    Apps(rec_const, prefix) = rec_applied
    rec_S = sort _    Check(type(r), rec_S) @<q                                         [2]
  publication, under root and with axiom set ax (adm-family-block)
    NestedStageSlot(block, r, ready, q)
    publishes c with INFO_IND [u(c), np, ni, n, is_rec]; name(c), H(type(c))                              as (0, i, 0)
    publishes r with INFO_REC [u(r), np, ni, len(block), len(minors), has_k, n];
                     name(r), H(type(r)), rule_0, …, rule_(n-1)                                        as (2, i, 0)
    rule_j is the rule digest of family-ctor (i, j); is_rec is the block's flag
  ------------------------------------------------------------------------------
  IndData(c) = (np, ni, n, is_rec) @q    RecData(r) = (np + len(block) + len(minors), ni) @q
  RecK(r, np) @q if has_k = 1
  FamilyTarget(K, i, ind_const, motive, rec_applied, ni)

family-ctor
  context
    the fields c, r, i, offset, ctors, minors, rhses, params, ind_const, motive, rec_applied,
      prefix, shifted, l, rec_entries, motives, large, rec_const, ready, ax equal those of the
      adm-family row of member i at rank q, and nidx = len(indices) of that row  (a family seal
      only); the ranks of premises [0] to [4] are at most ready
    Get(ctors, j) = ctor_entry = const(k, lnil)    Get(rhses, j) = rhs    Get(minors, offset + j) = minor
  constructor type
    kind(k) = constructor    u(k) = u(c)    name(k) ≠ name(c)    name(k) ≠ name(r)
    sort is a sort node    Check(type(k), S) @<q [0]    Red(S, sort) @<q (optional) [1]
    LInst(type(k), shifted) = k_shifted    ctor_const = const(k, shifted)
  telescope
    Concat(params, fields) = full_fields    LocalsAfter(full_fields, 0)
    len(param_domains) = np    Concat(param_domains, domains) = full_domains
    OpenTele(k_shifted, block, params, 1, 0, full_fields, full_domains, result) @<q   [3]
    IndApp(result, block, i, shifted, params, nidx)
    FamilyFields(block, fields, domains, result_indices, l) = erasable @<q        [2]
  minor premise
    minor = fvar(_, minor_ty)    LocalsAfter(fields, fvb(prefix))
    Concat(params, result_indices) = full_result_indices    Apps(ind_const, full_result_indices) = result
    Apps(ctor_const, full_fields) = constructor    Apps(motive, result_indices) = at_result
    minor_result = app at_result constructor
    Concat(fields, hyps) = minor_binders    ClosePi(minor_result, minor_binders) = minor_ty
    min_depth = max(fvb(fields), fvb(prefix))    LocalsAfter(hyps, min_depth)
    FamilyHyps(K, min_depth, fields, domains, hyps, calls, recursive_fields) = is_rec @<q   [4]
    LocalsArrayAbsent(recursive_fields, result_indices)
  rule right-hand side
    Concat(prefix, fields) = rhs_binders    Apps(minor, fields) = rhs_body
    Apps(rhs_body, calls) = rhs_tail    CloseLam(rhs_tail, rhs_binders) = rhs
    RecursorRuleCheck(rec_const, prefix, result_indices, constructor, rhs_binders, rhs) @q
  publication, under root and with axiom set ax
    NestedStageSlot(block, k, ready, q)
    rule = hash(REC_RULE [len(fields)]; Address(k), H(rhs))    ax(rhs) ⊆ ax
    publishes k with INFO_CTOR [u(k), np, len(fields)]; name(k), H(type(k))                   as (1, i, j)
  ------------------------------------------------------------------------------
  CtorData(k) = (np, len(fields)) @q    RecItem(r, j, rule)
```

The motive of member `i` is `Π indices, I_i params indices → Sort m`; for large elimination `m`
is `param 0` and the original universe parameters shift by one (`LevelParams(shifted, 1)`), in
the small case `m` is `0` and they keep their positions. The minor of constructor `j` is
`Π fields hyps, motive result_indices (k params fields)`. The recursor closes
`motive indices major` over the parameters, all motives in member order, all minors in
constructor order across the block, and its own indices and major premise. Its computation rule
for constructor `j` closes `minor fields calls` as a lambda over the parameters, motives, minors,
and fields. The closing rule ensures that the equation has no loose bound indices.
The equation check instantiates it over exactly the recursor's universe array, requiring
no free locals and a declared universe parameter at every occurrence.
The constructor is opened in raw mode, as the kernel walks constructor types without
reduction, and must end in `I_i params result_indices` with block-free indices (the kernel's
`is_valid_ind_app(t, idx)`); its parameter binders reuse the shared locals. Closure for the
recursor uses the locals' carried types (annotations stripped), while field formation and
occurrence checks use the original domains. All binder locals are fresh and ordered by
`LocalsAfter`: parameters, then motives, minors, and finally each recursor's indices and major,
or each constructor's fields and hypotheses.

#### Block seal

```
adm-family-block
  interval
    AdmissionSpan(block, first, q)    first <= ready < q
    len(block) > 0    len(rec_entries) = len(motives) = len(block)
  shared binders
    Concat(params, motives) = prefix_with_motives    LocalsAfter(motives, fvb(params))
    Concat(prefix_with_motives, minors) = prefix    LocalsAfter(minors, fvb(prefix_with_motives))
  members: for every i < len(block) the adm-family row of member i at rank q with this context,
           and for every j < n_i = len(ctors_i) the family-ctor row (i, j)
    offset_i = n_0 + … + n_(i-1)    n_0 + … + n_(m-1) = len(minors)
    the names of all c_i, r_i, k_ij are pairwise distinct
  elimination
    is_rec = OR of is_rec over all family-ctor rows
    erasable = AND of erasable over all family-ctor rows
    large = [positive(l) ∨ (len(block) = 1 ∧ (len(minors) = 0 ∨ (len(minors) = 1 ∧ erasable)))]
  specification and axioms
    root = hash(ADDR_BLOCK [len(shifted), np, len(block)]; spec_0, …, spec_(m-1))
    spec_i = hash(IND_SPEC [n_i]; name(c_i), BH(block, type(c_i)), name(k_i0), BH(block, type(k_i0)), …)
    ax ≡ ∪_i BlockAxioms(block, type(c_i)) ∪ ∪_(i,j) BlockAxioms(block, type(k_ij))
    ax(type(r_i)) ⊆ ax for every recursor
  ------------------------------------------------------------------------------
  BlockDone(block, first, q, family)
  FamilySeal(block, rec_entries, len(shifted), np, len(block), len(minors), is_rec, large, private) @q
  if private, provides once PrivateFamilyUse(block, q)
```

The member and constructor rows and the seal are tied together (by fixed-multiplicity same-rank
chains in the circuit, by indexes in the reference checker), so every row named above exists
exactly once and has the stated context. The block's axiom set `ax` is the union over the original types and constructor types in
block-relative mode: a reference to a type of the block contributes nothing, every other constant
its ordinary axiom set (for an imported constant, the set of its import opening, so the result
stays conditional on the imports). Every member carries `ax`; the recursor types and computation
rules must stay inside it (for the inductive and constructor types this follows from the union,
because the block's own types carry `ax`).

**Soundness.** Type formation is proved before the interval starts. Strict ranks, disjoint
intervals and `ready` restrict constructor formation to prior admissions and this block's
provisional types. The seal and its rows check the shared binders, constructor results,
positivity, universe bounds, elimination and the generated recursors, as Lean's
`add_inductive` does (`check_inductive_types`, `check_constructors`, `check_positivity`,
`elim_only_at_universe_zero`, `init_K_target`, `mk_rec_infos`, `declare_recursors`,
`mk_rec_rules`, `check_recursors` in `inductive.cpp`), before any constructor or recursor fact
is provided other than the provisional constant types between `ready` and `q`, which the
recursor checks use as the kernel's do; every provisional fact requires the same completion.
Every type's result universe has the block's normal form, the kernel's `is_equivalent`. The soundness argument relies on Lean's construction of a recursor
from strictly positive constructor types, including the reduction used to expose recursive
field telescopes. The member addresses use the original block-relative types, and their infos
use the normal type and computation rule digests.

#### Nested translation

A nested block (an original type has a constructor field such as `List I`, an application of
an external inductive container whose parameters mention the block) is admitted as Lean's
`elim_nested_inductive_fn` (`inductive.cpp`) does: a private mutual block is admitted at a rank
`private_rank < first` with the rules above. It contains a private copy of every original type
and, for every distinct container application `C As`, one auxiliary type per type of `C`'s
block, whose constructors are that type's constructors specialized to `As`. The rules below check that
the private block is exactly that translation, then restore its recursors to the public block.
The seal (next part) publishes the public members.

Contexts used below: `E = (block, shadows, templates, params, levels)` for expansion;
`N = (block, shadows, templates, public_ctors, levels, np, shadow_ctors, source_ctors,
ctor_recipes)` for the scan; `R = (aliases, targets, aux_types, templates, aux_ctors,
ctor_sources, ctor_recipes, shifted)` for restoration; `M = (N, R, shadow_recs, public_recs, u,
count, nminors, is_rec, large, private_rank, hidden)` for the maps. `block` lists the original
types and `public_ctors` their constructors in declaration order; `shadows` lists the private
types (the copies of the original types, then the auxiliary types in discovery order) and
`shadow_ctors` their constructors; `templates` holds one recipe per auxiliary type, the
container application closed over the parameters (`λ params, C As`); `source_ctors` and
`ctor_recipes` give, for every auxiliary constructor, the container constructor it copies and
its auxiliary type's recipe.

**Specialization.** `NestedCopy(c, s, us, args, params, out)` is the type of the source slot `s`
(the container `c` itself or one of its constructors) instantiated at the universes `us`, with its
parameter binders instantiated by `args` and the result closed over `params`.

```
nested-copy-type
  BlockType(root, u, np, count, i, c)
  ConstType(c) = (u, t) @<r                                          [0]
  len(us) = u    len(args) = np
  LInstS(t, us) = shifted    PiTail(shifted, np) = tail    ArrayReverse(args, reversed)
  Inst(tail, reversed, 0) = instance    LocalsAfter(params, 0)    ClosePi(instance, params) = out
  ------------------------------------------------------------------------------
  NestedCopy(c, c, us, args, params, out) @r

nested-copy-ctor
  The member opening contains the relative type and the ordered constructor name/type pairs.
  Bind name(c) in its header and name(k) at constructor index j. Bind the resulting
  spec at index i in specs and fold all count specs to root. name(k) extends name(c)
  by one numeral or one string. A string with an underscore must end in a non-digit.
  as nested-copy-type with source k: CtorOf(k, c, j) and ConstType(k) = (u, t) @<r [0]
  ------------------------------------------------------------------------------
  NestedCopy(c, k, us, args, params, out) @r
```

The constructor check opens the actual names in the block commitment even for imported
containers. Each generated constructor then has its generated type as its immediate parent.
Its last component cannot equal a generated type suffix ending in an underscore followed by
decimal digits. The source block already excludes its own recursor name. This keeps the
translated constructors, types and recursors distinct. Standalone inductives may have a
private constructor or a constructor in another namespace.

The universe instantiation is the simplifying `LInstS` of section 3.10, which reproduces the
kernel's `instantiate_lparams`; `PiTail` removes the `np` parameter binders syntactically, as
the kernel's `instantiate_pi_params` does; the reversal makes the innermost binder entry zero of
the substitution. `BlockType` authenticates `c` as member `i` of its block with `u` universes and
`np` parameters, for imported and admitted containers alike.

**Sites.** Before expansion visits an application, a site rule classifies it.

```
nested-miss-head
  kind(e) = app    Spine(e) = (head, args)    kind(head) != const
  ------------------------------------------------------------------------------
  NestedMiss(e, block) @r

nested-miss-constant
  kind(e) = app    Spine(e) = (head, args)    head = const(c, _)
  kind(c) = inductive implies Member(c, block) = 1
  ------------------------------------------------------------------------------
  NestedMiss(e, block) @r

nested-site-short
  kind(e) = app    Spine(e) = (head, all)    head = const(c, _)    Member(c, block) = 0
  IndData(c) = (np, ni, nctors, is_rec) @<r                          [0]
  len(all) < np
  ------------------------------------------------------------------------------
  NestedMiss(e, block) @r

nested-site-clear
  as nested-site-short without len(all) < np, and
  len(params) = np    Concat(params, indices) = all    ArrayOccurs(params, block) = 0
  ------------------------------------------------------------------------------
  NestedMiss(e, block) @r

nested-site-replace
  as nested-site-clear with head = const(c, levels), and
  ArrayOccurs(params, block) = 1 instead of 0    lbr(params) = 0
  ------------------------------------------------------------------------------
  NestedSite(e, block, c, levels, params, indices) @r
```

These are the kernel's `is_nested_inductive_app`: an application of an external inductive with
at least its parameters, some parameter mentioning the block, and no loose bound variables in the
parameters (the kernel rejects those; here no fact exists). Every other application is a miss:
a non-constant head, a block type or a non-inductive constant as head, too few arguments, or
block-free parameters.

**Expansion.** `NestedExpand(E, e, out, before, after)` says that `out` is the expansion of `e`
when the first `before` auxiliary types have been discovered, and `after` after visiting `e`.
Every `nested-expand-*` row requires `before <= after <= len(templates)`.

```
nested-expand-leaf     kind(e) ∈ {bvar, fvar, sort, nat, str}    out = e    before = after
                                                                     ==>  NestedExpand(E, e, out, before, after) @r
nested-expand-const    e = const(c, _)    Member(c, block) = 0    out = e    before = after
                                                                     ==>  NestedExpand(E, e, out, before, after) @r
nested-expand-shadow   e = const(c, us)    Member(c, block) = 1    Get(block, i) = entry = const(c, _)
                       Get(shadows, i) = replacement = const(target, _)    out = const(target, us)
                       before = after                                ==>  NestedExpand(E, e, out, before, after) @r
nested-expand-app      e = app x y    out = app x_new y_new    NestedMiss(e, block) @<r [0]
                       NestedExpand(E, x, x_new, before, middle) @<r [1]
                       NestedExpand(E, y, y_new, middle, after) @<r [2]
nested-expand-lam      e = lam x y    out = lam x_new y_new
                       NestedExpand(E, x, x_new, before, middle) @<r [0]
                       NestedExpand(E, y, y_new, middle, after) @<r [1]
nested-expand-pi       likewise with pi
nested-expand-let      e = let x y z    out = let x_new y_new z_new
                       NestedExpand(E, x, x_new, before, middle) @<r [0]
                       NestedExpand(E, y, y_new, middle, next) @<r [1]
                       NestedExpand(E, z, z_new, next, after) @<r [2]
nested-expand-proj     e = proj(owner, i, x)    out = proj(owner, i, x_new)
                       NestedExpand(E, x, x_new, before, after) @<r [0]
each of nested-expand-app, -lam, -pi, -let, -proj concludes  NestedExpand(E, e, out, before, after) @r

nested-expand-reuse
  site
    NestedSite(e, block, c, us, args, indices) @<r                   [0]
    head = const(c, us)    Apps(head, args) = app    CloseLam(app, params) = probe
    LamTail(probe, len(params)) = abstracted
  template
    before = after    i < before    Get(templates, i) = recipe    LamTail(recipe, len(params)) = matched
    H(abstracted) = D    H(matched) = D
  replacement
    Get(shadows, len(block) + i) = entry = const(target, _)    target_head = const(target, levels)
    Apps(target_head, params) = applied    Apps(applied, indices) = out
  ------------------------------------------------------------------------------
  NestedExpand(E, e, out, before, after) @r

nested-expand-new
  as nested-expand-reuse, with the template group replaced by
    BlockType(root, u, np, count, position, c)    i = before + position    after = before + count
    TemplateAbsent(templates, len(params), before, D)
    NestedTypeGroup(block, shadows, templates, params, args, us, before, u, np, count, root, count) @<r   [1]
    Get(templates, i) = recipe    LamTail(recipe, len(params)) = matched
    H(abstracted) = D    H(matched) = D

template-absent-nil    no condition                                  ==>  TemplateAbsent(templates, nparams, 0, D)
template-absent-step   TemplateAbsent(templates, nparams, i, D)    Get(templates, i) = entry
                       LamTail(entry, nparams) = tail    H(tail) = entry-digest    entry-digest ≠ D
                                                                     ==>  TemplateAbsent(templates, nparams, i + 1, D)
```

Expansion is the kernel's `replace_all_nested` in its traversal order: children left to right,
the discovery cursor threaded through them. A block type becomes its private copy at the same
universes. At a site, the parameter application `C As` closed over the constructor's parameter
binders is compared by body expression identity with the recipes discovered so far (`LamTail`
skips the binders of both lambdas). A match reuses that auxiliary type. Otherwise `TemplateAbsent` shows
that no earlier recipe matches and the whole source block of `C` is discovered at once, in its
order (`NestedTypeGroup`), with `i` the position of `C` in it. The site becomes the auxiliary type
at the outer block's universes applied to the parameter locals, followed by the original index
suffix, which is copied without expansion as in the kernel.

**Auxiliary types and their constructors.**

```
nested-group-nil
  no condition
  ------------------------------------------------------------------------------
  NestedTypeGroup(block, shadows, templates, params, args, us, start, u, np, count, root, 0) @r

nested-group-step
  NestedTypeGroup(block, shadows, templates, params, args, us, start, u, np, count, root, i) @<r   [0]
  BlockType(root, u, np, count, i, source)
  NestedCopy(source, source, us, args, params, out) @<r              [1]
  Get(shadows, len(block) + start + i) = entry = const(target, _)    kind(target) = inductive    type(target) = out
  Get(templates, start + i) = recipe    head = const(source, us)    Apps(head, args) = app
  CloseLam(app, params) = recipe
  ------------------------------------------------------------------------------
  NestedTypeGroup(block, shadows, templates, params, args, us, start, u, np, count, root, i + 1) @r

nested-ctors-nil
  no condition
  ------------------------------------------------------------------------------
  NestedCtorCopies(c, us, args, params, raw, ctors, 0) @r

nested-ctors-step
  NestedCtorCopies(c, us, args, params, raw, ctors, j) @<r           [0]
  NestedCopy(c, k, us, args, params, ty) @<r                         [1]
  CtorOf(k, c, j)    Get(raw, j) = ty    Get(ctors, j) = entry = const(k, _)
  ------------------------------------------------------------------------------
  NestedCtorCopies(c, us, args, params, raw, ctors, j + 1) @r

nested-ctors-seal
  IndData(c) = (np, ni, nctors, is_rec) @<r                          [0]
  NestedCtorCopies(c, us, args, params, raw, ctors, nctors) @<r      [1]
  len(raw) = len(ctors) = nctors    len(args) = np    len(us) = u(c)
  head = const(c, us)    Apps(head, args) = app    CloseLam(app, params) = recipe
  ------------------------------------------------------------------------------
  NestedCtorList(recipe, raw, ctors) @r
```

A discovered auxiliary type has the specialized type of its source container and the recipe of
its container application; `NestedCtorList(recipe, raw, ctors)` lists the container's complete
constructor list `ctors` (each authenticated by `CtorOf` at its position) with their specialized
raw types `raw`, for the container application that `recipe` closes.

**Scan.** The scan visits the private types in order: the copies of the original types, then the
auxiliary types, each constructor in order, threading the discovery cursor.

```
nested-visit-nil
  original ∈ {0, 1}
  ------------------------------------------------------------------------------
  NestedVisit(N, V, 0, start) @r
      where V = (parent, raw, start, offset, original, shadow_offset, local_sources, recipe),
      with local_sources and recipe replaced by 0 when original = 1

nested-visit-step
  NestedVisit(N, V, j, before) @<r                                   [0]
  NestedExpand(block, shadows, templates, params, levels, body, out, before, after) @<r   [1]
  ConstType(k) = (u, new_ty) @<r                                     [2]
  CtorOf(k, parent, j)    Get(shadow_ctors, shadow_offset + j) = private_entry = const(k, _)
  Get(raw, j) = ty    len(params) = np    len(levels) = u    LevelParams(levels, 0)    LocalsAfter(params, 0)
  ClosePi(body, params) = ty    ClosePi(out, params) = new_ty
  original = 1
    Get(public_ctors, offset + j) = entry = const(original_ctor, _)
    rank(original_ctor) > 0    kind(original_ctor) = constructor    u(original_ctor) = u    type(original_ctor) = ty
    Uniform(body, block, params, levels)
  original = 0
    shadow_offset >= offset    position = shadow_offset - offset + j
    Get(local_sources, j) = source_entry    Get(source_ctors, position) = source_entry
    Get(ctor_recipes, position) = recipe
  ------------------------------------------------------------------------------
  NestedVisit(N, V, j + 1, after) @r

nested-scan-nil
  no condition
  ------------------------------------------------------------------------------
  NestedScan(N, 0, 0, 0, 0) @r

nested-scan-original
  NestedScan(N, i, before, offset, shadow_offset) @<r                [0]
  Get(shadows, i) = entry = const(parent, _)
  IndData(parent) = (np, ni, count, is_rec) @<r                      [1]
  len(raw) = count
  NestedVisit(N, parent, raw, before, offset, 1, shadow_offset, 0, 0, count, after) @<r   [2]
  Get(block, i) = original_entry = const(c, _)    kind(c) = inductive
  rank(c) > 0    rank(parent) > 0    type(c) = type(parent)    u(c) = u(parent)
  ------------------------------------------------------------------------------
  NestedScan(N, i + 1, after, offset + count, shadow_offset + count) @r

nested-scan-aux
  NestedScan(N, i, before, offset, shadow_offset) @<r                [0]
  Get(shadows, i) = entry = const(parent, _)
  IndData(parent) = (np, ni, count, is_rec) @<r                      [1]
  len(raw) = count
  NestedVisit(N, parent, raw, before, offset, 0, shadow_offset, ctor_sources, recipe, count, after) @<r   [2]
  i >= len(block)    i - len(block) < before    Get(templates, i - len(block)) = recipe
  NestedCtorList(recipe, raw, ctor_sources) @<r                      [3]
  ------------------------------------------------------------------------------
  NestedScan(N, i + 1, after, offset, shadow_offset + count) @r

nested-scan-finish
  len(block) > 0    len(templates) > 0    len(shadows) = len(block) + len(templates)
  len(shadow_ctors) = len(public_ctors) + len(source_ctors) = len(public_ctors) + len(ctor_recipes)
  NestedScan(N, len(shadows), len(templates), len(public_ctors), len(shadow_ctors)) @<r   [0]
  ------------------------------------------------------------------------------
  NestedCompiled(N) @r
```

`NestedScan(N, i, cursor, offset, shadow_offset)` says that the first `i` private types are
checked, `cursor` auxiliary types are discovered, and their constructors start at `offset` in
`public_ctors` and at `shadow_offset` in `shadow_ctors`. For every private constructor `k`, the
expansion of its parameter-opened source body, closed again over the same parameter locals, is
exactly `type(k)`. The source is the public constructor at the same position for an original
type (whose private copy has the original type and universe count) and the container constructor
specialized at the recipe for an auxiliary type. An auxiliary type is visited only after its
discovery. `NestedCompiled(N)` says that all private types, public constructors, and discovered
recipes were consumed: the private block is the kernel's translation of the public one. The
private constructors' types come from `ConstType` at a lower rank, which the private family's
admission provides; the private block's universe parameters are the identity array `levels`.

**Restoration.** `NestedRestore(R, params, e, out)` replaces, in a private recursor type or rule
opened over the parameter locals, every private alias by its public counterpart and every
application of an auxiliary type or constructor by the container application.

```
nested-restore-plain   out = e    Occurs(e, aliases) = 0    Occurs(e, aux_types) = 0    Occurs(e, aux_ctors) = 0
                                                                     ==>  NestedRestore(R, params, e, out) @r
nested-restore-alias   Get(aliases, i) = from = const(old, _)    Get(targets, i) = to = const(new, _)
                       e = const(old, us)    out = const(new, us)    ==>  NestedRestore(R, params, e, out) @r
nested-restore-type
  Get(aux_types, i) = entry = const(aux, _)    head = const(aux, _)    Spine(e) = (head, all)
  Concat(leading, rest) = all    leading = params
  Get(templates, i) = recipe    LInst(recipe, shifted) = instantiated
  LamTail(instantiated, len(params)) = tail    ArrayReverse(params, reversed)
  Inst(tail, reversed, 0) = app    Apps(app, rest) = out
                                                                     ==>  NestedRestore(R, params, e, out) @r
nested-restore-ctor
  as nested-restore-type with Get(aux_ctors, i) = entry and Get(ctor_recipes, i) = recipe, and
  Get(ctor_sources, i) = source = const(external, _)    Spine(app) = (container, args)
  container = const(_, us)    ctor_head = const(external, us)    Apps(ctor_head, args) = applied
  Apps(applied, rest) = out instead of Apps(app, rest) = out      ==>  NestedRestore(R, params, e, out) @r
nested-restore-app     e = app x y    out = app x_new y_new    Spine(e) = (head, all)
                       head = const(head_slot, _) implies Member(head_slot, aux_types) = 0
                         and Member(head_slot, aux_ctors) = 0
                       NestedRestore(R, params, x, x_new) @<r [0]    NestedRestore(R, params, y, y_new) @<r [1]
nested-restore-lam     e = lam x y    out = lam x_new y_new    premises [0], [1] as nested-restore-app
nested-restore-pi      likewise with pi
nested-restore-let     e = let x y z    out = let x_new y_new z_new
                       NestedRestore(R, params, x, x_new) @<r [0]    NestedRestore(R, params, y, y_new) @<r [1]
                       NestedRestore(R, params, z, z_new) @<r [2]
nested-restore-proj    e = proj(owner, i, x)    out = proj(owner, i, x_new)
                       NestedRestore(R, params, x, x_new) @<r [0]
each of nested-restore-app, -lam, -pi, -let, -proj concludes  NestedRestore(R, params, e, out) @r

nested-restore-rec
  len(params) = np    LocalsAfter(params, 0)    ClosePi(body, params) = e    ClosePi(restored, params) = out
  NestedRestore(R, params, body, restored) @<r                       [0]
  ------------------------------------------------------------------------------
  NestedRestored(R, np, e, out) @r

nested-restore-rule
  as nested-restore-rec with CloseLam instead of ClosePi
```

This is the kernel's `restore_nested` in `elim_nested_inductive_result`: an auxiliary type applied
to the parameters becomes its container application (the recipe at the recursor's universes
`shifted`, applied to the parameter locals), an auxiliary constructor becomes the container's
constructor at the container application's universes and arguments; the remaining arguments are
appended without descending into them; a subterm without private references is kept.

**Maps, recipe typing, and restored recursors.**

```
nested-map-seal
  NestedCompiled(N) @<r                                              [0]
  FamilySeal(shadows, shadow_recs, u, np, count, nminors, is_rec, large, private=1) @private_rank   [1]
  ctor_sources = source_ctors    len(original_types) = len(block)    len(original_ctors) = len(public_ctors)
  len(shadow_recs) = len(public_recs) = count    len(shifted) = len(levels) = u
  Concat(original_types, aux_types) = shadows    Concat(original_ctors, aux_ctors) = shadow_ctors
  Concat(original_types, original_ctors) = original_shadow    Concat(original_shadow, shadow_recs) = aliases
  Concat(block, public_ctors) = original_public    Concat(original_public, public_recs) = targets
  LevelParams(shifted, large)    LevelParams(levels, 0)
  Concat(aux_types, aux_ctors) = aux_names    Concat(aliases, aux_names) = hidden
  ------------------------------------------------------------------------------
  NestedMaps(M) @r        with private_rank the rank of premise [1]

nested-template-nil
  templates = nil
  ------------------------------------------------------------------------------
  NestedTemplatesChecked(templates, hidden) @r

nested-template-snoc
  templates = snoc(prefix, recipe)    NestedTemplatesChecked(prefix, hidden) @<r   [0]
  ScopeClear(recipe, hidden)    Check(recipe, ty) @<r                [1]
  ------------------------------------------------------------------------------
  NestedTemplatesChecked(templates, hidden) @r

nested-recursor-type
  maps
    NestedMaps(M) @<r                                                [0]
  entries
    Get(shadows, i) = shadow_type_entry = const(parent, _)    Get(shadow_recs, i) = old_entry = const(old, _)
    Get(public_recs, i) = rec_entry = const(r, _)    kind(r) = recursor    u(r) = u + large
  private facts, at rank private_rank
    IndData(parent) = (np, ni, nctors, is_rec) @private_rank         [1]
    ConstType(old) = (u + large, old_ty) @private_rank               [2]
  restoration
    NestedRestored(R, np, old_ty, type(r)) @<r                       [3]
    ScopeClear(type(r), hidden)    lbr(type(r)) = 0    fvb(type(r)) = 0    lpb(type(r)) <= u + large
  ------------------------------------------------------------------------------
  NestedRecType(M, i, r, ni, nctors) @r

nested-recursor-rule
  maps and entries as nested-recursor-type, with IndData(parent) = (np, ni, nctors, is_rec) @private_rank [1]
  private constructor j
    j < nctors    NestedScan(N, i, before, offset, shadow_offset) @<r   [2]
    CtorOf(k, parent, j)    Get(shadow_ctors, shadow_offset + j) = ctor_entry = const(k, _)
    CtorData(k) = (np, nfields) @private_rank                        [3]
    PrivateRecItem(old, j, k, nfields, old_rhs, private_rank)
    RecItem(old, j, hash(REC_RULE [nfields]; Address(k), H(old_rhs)))
  restoration
    NestedRestored(R, np, old_rhs, rhs) @<r                          [4]
    ScopeClear(rhs, hidden)    lbr(rhs) = 0    fvb(rhs) = 0    lpb(rhs) <= u + large
  public constructor
    i < len(block):   Get(public_ctors, shadow_offset + j) = source_entry
    i >= len(block):  shadow_offset >= len(public_ctors)
                      Get(source_ctors, shadow_offset - len(public_ctors) + j) = source_entry
    source_entry = const(source, _)    kind(source) = constructor
  ------------------------------------------------------------------------------
  NestedRecRule(M, i, r, j, source, nfields, rhs) @r
```

`NestedMaps` pairs the completed scan with the private family's seal at `private_rank` (its
`FamilySeal` names `shadows` as the private block, with `count` types, `nminors` minors, and
elimination mode `large`). The alias arrays pair the private copies of the original types and
constructors, followed by all private recursors, with the original types, the public
constructors, and the public recursors in declaration order; `hidden` lists every private slot.
`NestedTemplatesChecked` types every recipe in the public parameter context and clears it of
private slots, so the restored container applications are well typed.
`NestedRecType` and `NestedRecRule` restore each private recursor and each of its rules: the
private recursor's type and rule come from the private family's admission at `private_rank`, the
restored term must be closed in the recursor's universe scope and free of private slots
(including projection owners and free-variable types), and a rule keeps the private
constructor's field count and is published for the public constructor at the same position or,
for an auxiliary recursor, for the authenticated container constructor. The seal below consumes
these facts.

#### Nested specification and seal

The public admission of a nested block is in rule form: fixed-width rows whose checks are local
plus lookups of other rows' facts. Write `N` for the expansion context `(block, shadows,
templates, public_ctors, levels, np, shadow_ctors, source_ctors, ctor_recipes)` of the scan,
`M` for the message of `NestedMaps` (`N`, the restoration context `(aliases, targets, aux_types,
templates, aux_ctors, ctor_sources, ctor_recipes, shifted)`, and `shadow_recs, public_recs, u,
count, nminors, is_rec, large, private_rank, hidden`), and `C = (M, first, ax, root, q)` for the
checked context of a seal at rank `q`. `block` lists the original types, `public_ctors` their
constructors in declaration order, `public_recs` the original recursors followed by the
auxiliary ones, and `hidden` every private slot. `H(e)` is the normal-mode digest of `e`
(section 3.7), `name(c)`, `type(c)`, `u(c)`, `ax(c)` are a slot's fields, and `A ≡ B` compares
axiom-set digests. `BlockHash` and `BlockAxioms` are the block-relative digest and axiom
collection of `block` (section 3.7): a reference to a type of the block is a
self-reference and contributes no axioms.

**Specification fold.** It hashes the original types and constructors in block-relative mode,
exactly as an ordinary block (`docs/hashing.md` section 5.2), and accumulates the block's axiom
set. The constructor segments are the scan's (`NestedScan`), so each original type's constructors
are exactly the ones the expansion visited.

```
nested-spec-nil
  ------------------------------------------------------------------------------
  NestedBlockSpec(N, 0, 0, H(52, len(levels), np, len(block)), ∅) @r

nested-spec-ctor-nil
  Get(block, i) = entry   entry = const parent _   parent = member   rank(member) > 0   member is an inductive
  BlockHash(block, type(member)) = rel        BlockAxioms(block, type(member)) = A
  ------------------------------------------------------------------------------
  NestedCtorSpec(N, i, offset, n, 0, hash(IND_SPEC [n]; name(member), rel), A) @r

nested-spec-ctor-step
  NestedCtorSpec(N, i, offset, n, j, previous, A) @<r
  Get(block, i) = entry   entry = const parent _
  Get(public_ctors, offset + j) = ctor_entry   ctor_entry = const member _   rank(member) > 0   member is a constructor
  BlockHash(block, type(member)) = rel        BlockAxioms(block, type(member)) = B
  AxiomUnion(A', A, B)
  ------------------------------------------------------------------------------
  NestedCtorSpec(N, i, offset, n, j+1, compress(compress(previous, name(member)), rel), A') @r

nested-spec-member
  NestedBlockSpec(N, i, offset, previous, G) @<r          i < len(block)
  NestedScan(N, i, before, offset, offset) @<r
  NestedScan(N, i+1, after, offset+n, offset+n) @<r
  NestedCtorSpec(N, i, offset, n, n, s, A) @<r               AxiomUnion(G', G, A)
  chain = compress(previous, s)
  ------------------------------------------------------------------------------
  NestedBlockSpec(N, i+1, offset+n, chain, G') @r

nested-spec-root
  NestedCompiled(N) @<r     NestedBlockSpec(N, len(block), len(public_ctors), chain, G) @<r
  root = chain
  ------------------------------------------------------------------------------
  NestedRoot(N, root, G) @r
```

The member fold starts at H(53,n), absorbs its name and relative type, then
each constructor name and relative type in order. The completed member folds
are the items of the block fold in section 5.2 of `docs/hashing.md`.
The accumulated axiom sets are witness values (axiom-set store identifiers), not certificate
fields.

**Seal and publication chains.** All rows below have the seal's rank `q`, the last rank of the
public interval `[first, q]`. Besides premises at ranks below `q` they use two same-rank chains
whose links have **fixed multiplicity**: the providing row offers the link exactly once
(`provide_once`, a boolean count on the bus) and the consuming row looks it up exactly once.
`NestedOuter(C, i, offset, total, spec)` says that recursors `0 .. i` are published, that the
constructors of the published original types end at `offset` in `public_ctors`, that `total`
rules were published, and that `spec` is the specification chain (section 5.2 of
`docs/hashing.md`) of the published original types. `NestedInner(C, i, j, offset, chain)` says that rules `0 .. j` of
recursor `i` are published and `chain` is the digest of its type folded with their rule digests.
"Publishes `c` with info `I` and role/position `(ρ, i, j)`" abbreviates: `c`'s slot has rank `q`,
no value, `ax(c) ≡ ax`, slot address `ADDR_MEMBER [ρ, i, j]; BLOCK_INTERFACE(root, interfaces)`,
and `Name(block, c)` (the
strictly sorted name table of `family-member-name`); the row provides `ConstType(c) = (u(c),
type(c)) @q`, `Admitted(c) @q`, `Address(c)`, and the export core `(address, I, digest(ax))`;
and `AxiomUnion(ax, ax, ax(type(c)))`.

```
adm-nested-block
  NestedMaps(M) @p   p < first      private_rank < first      AdmissionSpan(block, first, q)
  NestedRoot(N, root, G) @<q        NestedTemplatesChecked(templates, hidden) @<q
  G ≡ ax        root = chain
  looks up      PrivateFamilyUse(shadows, private_rank)
  provides once NestedOuter(C, 0, 0, 0, H(52, len(levels), np, len(block)))
  looks up      NestedOuter(C, count, len(public_ctors), nminors, chain)
  ------------------------------------------------------------------------------
  BlockDone(block, first, q, nested)

nested-publish-type
  looks up      NestedOuter(C, i, offset, total, spec)     NestedInner(C, i, n, offset, rules)
  NestedRecType(M, i, r, ni, n) @<q                    FamilyType(block, c, q) @first
  NestedCtorSpec(N, i, offset, n, n, s, A) @<q
  spec' = compress(spec, s)
  i < len(block)    Get(block, i) = entry    entry = const c []
  c is an inductive   u(c) = u   ScopeClear(type(c), hidden)
  name(r) = name(c).rec
  publishes c, INFO_IND [u, np, ni, n, is_rec]; name(c), H(type(c)), as (0, i, 0)
  publishes r, rules, as (2, i, 0)
  ------------------------------------------------------------------------------
  provides once NestedOuter(C, i+1, offset+n, total+n, spec')
                NestedInner(C, i, 0, offset, compress(H(70, u(r), np, ni, count, nminors, 0, n), H(type(r))))
  IndData(c) = (np, ni, n, is_rec) @q        RecData(r) = (np + count + nminors, ni) @q

nested-publish-aux
  looks up      NestedOuter(C, i, offset, total, spec)     NestedInner(C, i, n, offset, rules)
  NestedRecType(M, i, r, ni, n) @<q
  len(block) <= i    k = i - len(block) + 1 <= 99    Get(block, 0) = entry    entry = const c []
  rank(c) > 0    name(r) = name(c).rec_k  (k in decimal, without a leading zero)
  publishes r, rules, as (2, i, 0)
  ------------------------------------------------------------------------------
  provides once NestedOuter(C, i+1, offset, total+n, spec)
                NestedInner(C, i, 0, offset, compress(H(70, u(r), np, ni, count, nminors, 0, n), H(type(r))))
  RecData(r) = (np + count + nminors, ni) @q

nested-publish-ctor
  looks up      NestedInner(C, i, j, offset, previous)
  NestedRecRule(M, i, r, j, k, nfields, rhs) @<q
  i < len(block)    Get(public_ctors, offset + j) = entry    entry = const k []
  k is a constructor   u(k) = u   ScopeClear(type(k), hidden)
  rule = hash(REC_RULE [nfields]; Address(k), H(rhs))                    AxiomUnion(ax, ax, ax(rhs))
  publishes k, INFO_CTOR [u, np, nfields]; name(k), H(type(k)), as (1, i, j)
  ------------------------------------------------------------------------------
  provides once NestedInner(C, i, j+1, offset, compress(previous, rule))
  CtorData(k) = (np, nfields) @q        RecItem(r, j, rule)

nested-publish-rule
  looks up      NestedInner(C, i, j, offset, previous)
  NestedRecRule(M, i, r, j, k, nfields, rhs) @<q
  len(block) <= i    Address(k) = a
  rule = hash(REC_RULE [nfields]; a, H(rhs))    AxiomUnion(ax, ax, ax(rhs))
  ------------------------------------------------------------------------------
  provides once NestedInner(C, i, j+1, offset, compress(previous, rule))
  RecItem(r, j, rule)
```

`NestedRecType` fixes `r` as entry `i` of `public_recs`, its kind and universe count `u + large`,
its type as the restoration of the private recursor `i`'s type, `ni` and `n` as the private type
`i`'s index and constructor counts, and `ScopeClear(type(r), hidden)`. `NestedRecRule` fixes rule
`j < n` of recursor `i`: its right-hand side is the restoration of the private rule, `nfields`
the private constructor's field count, `ScopeClear(rhs, hidden)`, and `k` the public constructor
at the scan's position for an original type or the authenticated source constructor of the
auxiliary constructor (section 9.3 above). The info of a recursor is
`hash(INFO_REC [..]; name(r), H(type(r)), rule_0, ..., rule_(n-1))`, which is the completed inner chain. `K` is false for every member of a nested block, because the
auxiliary block has at least two types. The auxiliary name check spells `k` with one or two
decimal digits (witness columns, each range-checked to `0..=9`), so a block with more than 99
auxiliary recursors is rejected by both checkers; Lean spells the suffix of `I.rec_k` in decimal. A constructor may
use that name when the block publishes no auxiliary recursor at index `k`.

**Ranks.** The outer chain, the inner chains, and every published fact are at rank `q`; every
judgment and constant premise is at a smaller rank (`FamilyType` at `first`, the restoration
facts, `NestedMaps` below `first`, and the private family's facts at `private_rank < first`).
The only same-rank premises are the fixed-multiplicity links. The interval `[first, q]` is
reserved for the block (`AdmissionSpan`). The provisional inductive type facts at `first`
need the completion `BlockDone` of this seal. The `nested-stage` rule provides provisional
constructor and recursor types at a rank strictly within the interval. It requires a matching
`NestedStageSlot` from the eventual publication of that slot. Publication checks the restored
constructor and recursor types and rule right-hand sides with strict-rank `Check` premises.

**Completion kinds.** `BlockDone(block, first, last, kind)` records whether `adm-family-block`
(`family`) or `adm-nested-block` (`nested`) completed the interval. `adm-family-type` accepts
either kind (a boolean witness column of the lookup). `adm-family` and `family-ctor` accept only a
family seal: they consume `FamilyGroup`, which only `adm-family-block` provides, and the
reference checker rejects them next to a nested completion.

**Soundness of publication.**

1. *Every published fact lies on a chain that ends at a valid seal of the same context.* A
   publication row consumes a link of its chain and provides the next one, each with fixed
   multiplicity, and the chain index (`i` for the outer chain, `j` for an inner chain) increases
   by one at each step. Links `NestedOuter(C, 0, ..)` are provided only by seals and
   `NestedInner(C, i, 0, ..)` only by outer rows (a step provides index at least one, and indices
   are range-checked). The number of lookups of a message is below `p` (section 8.2), so balance
   pairs every provided link with exactly one consumer: following consumers from any publication
   row reaches the seal's final lookup `NestedOuter(C, count, len(public_ctors), nminors)`, and
   following providers reaches a seal's first link. Both are valid rows of `adm-nested-block` with
   context `C`, so all their checks hold. Each recursor index `i < count` and each rule `j < n`
   occurs exactly once on a path, so every recursor, every rule, and (through the offset, which
   must end at `len(public_ctors)`) every public constructor is published, each at the position
   that its address encodes. The outer chain also folds each original type's constructor
   specification `NestedCtorSpec(N, i, offset, n, ..)` at the chain's own offset, and the seal
   requires the folded chain to equal `root`. By collision resistance the constructor count
   and the constructors' names and block-relative types at every position `(i, j)` are the ones
   that `root` commits to, so the constructor published at position `(1, i, j)`
   is the one at that position of the block address.
2. *The seal certifies the translation.* `NestedMaps` at a rank below `first` combines the
   checked expansion (`NestedCompiled`: every private constructor is the expansion of a public
   constructor or of an authenticated container constructor specialized at a typed recipe), the
   private family's admission at `private_rank` (`FamilySeal`: an ordinary well-formed mutual
   block with its recursors), and the alias maps. `NestedTemplatesChecked` types every recipe in
   the public parameter context and clears it of private slots. This is Lean's construction
   (`elim_nested_inductive` in `third_party/lean4-kernel/kernel/inductive.cpp`): the nested block
   is well formed when the auxiliary mutual block is, and its recursors and rules are the
   auxiliary ones with the auxiliary types and constructors replaced by the container
   applications. `NestedRecType` and `NestedRecRule` supply exactly these restored terms.
3. *Types.* An original type's formation is checked before `first` (`FamilyType`); it equals the
   private copy's type (the scan checks `type(c) = type(shadow)` and `u(c) = u(shadow)`), and its
   index and constructor counts are the private copy's (`NestedRecType` reads them from
   `IndData` at `private_rank`). Its constructors are the public constructors whose expansion the
   private family checked.
4. *Scope.* No published type, constructor type, recursor type, or rule mentions a private slot,
   including projection owners and free-variable types (`ScopeClear`), so the private family stays
   an internal device: its members have their own addresses and can be exported only as
   independently checked declarations.
5. *Addresses and axioms.* The block address is the specification fold's, over the original
   types and constructors. The public interface commitment binds each member position to its
   metadata, relative type, and relative rules, including those of auxiliary recursors. Each
   member's slot address is `ADDR_MEMBER [role, i, j]; BLOCK_INTERFACE(root, interfaces)` at
   the position the chains fix. The block's axiom set is exactly the union of the block-relative
   axiom collections of the original types and constructors, every member carries it, and no
   restored recursor type or rule adds an axiom outside it.

**Reference replay.** The reference checker validates each row with the same local checks and
premises and requires every chain link to balance after replay. Before replay it seeds each
member's address from the specification root (`nested-spec-root.chain`), the constructor
segments (`nested-spec-member`), and the recursor array of `nested-map-seal`. These inputs are
unverified at that point, like the circuit's slot address column: every publication row checks its slot's address against the root
that the seal authenticates through `NestedRoot` and against the row's checked position, and a
member that is never published never reaches a constant fact or an export.

### 9.4 Quotient package

Let E be the fixed address of the pinned Init Eq inductive. It is derived from
the singleton Eq block with one universe, two parameters and its sole
constructor Eq.refl, including both names and both block-relative types.
Let P = hash(ADDR_QUOT_PKG; E) and Q_i = hash(ADDR_QUOT [i]; P).
The following are fixed closed templates, with binder names shown only to
indicate scope. Constants in a template denote their addresses. The variable u
is parameter 0 and v is parameter 1.

    Q0.{u}   : ∀ (α : Sort u) (r : α → α → Prop), Sort u
    Q1.{u}   : ∀ (α : Sort u) (r : α → α → Prop) (a : α), Q0.{u} α r
    Q2.{u,v} : ∀ (α : Sort u) (r : α → α → Prop) (β : Sort v) (f : α → β),
                  (∀ a b : α, r a b → E.{v} β (f a) (f b)) → Q0.{u} α r → β
    Q3.{u}   : ∀ (α : Sort u) (r : α → α → Prop) (β : Q0.{u} α r → Prop),
                  (∀ a : α, β (Q1.{u} α r a)) → ∀ q : Q0.{u} α r, β q

For each fixed index i, its admission row adm-quot-{type,mk,lift,ind}
reserves the point span at q. A slot at the fixed Eq address E provides
ConstType(eq,1,type(eq)) strictly below q. Its type digest is the canonical
Eq type digest. The Eq address already commits both names, types, the
constructor count, the parameter count and the inductive member index.
This is a sufficient instance of check_eq_type in the pinned kernel.

The member slot has the corresponding quotient kind, name digest, universe
count, no value and admission rank q. Its closed type t must hash to the
fixed template digest T_i. Check(t,S) strictly below q types every constant
occurrence in this Pi/application template. Thus each referenced Q0, Q1
or E is available at a lower rank, even if two local slots denote one address.
The template fixes the result sort and its syntactic dependencies. The `adm-quot-lift`
rule also reads `ConstType(k,1,type(k))` strictly below q at the pinned `Quot.mk` address,
with the constructor slot kind. This dependency is not mentioned in the lift type. The member and
its type must carry the empty axiom-set digest. Eq has an axiom-free
block and the only other references are earlier quotient members with the
same empty set. The rule publishes Address(c)=Q_i, ConstType(c,n_i,t) and
Admitted(c) at q and the corresponding export core. Soundness follows by
projecting the selected member from the unique package the kernel installs
over this Eq, identifying declarations by address as in DESIGN section 5.5. No certificate field selects a template other than by its
fixed rule and corresponding slot kind.

Each quotient import opening has the corresponding quotient slot kind.
It binds its name, address Q_i, u=n_i, T_i and empty axiom set, and hashes
the core in the ordinary import chain with info hash(INFO_QUOT [n_i]; T_i).
A type binding checks Digest(type(c))=T_i and gives ConstType at rank zero.
check-const instantiates this type at exactly n_i levels. There is no value.

For red-quot-lift and red-quot-ind, Spine(e)=(const(c,us),args).
For lift use i=2 and m=5. For ind use i=3 and m=4. Both head slots must have the indicated quotient member kind. Address(c)=Q_i and ConstType(c,n_i,type(c))
has smaller rank. Split args as a prefix of exactly m arguments, the major,
then a possibly empty tail, with m=5 for lift and m=4 for ind. The function
is entry 3 of the prefix, counting from zero. Require strictly smaller
Red(major,mk) unless the two expression IDs agree. Spine(mk) must be
(const(k,vs),ctor_args) with exactly three arguments and last entry x.
Require Address(k)=Q_1 and smaller-rank ConstType(k,1,type(k)).
The result is Apps(app(function,x),tail).

On a well-typed eliminator application, the major has type Q0.{u} α r.
By subject reduction the exposed constructor has a type convertible to the major’s type. Its
saturated constructor type is Q0.{u'} α' r'. The row opens entries 0 and 1 of both argument arrays and requires
smaller DefEq premises between the corresponding carriers and relations.
It takes the first universe from the eliminator (the prefix of its two
levels for lift, its sole level for ind), and requires a smaller LvlEqA
premise comparing this singleton with the constructor levels. Identical
IDs discharge the corresponding optional premise. These premises directly
certify the conversions needed by the formal equation. Hence x can be passed to the function expecting α. The C++ kernel
does not request these separate conversion premises.

**Argued differences from the kernel.** The certificate is stricter in two
places. Reduction explicitly certifies carrier and relation conversion and
carrier-universe equality. Admission pins the Eq block with two parameters,
while the kernel checks the Eq interface without that separate parameter-count
requirement. For the major, the kernel uses weak-head normalization. The row
accepts any lower-ranked Red exposing the required saturated Quot.mk.
Congruence transports that reduction through the eliminator application and
its tail. The explicit conversions justify the constructor step at the
original carrier, relation and universe.
For lift, the equation returns f x at β. For ind, the fourth argument h
takes x to a proof of the motive applied to Q1 α r x, convertible to the
motive applied to the original major. Both proofs inhabit that proposition,
so proof irrelevance gives the equality in the formal target. quot.h performs exactly these two head steps and
reapplies the same trailing arguments in order. check-const has already
fixed the universe arities whenever the input is well typed.

## 10. Batch boundary

At equal typed openings, substitute the producer's finite catalog derivation
for the consumer's rank-zero judgment leaf. The interpretation preserves
structural locals and the two pieces' valid declaration interfaces at each
address. Ranks witness local decreases; the composed tree needs only
well-foundedness. Ordinary rule checks apply identically to both provider
sources. After substitution there is a finite catalog derivation with local slot witnesses and no judgment assumptions. DESIGN §8.14.3 gives the induction and the separate conditions for realizing it in a single store. Only declarations may remain in a published root.

**Declaration import rows** (section 8.11). Each row looks up `Slot(c, kind, u, t, v)`, holds a core and its
opened fields (address, info, axiom-set digest, and the info's fields per `docs/hashing.md`), and
is absorbed into the `imports` chain. It provides `ConstType(c) = (u, t)` at rank 0 only if it
binds `Digest(t)` to the info's type digest, and `ConstValue(c) = v` at rank 0 only if the kind is
definition and it binds `Digest(v)` to the info's value digest. A multiplicity is non-zero only if
the corresponding binding is made (the flags are columns, constrained as in section 8.2,
condition 3). The kind is fixed by the info's tag.

**Declaration export rows.** Each looks up `Admitted(c)`, binds `Digest(t)` (and `Digest(v)` for definitions
and opaque constants) and the axiom-set digest, computes address, info, and core per
`docs/hashing.md`, and feeds the core to the export tree.

**Soundness.** A batch proof shows: if every imported core is valid, every exported core is valid.
Import rows provide exactly the facts the imported info states, about expressions whose digests
match it; export rows hash exactly the admitted content.

**Judgment occurrences.** A judgment import takes a typed opening
as in section 14.3. Compute the open digest of each actual operand.
At an fvar read its level and carried type from that same node and recurse
on that type. Authenticate public slots including projection owners in the
transitive traversal. Require lbr=0 on expression operands. The same hash
works for every copy with that structure. Check, Infer and Red preserve
structural support by section 4. Derivability of the imported judgment entails this invariant. The boundary authenticates the structural operands and their slots. A positive-rank export uses its ordinary catalog provider. Neither replay nor K computes support sets (DESIGN §8.14.4, decision 98).

```
import-J: live judgment occurrence; complete checked opening for J(args);
          absorb its core at this occurrence ==> J(args) @0
export-J: complete checked opening for J(args); J(args) @r with r>0
          ==> its core at the selected export position
```

Only the active legal kind provides a message and every such provider is
absorbed, even with repeated cores. A judgment occurrence provides no slot or
admission fact. A local positive-rank row must consume strictly smaller
ranks, including 0 for imported judgments. Export checks the full tuple
at the specified rank. A single discriminator chooses declaration or judgment
at each import and each export. The two branches share one order and the
existing public hashes. Apply DESIGN.md 8.14's batch-wide block exclusion and
public slot constraints in the checker and K. Check imported facts against
the rank-zero declaration basis even when ordinary rules would not have
looked up a constant (e.g. beta with an unused constant argument).

## 11. Normal forms

No rule needs a term to be in normal form or to be stuck. Every use of `Red` asks for a positive
head shape: `F` to `pi` (`check-app`, `infer-app`, `defeq-eta`), a type's sort to `sort l`
(`check-lam`, `check-pi`, `check-let`, admission, `defeq-irrel`, projections, field formation),
a type to an application of a given head (projections, `red-iota-k`, `eta-major`, `defeq-unit`),
a major premise or projection target to a constructor application (`red-iota`, `red-proj`), an
operand to a literal (`red-nat-add`), a telescope cursor to a `pi` or its terminal to a `sort` or
a block member application (`open-tele-snoc`, `adm-family`, `family-hyps-*`), or one side towards
the other (`defeq-red`). Each shape, once reached, is kept by every further head step, so a prover stops
reducing as soon as the shape appears. Definitional equality is certified only when it holds; the
kernel's failure paths (stuck terms, lazy-delta giving up) never need a certificate. Level
comparisons are complete without normal forms (section 5).

## 12. Coverage review

Against `src/kernel/type_checker.cpp` as read at Lean `cc15f31` and lean4lean's `IsDefEq`. "Search" means the step only guides the kernel's search; it is not a
rule of the theory and vlean needs none.

| Kernel step | vlean |
|---|---|
| `infer_fvar`, `infer_constant`, `infer_lambda`, `infer_pi`, `infer_app`, `infer_let`, `check` | typing rules, section 6 |
| `infer_constant`: unsafe or partial constants in safe declarations | not needed: such constants have no address (section 5.5) |
| `check_level`, undeclared universe parameters | `lpb <= u` at admission |
| `ensure_sort_core`, `ensure_pi_core` | optional `Red` premises to `sort` and `pi` |
| `is_prop` | the `zero` attribute (`normalizes_to_zero`) of `l` after `Red` to `sort l`; the level node `zero` in `stuck-rec-one` and `defeq-red-ev`, section 7.4 |
| `whnf_core`: beta, `let` | `red-beta`, `red-zeta` |
| `whnf_fvar`: let-bound free variables | not needed: `let` substitutes its value (decision 17) |
| `unfold_definition`, `is_delta` | `red-delta`; theorems are not unfolded (divergence, section 5.5); pinned primitives only by `red-delta-nat-*`, section 7.4 |
| `is_def_eq_core`: `quick_is_def_eq`, caches, `lazy_delta_reduction` order, hints | search; `whnf_core` before every comparison by `Shape` and `Normal`, section 7.4 |
| `is_def_eq_binding` | `defeq-lam`, `defeq-pi` |
| `is_def_eq_app`, `is_def_eq_args` | `defeq-app` (one argument per step), `defeq-app-ev` with `NatSafe` and `Normal` evidence, section 7.4 |
| constants with equal levels; sorts | `defeq-const`, `defeq-sort` |
| `is_def_eq_proof_irrel` | `defeq-irrel` |
| `try_eta_expansion` | `defeq-eta` |
| `Bool.true` eager check | search (`defeq-red` and `defeq-red-ev` cover it) |
| failure caches, success cache (union-find) | search; the union-find's transitivity is not available (open question 4) |
| `infer_proj`, `reduce_proj`, `lazy_delta_proj_reduction`, `try_unfold_proj_app` | `check-proj`, `infer-proj`, `red-proj`, `defeq-proj` |
| `reduce_recursor` (`inductive_reduce_rec`, `to_cnstr_when_K`, `to_cnstr_when_structure`) | `red-iota`, `red-iota-k`, `red-iota-eta`, section 7.2; `Stuck` of recursor and quotient applications, section 7.4 |
| `try_eta_struct`, `is_def_eq_unit_like` | `defeq-struct`, `defeq-unit`, section 8 |
| `infer_lit` | `check-nat`, `check-string`, `infer-nat`, `infer-string`, section 6.1 |
| `is_def_eq_offset`, `nat_lit_to_constructor` | `red-nat-zero`, `red-nat-succ`, section 7.1 |
| `reduce_bin_nat_pred` for `Nat.ble` | `red-nat-ble-{true,false}`, section 7.1 |
| `reduce_bin_nat_op` for `Nat.add` | `red-nat-add`, section 7.1 |
| `reduce_nat` for unary `Nat.succ` | `red-nat-succ-lit`, section 7.1 |
| `reduce_bin_nat_pred` for `Nat.beq` | `red-nat-beq-{true,less,greater}`, section 7.1 |
| `reduce_bin_nat_op`, `reduce_pow`, and shifts | sub, mul, div, mod, gcd, pow, land, lor, xor, shiftLeft and shiftRight rules, section 7.1 |
| `reduce_nat` returning no result; `reduce_nat` before delta in `whnf` and `lazy_delta_reduction` | `Stuck`, `red-delta-nat-*`, `NatSafe`, `defeq-red-ev`, `defeq-app-ev`, `defeq-delta-nat`, `red-iota-succ`, section 7.4 |
| `m_eager_reduce` around `infer_app`'s comparison for `eagerReduce _ _` | the `DefEq` mode: `check-app` (mode 1), `check-app-open` (mode 0), section 7.4 |
| `try_string_lit_expansion`, String literal majors in iota and projection | `defeq-string`, `red-iota-string` and `red-proj-string` |
| quotient reduction (`quot_reduce_rec`) | `red-quot-lift` and `red-quot-ind`, section 9.4 |
| `add_inductive` and `elim_nested_inductive_fn` (`inductive.cpp`) | admission, sections 9.1 to 9.3 |
| `mdata` | permitted wrappers erased after the export position check (hashing section 4) |

Every kernel step without a rule here is search, or is one of the uncovered steps of section 13.
lean4lean's `IsDefEq` constructors map as follows: `bvar` to `check-fvar`; `symm` to `defeq-symm`;
`sortDF`, `constDF`, `appDF`, `lamDF`, `forallEDF`
to the congruence and typing rules; `defeqDF` to the optional `DefEq` and `Red` premises of typing
rules; `beta`, `eta`, `proofIrrel` to their rules; `extra` to `red-delta`, the iota rules, and
`red-nat-add`. Its general `trans` has no counterpart (decision 16): chaining through `Red`
covers the transitivity the kernel's algorithm uses, but it does not translate an arbitrary
lean4lean derivation that uses `trans`. Completeness relative to the kernel therefore rests on the
kernel's algorithm, which reaches every equality it accepts by reductions and congruences (the
tracer checks this empirically), not on a translation of lean4lean derivations.

## 13. Not covered

- Open: whether `Infer` facts are worth keeping separate from `Check` facts or should be derived
  only through `infer-check` and the `Infer` forms the eta and irrelevance rules need.

## 14. Certificate field schemas

The normative machine-readable field inventory is [`rule-fields.json`](rule-fields.json).
`vlean_cert::schema::catalog()` embeds that exact file so the tracer, reference checker, and
trace generation use one inventory. The tables below render its complete inventory.
Certificates carry no version; a certificate must be replayed with the catalogue it was emitted
for. No rule is reference-only: the schema flag `reference_only` is a mechanism (the proving
entry point refuses a certificate with such a rule) that marks no rule.
This specifies witness transport, not a new rule calculus or an AIR DSL. Sections 2 to 10 still
define rule validity. Field-shape validation alone does not establish a derivation.

Every base field in a row is required, including when its value could be recovered from a store.
No other base fields are allowed. Type codes below distinguish store id spaces: `E` expression,
`L` level, `EA` expression array, `LA` level array, `C` slot, `AX` axiom set, and `N` natural.
Those fields use `Field::Integer(u64)`. A single digest (`D`) uses `Field::Digest([u32; 8])`
and an ordered vector of digests (`Ds`) uses `Field::Digests(Vec<[u32; 8]>)`. Id-space
membership, canonical digest limbs, integer bounds, and store relationships are checked by the
reference checker and the circuit.
Primes in the paper are `_prime`. Case matters (`A`, `a`, `S`, `s` are distinct).

The **ranked premises** column is ordered: its entry at index `i` is carried by the integer
field `premise_i_rank`. Both judgments and constant facts count. Structural facts, store lookups,
and inequalities do not. `? (x=y)` means this premise is omitted exactly when the ids of those
two fields are equal; its rank key must then be absent. Indices stay fixed, leaving gaps when a
premise is omitted. Repeated constant-fact ranks, such as red-delta's two `q` values, must agree
as a semantic check. A ranked row has `RuleInstance.rank = Some(r)` (admission uses `q`); an
unranked row has `None`. Admission's rank must equal its slot's admitted rank.

Named intermediate objects have these precise meanings:

- `args` is the explicit singleton expression array used by `Inst`/`Abs`, and `nil` its explicit
  empty prefix. In check/infer-app and red-beta it is `snoc(nil,a)`; in check/infer-let and
  red-zeta, `snoc(nil,v)`; in check/infer-lam and check/infer-pi, `snoc(nil,x)`; in defeq-lam,
  defeq-pi and defeq-eta, `snoc(nil,z)`. Repeated uses in one rule share that array id.
- `succ_l` is the level node `succ l` in check/infer-sort. `sort_u`, `sort_v`, `sort_l` are
  expression nodes `sort u`, `sort v`, `sort l`. `imax_uv` is `LIMaxS(u, v)`, the kernel's
  `mk_imax`, in check/infer-pi. All are ids, not descriptions to be matched by content search.
- `zero` is an explicit zero level where the display had an inline zero in a premise. Fixed
  numeric zero offsets are literals, not store references.
- `tail` is the discarded snoc entry in get-prev/lget-prev. In abs-hit/abs-keep, the source is
  `e = fvar(fv_level,A)`; abs-hit's result is `e_prime = bvar(k+j)`. In red-delta the unnamed
  constant type is `t`. Axioms have no value field in the admission rule schema.
- `as` in spine-head is an explicit nil expression array. In spine-app, `as` is the spine of
  `f`, and `as_prime = snoc(as,a)`. In linsta-nil, both `vs` and `vs_prime` are explicit nil
  level arrays, possibly with distinct ids. No schema relies on a canonical id for an empty node.

All abbreviated families are expanded as follows; each resulting rule is listed separately:

- `lget-last`/`lget-prev` are get-last/get-prev over level arrays; their entry fields are levels.
- `linstl-*` is the unambiguous
  spelling for level instantiation (the paper's `linst-param` is `linstl-param`), distinct from
  expression `linst-*`. linstl-zero preserves zero; linstl-param looks up `LGet(us,i)=u`;
  linstl-succ/max/imax recurse over the corresponding children and rebuild the same constructor;
  linstl-skip preserves the input when `lpb=0`.
- `linsta-nil` maps nil to nil. In linsta-snoc, `vs=lsnoc(p,u)`, `vs_prime=lsnoc(p_prime,u_prime)`,
  `LInstA(p,us)=p_prime`, and `LInstL(u,us)=u_prime`.
- For linst-app/lam/pi/let, recursively apply `LInst(_,us)` to each named child and rebuild the
  same expression constructor from the `_prime` children. For inst-app/lam/pi/let use
  `Inst(_,s,k)` on ordinary children and `Inst(b,s,k+1)` on a lam/pi/let body. For
  abs-app/lam/pi/let use `Abs(_,s,d,k)` and `Abs(b,s,d,k+1)` respectively. The let type is `A`,
  value `v`, body `b`; app children are `f,a`; lam/pi children are `A,b`. Every result node is
  `e_prime`. The preconditions of section 1 apply even to shortcuts.
- infer-fvar/sort/const replace Check by Infer. infer-app uses Infer(f,F) and the optional
  reduction of F, with no argument typing/equality premises. infer-lam keeps the fresh variable,
  opening and abstraction but only Infer(b_prime,B_prime). infer-pi replaces both Check premises
  by Infer, retaining their optional reductions. infer-let keeps only opening and Infer(b_prime,T).
- defeq-pi is defeq-lam over pi nodes, with the same opening, freshness and optional premises.
  adm-opaque and adm-thm use adm-def's typing premises; adm-thm appends its proposition-level
  premise at index 4. None exposes ConstValue except adm-def.
- `digest`, `ldigest`, `ladigest` instantiate the three total structural digest computations of
  section 3.7 with the stated inputs/output. They are named function relations: the reference
  checker recomputes them and the circuit opens them with per-constructor digest AIRs
  (`DESIGN.md` section 11.7). Digest of a free variable is undefined. Their output `D` must match
  `docs/hashing.md`.

Boundary data is already typed: import rows are `Certificate.imports` and export rows are
`Certificate.exports`, not duplicate entries in `rules`. There are no `import` or `export` rule names in the rule inventory.
Store attributes and the axiom-set merge AIR likewise introduce no rule names.

### 14.1 Rule inventory

The conclusion and premise strings use the paper notation for human reference. They are not
parsed as a DSL; the inventory's field names/types and premise order/omission guards are consumed
by the shared schema API. Validity checks implement sections 2 to 10.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `get-last` | EA: `a, p`; E: `e`; N: `i` | `Get(a,i)=e` | — |
| `get-prev` | EA: `a, p`; E: `e, tail`; N: `i` | `Get(a,i)=e` | — |
| `ind-member-nil` | EA: `block`; C: `c` | `Member(c,block)=0` | — |
| `ind-member-snoc` | E: `entry`; EA: `block, p`; N: `bit, inner`; C: `c, t` | `Member(c,block)=bit` | — |
| `lget-last` | LA: `a, p`; L: `e`; N: `i` | `LGet(a,i)=e` | — |
| `lget-prev` | LA: `a, p`; L: `e, tail`; N: `i` | `LGet(a,i)=e` | — |
| `linstl-skip` | L: `l`; LA: `us` | `LInstL(l,us)=l` | — |
| `linstl-param` | L: `l, u`; LA: `us`; N: `i` | `LInstL(l,us)=u` | — |
| `linstl-zero` | L: `l`; LA: `us` | `LInstL(l,us)=l` | — |
| `linstl-succ` | L: `l, a, a_prime, l_prime`; LA: `us` | `LInstL(l,us)=l_prime` | — |
| `linstl-max` | L: `l, a, b, a_prime, b_prime, l_prime`; LA: `us` | `LInstL(l,us)=l_prime` | — |
| `linstl-imax` | L: `l, a, b, a_prime, b_prime, l_prime`; LA: `us` | `LInstL(l,us)=l_prime` | — |
| `linsta-nil` | LA: `vs, us, vs_prime` | `LInstA(vs,us)=vs_prime` | — |
| `linsta-snoc` | LA: `vs, p, us, p_prime, vs_prime`; L: `u, u_prime` | `LInstA(vs,us)=vs_prime` | — |
| `linst-skip` | E: `e`; LA: `us` | `LInst(e,us)=e` | — |
| `linst-sort` | E: `e, e_prime`; L: `l, l_prime`; LA: `us` | `LInst(e,us)=e_prime` | — |
| `linst-const` | E: `e, e_prime`; C: `c`; LA: `vs, vs_prime, us` | `LInst(e,us)=e_prime` | — |
| `linst-app` | E: `e, f, a, f_prime, a_prime, e_prime`; LA: `us` | `LInst(e,us)=e_prime` | — |
| `linst-lam` | E: `e, A, b, A_prime, b_prime, e_prime`; LA: `us` | `LInst(e,us)=e_prime` | — |
| `linst-pi` | E: `e, A, b, A_prime, b_prime, e_prime`; LA: `us` | `LInst(e,us)=e_prime` | — |
| `linst-proj` | E: `e, e_prime, x, x_prime`; LA: `us`; C: `c`; N: `i` | `LInst(e,us)=e_prime` | — |
| `linst-let` | E: `e, A, v, b, A_prime, v_prime, b_prime, e_prime`; LA: `us` | `LInst(e,us)=e_prime` | — |
| `linsts-skip` | E: `e`; LA: `us` | `LInstS(e,us)=e` | — |
| `linsts-sort` | E: `e, e_prime`; L: `l, l_prime`; LA: `us` | `LInstS(e,us)=e_prime` | — |
| `linsts-const` | E: `e, e_prime`; C: `c`; LA: `vs, vs_prime, us` | `LInstS(e,us)=e_prime` | — |
| `linsts-app` | E: `e, f, a, f_prime, a_prime, e_prime`; LA: `us` | `LInstS(e,us)=e_prime` | — |
| `linsts-lam` | E: `e, A, b, A_prime, b_prime, e_prime`; LA: `us` | `LInstS(e,us)=e_prime` | — |
| `linsts-pi` | E: `e, A, b, A_prime, b_prime, e_prime`; LA: `us` | `LInstS(e,us)=e_prime` | — |
| `linsts-proj` | E: `e, e_prime, x, x_prime`; LA: `us`; C: `c`; N: `i` | `LInstS(e,us)=e_prime` | — |
| `linsts-let` | E: `e, A, v, b, A_prime, v_prime, b_prime, e_prime`; LA: `us` | `LInstS(e,us)=e_prime` | — |
| `linstls-skip` | L: `l`; LA: `us` | `LInstLS(l,us)=l` | — |
| `linstls-param` | L: `l, u`; LA: `us`; N: `i` | `LInstLS(l,us)=u` | — |
| `linstls-succ` | L: `l, a, a_prime, l_prime`; LA: `us` | `LInstLS(l,us)=l_prime` | — |
| `linstls-max` | L: `l, a, b, a_prime, b_prime, l_prime`; LA: `us` | `LInstLS(l,us)=l_prime` | — |
| `linstls-imax` | L: `l, a, b, a_prime, b_prime, l_prime`; LA: `us` | `LInstLS(l,us)=l_prime` | — |
| `linstas-nil` | LA: `vs, us, vs_prime` | `LInstAS(vs,us)=vs_prime` | — |
| `linstas-snoc` | LA: `vs, p, us, p_prime, vs_prime`; L: `u, u_prime` | `LInstAS(vs,us)=vs_prime` | — |
| `loffset-base` | L: `l` | `LOffset(l)=(l,0)` | — |
| `loffset-succ` | L: `l, a, base`; N: `k` | `LOffset(l)=(base,k+1)` | — |
| `lmax-explicit` | L: `a, b, out, base_a, base_b`; N: `ka, kb` | `LMaxS(a,b)=out` | — |
| `lmax-same` | L: `a` | `LMaxS(a,a)=a` | — |
| `lmax-zero-l` | L: `a, b` | `LMaxS(a,b)=b` | — |
| `lmax-zero-r` | L: `a, b` | `LMaxS(a,b)=a` | — |
| `lmax-absorb-r` | L: `a, b, x, y` | `LMaxS(a,b)=b` | — |
| `lmax-absorb-l` | L: `a, b, x, y` | `LMaxS(a,b)=a` | — |
| `lmax-offset` | L: `a, b, out, base`; N: `ka, kb` | `LMaxS(a,b)=out` | — |
| `lmax-plain` | L: `a, b, out, base_a, base_b`; N: `ka, kb, d_base, d_al, d_ar, d_bl, d_br` | `LMaxS(a,b)=out` | — |
| `limax-pos` | L: `a, b, out` | `LIMaxS(a,b)=out` | — |
| `limax-zero-r` | L: `a, b` | `LIMaxS(a,b)=b` | — |
| `limax-zero-l` | L: `a, b` | `LIMaxS(a,b)=b` | — |
| `limax-one-l` | L: `a, b, z` | `LIMaxS(a,b)=b` | — |
| `limax-same` | L: `a` | `LIMaxS(a,a)=a` | — |
| `limax-plain` | L: `a, b, out`; N: `d` | `LIMaxS(a,b)=out` | — |
| `llt-offset` | L: `a, b, base`; N: `ka, kb` | `LLt(a,b)` | — |
| `llt-zero` | L: `a, b, x, y`; N: `ka, kb` | `LLt(a,b)` | — |
| `llt-max` | L: `a, b, x, y`; N: `ka, kb` | `LLt(a,b)` | — |
| `llt-imax` | L: `a, b, x, y`; N: `ka, kb` | `LLt(a,b)` | — |
| `llt-param` | L: `a, b, x, y`; N: `ka, kb, i, j` | `LLt(a,b)` | — |
| `llt-lhs` | L: `a, b, x, y, p, q, p_prime, q_prime`; N: `ka, kb` | `LLt(a,b)` | — |
| `llt-rhs` | L: `a, b, x, y, p, q, q_prime`; N: `ka, kb` | `LLt(a,b)` | — |
| `lflat-leaf` | L: `t` | `LFlat(t,t)` | — |
| `lflat-l` | L: `m, a, b, t` | `LFlat(m,t)` | — |
| `lflat-r` | L: `m, a, b, t` | `LFlat(m,t)` | — |
| `lnorm-atom` | L: `l, r`; N: `k` | `LNorm(l)=l` | — |
| `lnorm-imax` | L: `l, r, a, b, a_prime, b_prime, m, base, n`; N: `k, km` | `LNorm(l)=n` | — |
| `lnorm-max` | L: `l, r, n, first`; LA: `args`; N: `k, maxoff` | `LNorm(l)=n` | — |
| `lnorm-arg` | L: `r, t, nt, x` | `LArg(r,x)` | — |
| `lnlist-one` | L: `r, x, base, out`; LA: `args, nil`; N: `k, kx` | `LNList(r,k,args)=(out,x,kx)` | — |
| `lnlist-snoc` | L: `r, x, base, xs, y, base_y, o, out`; LA: `args, p`; N: `k, kx, ky, m, maxoff` | `LNList(r,k,args)=(out,x,maxoff)` | — |
| `ldom-max` | L: `m, a, b`; LA: `args` | `LDom(m,args)` | — |
| `ldom-leaf` | L: `t, nt`; LA: `args` | `LDom(t,args)` | — |
| `ldomn-max` | L: `m, a, b`; LA: `args` | `LDomN(m,args)` | — |
| `ldomn-leaf` | L: `a, x, base_a, base_x`; LA: `args`; N: `i, ka, kx` | `LDomN(a,args)` | — |
| `inst-skip` | E: `e`; EA: `s`; N: `k` | `Inst(e,s,k)=e` | — |
| `inst-var` | E: `e, x`; EA: `s`; N: `k, i` | `Inst(e,s,k)=x` | — |
| `abs-skip` | E: `e`; EA: `s`; N: `d, k` | `Abs(e,s,d,k)=e` | — |
| `abs-hit` | E: `e, A, e_prime`; EA: `s`; N: `d, k, j, fv_level` | `Abs(e,s,d,k)=e_prime` | — |
| `abs-keep` | E: `e, A`; EA: `s`; N: `d, k, fv_level` | `Abs(e,s,d,k)=e` | — |
| `inst-app` | E: `e, f, a, f_prime, a_prime, e_prime`; EA: `s`; N: `k` | `Inst(e,s,k)=e_prime` | — |
| `inst-lam` | E: `e, A, b, A_prime, b_prime, e_prime`; EA: `s`; N: `k` | `Inst(e,s,k)=e_prime` | — |
| `inst-pi` | E: `e, A, b, A_prime, b_prime, e_prime`; EA: `s`; N: `k` | `Inst(e,s,k)=e_prime` | — |
| `inst-proj` | E: `e, e_prime, x, x_prime`; EA: `s`; C: `c`; N: `i, k` | `Inst(e,s,k)=e_prime` | — |
| `inst-let` | E: `e, A, v, b, A_prime, v_prime, b_prime, e_prime`; EA: `s`; N: `k` | `Inst(e,s,k)=e_prime` | — |
| `abs-app` | E: `e, f, a, f_prime, a_prime, e_prime`; EA: `s`; N: `d, k` | `Abs(e,s,d,k)=e_prime` | — |
| `abs-lam` | E: `e, A, b, A_prime, b_prime, e_prime`; EA: `s`; N: `d, k` | `Abs(e,s,d,k)=e_prime` | — |
| `abs-pi` | E: `e, A, b, A_prime, b_prime, e_prime`; EA: `s`; N: `d, k` | `Abs(e,s,d,k)=e_prime` | — |
| `abs-proj` | E: `e, e_prime, x, x_prime`; EA: `s`; C: `c`; N: `d, i, k` | `Abs(e,s,d,k)=e_prime` | — |
| `abs-let` | E: `e, A, v, b, A_prime, v_prime, b_prime, e_prime`; EA: `s`; N: `d, k` | `Abs(e,s,d,k)=e_prime` | — |
| `lparams-nil` | LA: `us`; N: `start` | `LevelParams(us,start)` | — |
| `lparams-snoc` | L: `u`; LA: `p, us`; N: `start` | `LevelParams(us,start)` | — |
| `occurs-app` | E: `a, b, e`; EA: `block`; N: `bit, left, right` | `Occurs(e,block)=bit` | — |
| `occurs-const` | E: `e`; EA: `block`; N: `bit`; C: `c` | `Occurs(e,block)=bit` | — |
| `occurs-lam` | E: `a, b, e`; EA: `block`; N: `bit, left, right` | `Occurs(e,block)=bit` | — |
| `occurs-leaf` | E: `e`; EA: `block` | `Occurs(e,block)=0` | — |
| `occurs-proj` | E: `e, x`; EA: `block`; N: `bit` | `Occurs(e,block)=bit` | — |
| `occurs-let` | E: `a, b, e, v`; EA: `block`; N: `bit, left, right, value` | `Occurs(e,block)=bit` | — |
| `occurs-pi` | E: `a, b, e`; EA: `block`; N: `bit, left, right` | `Occurs(e,block)=bit` | — |
| `spine-app` | E: `e, f, a, h`; EA: `as, as_prime` | `Spine(e)=(h,as_prime)` | — |
| `spine-head` | E: `e`; EA: `as` | `Spine(e)=(e,as)` | — |
| `digest` | E: `e`; D: `D` | `Digest(e)=D` | — |
| `ldigest` | L: `l`; D: `D` | `LDigest(l)=D` | — |
| `ladigest` | LA: `us`; D: `D` | `LADigest(us)=D` | — |
| `lz-zero` | L: `l` | `LZero(l)` | — |
| `lz-max` | L: `l, a, b` | `LZero(l)` | — |
| `lz-imax` | L: `l, a, b` | `LZero(l)` | — |
| `lp-succ` | L: `l, a` | `LPos(l)` | — |
| `lp-max-l` | L: `l, a, b` | `LPos(l)` | — |
| `lp-max-r` | L: `l, a, b` | `LPos(l)` | — |
| `lp-imax` | L: `l, a, b` | `LPos(l)` | — |
| `geq-eq` | L: `u, v, n` | `LvlLeq(u,0,v,0)` @r | — |
| `geq-zero` | L: `u, v, n2` | `LvlLeq(u,0,v,0)` @r | — |
| `geq-max-r` | L: `u, v, n1, n2, a, b` | `LvlLeq(u,0,v,0)` @r | 0: `LvlLeq(a,0,n1,0)`; 1: `LvlLeq(b,0,n1,0)` |
| `geq-max-l` | L: `u, v, n1, n2, a, b, c` | `LvlLeq(u,0,v,0)` @r | 0: `LvlLeq(n2,0,c,0)` |
| `geq-imax-r` | L: `u, v, n1, n2, a, b` | `LvlLeq(u,0,v,0)` @r | 0: `LvlLeq(a,0,n1,0)`; 1: `LvlLeq(b,0,n1,0)` |
| `geq-imax-l` | L: `u, v, n1, n2, a, b` | `LvlLeq(u,0,v,0)` @r | 0: `LvlLeq(n2,0,b,0)` |
| `geq-offset` | L: `u, v, n1, n2, b1, b2`; N: `k1, k2` | `LvlLeq(u,0,v,0)` @r | — |
| `geq-succ` | L: `u, v, n1, n2, b1, b2`; N: `k` | `LvlLeq(u,0,v,0)` @r | 0: `LvlLeq(b2,0,b1,0)` |
| `lvleqa-nil` | LA: `us, vs` | `LvlEqA(us,vs)` @r | — |
| `lvleqa-snoc` | LA: `us, vs, p, p_prime`; L: `u, v, n` | `LvlEqA(us,vs)` @r | 0: `LvlEqA(p,p_prime)` |
| `check-fvar` | E: `e, A`; N: `d` | `Check(e,A)` @r | — |
| `check-string` | E: `e, T, t`; C: `c, nat_zero, nat_succ, string_of_list, list_nil, list_cons, char_of_nat`; LA: `us` | `Check(e,T)` @r | 0: `ConstType(c)=(0,t)`; 1: `ConstType(nat_zero)=(0,Slot[nat_zero].type)`; 2: `ConstType(nat_succ)=(0,Slot[nat_succ].type)`; 3: `ConstType(string_of_list)=(0,Slot[string_of_list].type)`; 4: `ConstType(list_nil)=(1,Slot[list_nil].type)`; 5: `ConstType(list_cons)=(1,Slot[list_cons].type)`; 6: `ConstType(char_of_nat)=(0,Slot[char_of_nat].type)` |
| `check-nat` | E: `e, T, t`; C: `c, nat_zero, nat_succ`; LA: `us` | `Check(e,T)` @r | 0: `ConstType(c)=(0,t)`; 1: `ConstType(nat_zero)=(0,Slot[nat_zero].type)`; 2: `ConstType(nat_succ)=(0,Slot[nat_succ].type)` |
| `check-sort` | E: `e, T`; L: `l, succ_l` | `Check(e,T)` @r | — |
| `check-const` | E: `e, t, T`; C: `c`; LA: `us`; N: `n` | `Check(e,T)` @r | 0: `ConstType(c)=(n,t)` |
| `check-app` | E: `e, f, a, F, P, A, B, A_prime, R`; EA: `args, nil` | `Check(e,R)` @r | 0: `Check(f,F)`; 1: `Red(F,P)` ? (`F=P`); 2: `Check(a,A_prime)`; 3: `DefEq(A_prime,A,1)` ? (`A_prime=A`) |
| `check-app-open` | E: `e, f, a, F, P, A, B, A_prime, R`; EA: `args, nil` | `Check(e,R)` @r | 0: `Check(f,F)`; 1: `Red(F,P)` ? (`F=P`); 2: `Check(a,A_prime)`; 3: `DefEq(A_prime,A,0)` ? (`A_prime=A`) |
| `check-lam` | E: `e, A, b, S, sort_u, x, b_prime, B_prime, B, P`; L: `u`; EA: `args, nil`; N: `d` | `Check(e,P)` @r | 0: `Check(A,S)`; 1: `Red(S,sort_u)` ? (`S=sort_u`); 2: `Check(b_prime,B_prime)` |
| `check-let` | E: `e, A, v, b, S, sort_u, V, b_prime, T`; L: `u`; EA: `args, nil` | `Check(e,T)` @r | 0: `Check(A,S)`; 1: `Red(S,sort_u)` ? (`S=sort_u`); 2: `Check(v,V)`; 3: `DefEq(V,A,0)` ? (`V=A`); 4: `Check(b_prime,T)` |
| `check-pi` | E: `e, A, b, S, sort_u, x, b_prime, S_prime, sort_v, T`; L: `u, v, imax_uv`; EA: `args, nil`; N: `d` | `Check(e,T)` @r | 0: `Check(A,S)`; 1: `Red(S,sort_u)` ? (`S=sort_u`); 2: `Check(b_prime,S_prime)`; 3: `Red(S_prime,sort_v)` ? (`S_prime=sort_v`) |
| `infer-fvar` | E: `e, A`; N: `d` | `Infer(e,A)` @r | — |
| `infer-string` | E: `e, T, t`; C: `c, nat_zero, nat_succ, string_of_list, list_nil, list_cons, char_of_nat`; LA: `us` | `Infer(e,T)` @r | 0: `ConstType(c)=(0,t)`; 1: `ConstType(nat_zero)=(0,Slot[nat_zero].type)`; 2: `ConstType(nat_succ)=(0,Slot[nat_succ].type)`; 3: `ConstType(string_of_list)=(0,Slot[string_of_list].type)`; 4: `ConstType(list_nil)=(1,Slot[list_nil].type)`; 5: `ConstType(list_cons)=(1,Slot[list_cons].type)`; 6: `ConstType(char_of_nat)=(0,Slot[char_of_nat].type)` |
| `infer-nat` | E: `e, T, t`; C: `c, nat_zero, nat_succ`; LA: `us` | `Infer(e,T)` @r | 0: `ConstType(c)=(0,t)`; 1: `ConstType(nat_zero)=(0,Slot[nat_zero].type)`; 2: `ConstType(nat_succ)=(0,Slot[nat_succ].type)` |
| `infer-sort` | E: `e, T`; L: `l, succ_l` | `Infer(e,T)` @r | — |
| `infer-const` | E: `e, t, T`; C: `c`; LA: `us`; N: `n` | `Infer(e,T)` @r | 0: `ConstType(c)=(n,t)` |
| `infer-app` | E: `e, f, a, F, P, A, B, R`; EA: `args, nil` | `Infer(e,R)` @r | 0: `Infer(f,F)`; 1: `Red(F,P)` ? (`F=P`) |
| `infer-lam` | E: `e, A, b, x, b_prime, B_prime, B, P`; EA: `args, nil`; N: `d` | `Infer(e,P)` @r | 0: `Infer(b_prime,B_prime)` |
| `infer-let` | E: `e, A, v, b, b_prime, T`; EA: `args, nil` | `Infer(e,T)` @r | 0: `Infer(b_prime,T)` |
| `infer-pi` | E: `e, A, b, S, sort_u, x, b_prime, S_prime, sort_v, T`; L: `u, v, imax_uv`; EA: `args, nil`; N: `d` | `Infer(e,T)` @r | 0: `Infer(A,S)`; 1: `Red(S,sort_u)` ? (`S=sort_u`); 2: `Infer(b_prime,S_prime)`; 3: `Red(S_prime,sort_v)` ? (`S_prime=sort_v`) |
| `infer-check` | E: `e, T` | `Infer(e,T)` @r | 0: `Check(e,T)` |
| `check-proj` | E: `e, x, S, family, head, ctor_ty, shifted, T`; EA: `params, indices, type_args, fields, args`; C: `c, k`; LA: `us`; N: `i, nf, rec, u` | `Check(e,T)` @r | 0: `Check(x,S)`; 1: `Red(S,family)` ? (`S=family`); 2: `IndData(c, parameter_count, index_count, 1, rec)`; 3: `CtorData(k, parameter_count, nf)`; 4: `ConstType(k)=(u,ctor_ty)`; 5: `ProjResult(c,x,family,shifted,args,parameter_count,T)`; 6: `ConstType(c)=(u,Slot[c].type)`; 7: `ProjectionGuard(c,k,us,len(params),i)` |
| `infer-proj` | E: `e, x, S, family, head, ctor_ty, shifted, T`; EA: `params, indices, type_args, fields, args`; C: `c, k`; LA: `us`; N: `i, nf, rec, u` | `Infer(e,T)` @r | 0: `Infer(x,S)`; 1: `Red(S,family)` ? (`S=family`); 2: `IndData(c, parameter_count, index_count, 1, rec)`; 3: `CtorData(k, parameter_count, nf)`; 4: `ConstType(k)=(u,ctor_ty)`; 5: `ProjResult(c,x,family,shifted,args,parameter_count,T)`; 6: `ConstType(c)=(u,Slot[c].type)`; 7: `ProjectionGuard(c,k,us,len(params),i)` |
| `proj-cursor-nil` | E: `cursor, t, x`; EA: `args`; C: `c`; N: `np, prop` | `ProjCursor(c,x,np,prop,t,args,cursor)` @r | — |
| `proj-cursor-param` | E: `A, arg, body, cursor, init, t, x`; EA: `args, one, p`; C: `c`; N: `np, prop` | `ProjCursor(c,x,np,prop,t,args,cursor)` @r | 0: `ProjCursor(c,x,np,prop,t,p,init)` |
| `proj-cursor-field` | E: `A, arg, body, cursor, init, t, x`; EA: `args, one, p`; C: `c`; N: `np, prop` | `ProjCursor(c,x,np,prop,t,args,cursor)` @r | 0: `ProjCursor(c,x,np,prop,t,p,init)` |
| `proj-cursor-proof` | E: `A, S, arg, body, cursor, init, sort, t, x`; L: `l`; EA: `args, one, p`; C: `c`; N: `np, prop` | `ProjCursor(c,x,np,prop,t,args,cursor)` @r | 0: `ProjCursor(c,x,np,prop,t,p,init)`; 1: `Infer(A,S)`; 2: `Red(S,sort)` ? (`S=sort`) |
| `proj-result-data` | E: `S, T, cursor, family, sort, t, x`; L: `l`; EA: `args`; C: `c`; N: `np` | `ProjResult(c,x,family,t,args,np,T)` @r | 0: `Infer(family,S)`; 1: `Red(S,sort)` ? (`S=sort`); 2: `ProjCursor(c,x,np,0,t,args,cursor)` |
| `proj-result-proof` | E: `S, S_field, T, cursor, family, sort, sort_field, t, x`; L: `l, l_field`; EA: `args`; C: `c`; N: `np` | `ProjResult(c,x,family,t,args,np,T)` @r | 0: `Infer(family,S)`; 1: `Red(S,sort)` ? (`S=sort`); 2: `ProjCursor(c,x,np,1,t,args,cursor)`; 3: `Infer(T,S_field)`; 4: `Red(S_field,sort_field)` ? (`S_field=sort_field`) |
| `red-nat-ble-true` | E: `A, B, a, b, e, e_prime, f, gap, op, result_type, t, a_whnf, b_whnf`; C: `c, result_slot` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `ConstType(result_slot)=(0,result_type)`; 4: `Red(A,a_whnf)` ? (`A=a_whnf`); 5: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `red-nat-ble-false` | E: `A, B, a, b, e, e_prime, f, gap, op, result_type, t, a_whnf, b_whnf`; C: `c, result_slot` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `ConstType(result_slot)=(0,result_type)`; 4: `Red(A,a_whnf)` ? (`A=a_whnf`); 5: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `red-nat-zero` | E: `e, e_prime, t`; C: `c` | `Red(e,e_prime)` @r | 0: `ConstType(c)=(0,t)` |
| `red-nat-succ` | E: `e, e_prime, head, one, pred, t`; C: `c` | `Red(e,e_prime)` @r | 0: `ConstType(c)=(0,t)` |
| `red-nat-succ-lit` | E: `e, e_prime, head, one, pred, a, t, a_whnf`; C: `c, nat_zero` | `Red(e,e_prime)` @r | 0: `ConstType(c)=(0,t)`; 1: `Red(a,a_whnf)` ? (`a=a_whnf`); 2: `Red(pred,a_whnf)` ? (`pred=a_whnf`); 3: `ConstType(nat_zero)=(0,Slot[nat_zero].type)` |
| `red-nat-beq-true` | E: `A, B, a, b, e, e_prime, f, op, result_type, t, a_whnf, b_whnf`; C: `c, result_slot` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `ConstType(result_slot)=(0,result_type)`; 4: `Red(A,a_whnf)` ? (`A=a_whnf`); 5: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `red-nat-beq-less` | E: `A, B, a, b, e, e_prime, f, gap, op, result_type, t, a_whnf, b_whnf`; C: `c, result_slot` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `ConstType(result_slot)=(0,result_type)`; 4: `Red(A,a_whnf)` ? (`A=a_whnf`); 5: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `red-nat-beq-greater` | E: `A, B, a, b, e, e_prime, f, gap, op, result_type, t, a_whnf, b_whnf`; C: `c, result_slot` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `ConstType(result_slot)=(0,result_type)`; 4: `Red(A,a_whnf)` ? (`A=a_whnf`); 5: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `red-nat-sub` | E: `A, B, a, b, e, e_prime, f, op, t, a_whnf, b_whnf`; C: `c` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `Red(A,a_whnf)` ? (`A=a_whnf`); 4: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `red-nat-sub-trunc` | E: `A, B, a, b, e, e_prime, f, gap, op, t, a_whnf, b_whnf`; C: `c` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `Red(A,a_whnf)` ? (`A=a_whnf`); 4: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `nat-product-start` | E: `a, b, v`; N: `i` | `NatProductPrefix(a,b,i,v)` | — |
| `nat-product-step` | E: `a, b, u, v`; N: `da, i` | `NatProductPrefix(a,b,i,v)` | — |
| `nat-product-inner-start` | E: `b, u, v`; N: `da` | `NatProductInner(b,u,v,da,0,0)` | — |
| `nat-product-inner-step` | E: `b, u, v`; N: `ah, al, bh, bl, bridge, carry, cross_hi, cross_lo, da, db, du, dv, j, next` | `NatProductInner(b,u,v,da,j+1,next)` | — |
| `nat-product-complete` | E: `a, b, v`; N: `swap` | `NatProduct(a,b,v)` | — |
| `nat-product-small` | E: `a, b, v`; N: `ah, al, bh, bl, bridge, cross_hi, cross_lo, da, db, dv` | `NatProduct(a,b,v)` | — |
| `red-nat-mul` | E: `A, B, a, b, e, e_prime, f, op, t, a_whnf, b_whnf`; C: `c` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `Red(A,a_whnf)` ? (`A=a_whnf`); 4: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `red-nat-div` | E: `A, B, a, b, e, e_prime, f, gap, op, product, q, rem, t, a_whnf, b_whnf`; C: `c` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `Red(A,a_whnf)` ? (`A=a_whnf`); 4: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `red-nat-div-zero` | E: `A, B, a, b, e, e_prime, f, op, t, a_whnf, b_whnf`; C: `c` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `Red(A,a_whnf)` ? (`A=a_whnf`); 4: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `red-nat-mod` | E: `A, B, a, b, e, e_prime, f, gap, op, product, q, rem, t, a_whnf, b_whnf`; C: `c` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `Red(A,a_whnf)` ? (`A=a_whnf`); 4: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `red-nat-mod-zero` | E: `A, B, a, b, e, e_prime, f, op, t, a_whnf, b_whnf`; C: `c` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `Red(A,a_whnf)` ? (`A=a_whnf`); 4: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `red-nat-gcd-left` | E: `A, B, a, b, e, e_prime, f, op, t, u, ua, v, vb, x, y, a_whnf, b_whnf`; C: `c` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `Red(A,a_whnf)` ? (`A=a_whnf`); 4: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `red-nat-gcd-right` | E: `A, B, a, b, e, e_prime, f, op, t, u, ua, v, vb, x, y, a_whnf, b_whnf`; C: `c` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `Red(A,a_whnf)` ? (`A=a_whnf`); 4: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `red-nat-land` | E: `A, B, a, b, e, e_prime, f, op, t, a_whnf, b_whnf`; C: `c` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `Red(A,a_whnf)` ? (`A=a_whnf`); 4: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `red-nat-lor` | E: `A, B, a, b, e, e_prime, f, op, t, a_whnf, b_whnf`; C: `c` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `Red(A,a_whnf)` ? (`A=a_whnf`); 4: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `red-nat-xor` | E: `A, B, a, b, e, e_prime, f, op, t, a_whnf, b_whnf`; C: `c` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `Red(A,a_whnf)` ? (`A=a_whnf`); 4: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `nat-logic-nil` | E: `a, b, v`; N: `kind` | `NatLogic(a,b,v,kind,0)` | — |
| `nat-logic-step` | E: `a, b, v`; N: `da, db, dv, i, kind` | `NatLogic(a,b,v,kind,i+1)` | — |
| `red-nat-pow-base` | E: `A, B, a, b, e, e_prime, f, op, t, a_whnf, b_whnf`; C: `c`; N: `da, hi, lo` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `Red(A,a_whnf)` ? (`A=a_whnf`); 4: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `red-nat-pow` | E: `A, B, a, b, e, e_prime, f, op, t, a_whnf, b_whnf`; C: `c`; N: `hi, lo, words` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `Red(A,a_whnf)` ? (`A=a_whnf`); 4: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `nat-power-zero` | E: `a, v` | `NatPower(a,0,0,v)` | — |
| `nat-power-odd` | E: `a, sq, u, v`; N: `carry, hi, lo, prev_hi, prev_lo` | `NatPower(a,lo,hi,v)` | — |
| `nat-power-even` | E: `a, u, v`; N: `carry, hi, lo, prev_hi, prev_lo` | `NatPower(a,lo,hi,v)` | — |
| `red-nat-shift-left` | E: `A, B, a, b, e, e_prime, f, op, t, a_whnf, b_whnf`; C: `c`; N: `carry, hi, lo, q, s, words` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `Red(A,a_whnf)` ? (`A=a_whnf`); 4: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `red-nat-shift-right` | E: `A, B, a, b, e, e_prime, f, op, t, a_whnf, b_whnf`; C: `c`; N: `carry, hi, lo, q, s` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `Red(A,a_whnf)` ? (`A=a_whnf`); 4: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `red-nat-shift-left-zero` | E: `A, B, a, b, e, e_prime, f, op, t, a_whnf, b_whnf`; C: `c` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `Red(A,a_whnf)` ? (`A=a_whnf`); 4: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `red-nat-shift-right-zero` | E: `A, B, a, b, e, e_prime, f, op, t, a_whnf, b_whnf`; C: `c`; N: `carry, hi, lo` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `Red(A,a_whnf)` ? (`A=a_whnf`); 4: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `nat-shift-nil` | E: `a, v`; N: `dir, q, s` | `NatShift(a,v,q,s,dir,0)` | — |
| `nat-shift-left` | E: `a, v`; N: `ah, al, bh, bl, da, db, dv, i, q, s` | `NatShift(a,v,q,s,0,i+1)` | — |
| `nat-shift-right` | E: `a, v`; N: `ah, al, bh, bl, da, db, dv, i, q, s` | `NatShift(a,v,q,s,1,i+1)` | — |
| `red-nat-add` | E: `A, B, a, b, e, e_prime, f, op, t, a_whnf, b_whnf`; C: `c` | `Red(e,e_prime)` @r | 0: `Red(a,a_whnf)` ? (`a=a_whnf`); 1: `Red(b,b_whnf)` ? (`b=b_whnf`); 2: `ConstType(c)=(0,t)`; 3: `Red(A,a_whnf)` ? (`A=a_whnf`); 4: `Red(B,b_whnf)` ? (`B=b_whnf`) |
| `stuck-fvar` | E: `head, w`; EA: `args` | `Stuck(w)=1` @r | — |
| `stuck-const` | E: `head, w`; EA: `args`; LA: `us`; C: `c` | `Stuck(w)=1` @r | — |
| `stuck-succ` | E: `head, m, v, w`; C: `c`; N: `m_neutral` | `Stuck(w)=0` @r | 0: `Red(v,m)` ? (`v=m`); 1: `Stuck(m)=m_neutral` |
| `stuck-proj` | E: `head, m, w, x`; EA: `args`; C: `c`; N: `i` | `Stuck(w)=1` @r | 0: `Red(x,m)` ? (`x=m`); 1: `Stuck(m)=1` |
| `stuck-rec` | E: `head, m, major, w, family, family_head, major_type`; EA: `args, before_major, indices, prefix, tail, through_major, family_args`; LA: `us, ls`; C: `r, I`; N: `nc, ni, np, recursive` | `Stuck(w)=1` @r | 0: `RecData(r, prefix_count, index_count)`; 1: `Red(major,m)` ? (`major=m`); 2: `Stuck(m)=1`; 3: `Infer(major,major_type)`; 4: `Red(major_type,family)` ? (`major_type=family`); 5: `IndData(I)=(np,ni,nc,recursive)` |
| `stuck-rec-one` | E: `w, head, major, m, major_type, family, family_head, S, sort_l`; EA: `args, prefix, indices, before_major, through_major, tail, family_args`; C: `r, I, k`; LA: `us, ls`; N: `np, ni, nc, recursive, nf, structure`; L: `l` | `Stuck(w)=1` @r | 0: `RecData(r, prefix_count, index_count)`; 1: `Red(major,m)` ? (`major=m`); 2: `Stuck(m)=1`; 3: `Infer(major,major_type)`; 4: `Red(major_type,family)` ? (`major_type=family`); 5: `IndData(I)=(np,ni,nc,recursive)`; 6: `CtorData(k, np, nf)`; 7: `Infer(family,S)` if `structure`; 8: `Red(S,sort_l)` ? (`S=sort_l`) |
| `stuck-rec-opaque` | E: `w, head, major, m, m_head`; EA: `args, prefix, indices, before_major, through_major, tail, m_args`; C: `r`; LA: `us`; N: `np, k, thm, m_stuck` | `Stuck(w)=1` @r | 0: `RecData(r, prefix_count, index_count)`; 1: `Red(major,m)` ? (`major=m`); 2: `Stuck(m)=1` if `m_stuck`; 3: `RecK(r, np)` if `k` |
| `stuck-quot` | E: `w, head, major, m`; EA: `args, prefix, through_major, tail`; C: `c`; LA: `us`; N: `n` | `Stuck(w)=1` @r | 0: `Red(major,m)` ? (`major=m`); 1: `Stuck(m)=n` |
| `nat-safe-red` | E: `e, w` | `NatSafe(e,w)` @r | 0: `Red(e,w)` |
| `nat-safe-stuck` | E: `e, head, w` | `NatSafe(e,w)` @r | 0: `Stuck(e)=0` |
| `shape-const` | E: `e, head`; EA: `args`; C: `c`; LA: `us` | `Shape(e)` | — |
| `shape-other` | E: `e, head`; EA: `args` | `Shape(e)` | — |
| `normal-shape` | E: `e`; N: `l` | `Normal(e,l)` @r | — |
| `normal-stuck` | E: `e`; N: `l, n` | `Normal(e,l)` @r | 0: `Stuck(e)=n` |
| `normal-partial-rec` | E: `e, head`; N: `l, np, ni`; EA: `args`; C: `c`; LA: `us` | `Normal(e,l)` @r | 0: `RecData(c, np, ni)` |
| `normal-partial-quot` | E: `e, head`; N: `l`; EA: `args`; C: `c`; LA: `us` | `Normal(e,l)` @r | — |
| `normal-proj` | E: `e, head, x, x_head`; N: `l, i`; EA: `args, x_args`; C: `s` | `Normal(e,l)` @r | 0: `Normal(x,1)` |
| `red-proj` | E: `e, x, major, head, e_prime`; EA: `args`; C: `c, k`; N: `i, j, np, nf, rec` | `Red(e,e_prime)` @r | 0: `Red(x,major)` ? (`x=major`); 1: `CtorData(k,np,nf)`; 2: `IndData(c,np,0,1,rec)` |
| `red-beta` | E: `e, f, a, A, b, e_prime`; EA: `args, nil` | `Red(e,e_prime)` @r | — |
| `red-zeta` | E: `e, A, v, b, e_prime`; EA: `args, nil` | `Red(e,e_prime)` @r | — |
| `red-delta` | E: `e, v, t, e_prime`; C: `c`; LA: `us`; N: `n` | `Red(e,e_prime)` @r | 0: `ConstValue(c)=v`; 1: `ConstType(c)=(n,t)` |
| `red-delta-nat-left` | E: `a, b, e, e_prime, f, f_prime, op, t, v, w`; C: `c`; N: `n` | `Red(e,e_prime)` @r | 0: `ConstValue(c)=v`; 1: `ConstType(c)=(0,t)`; 2: `Red(a,w)` ? (`a=w`); 3: `Stuck(w)=n` |
| `red-delta-nat-right` | E: `A, a, a_whnf, b, e, e_prime, f, f_prime, op, t, v, w`; C: `c`; N: `n` | `Red(e,e_prime)` @r | 0: `ConstValue(c)=v`; 1: `ConstType(c)=(0,t)`; 2: `Red(a,a_whnf)` ? (`a=a_whnf`); 3: `Red(A,a_whnf)` ? (`A=a_whnf`); 4: `Red(b,w)` ? (`b=w`); 5: `Stuck(w)=n` |
| `red-iota` | E: `e, e_prime, head, major, major_reduced, ctor_head, rhs, rhs_shifted, prefix_app, field_app, rec_tail`; EA: `args, prefix, indices, before_major, through_major, tail, ctor_args, ctor_prefix, fields`; C: `r, k, family_slot`; LA: `us`; N: `j, ordinal, certificate` | `Red(e,e_prime)` @r | 0: `RecData(r, prefix_count, index_count)`; 1: `Red(major,major_reduced)` ? (`major=major_reduced`); 2: `CtorData(k,len(ctor_prefix),len(fields))`; 3: `ConstType(r)=(len(us),Slot[r].type)`; 4: `IotaCertificate(r,us,before_major,k,family_slot,levels(ctor_head),ctor_prefix,ctor_args,indices,premise_2_rank)` if `certificate`, otherwise `FormerPositive(family_slot)` |
| `red-iota-succ` | E: `e, e_prime, head, major, major_reduced, ctor_head, rhs, rhs_shifted, prefix_app, field_app, major_safe, rec_tail`; EA: `args, prefix, indices, before_major, through_major, tail, ctor_args, ctor_prefix, fields`; C: `r, k, family_slot`; LA: `us`; N: `j, ordinal, certificate` | `Red(e,e_prime)` @r | 0: `RecData(r, prefix_count, index_count)`; 1: `Red(major,major_reduced)` ? (`major=major_reduced`); 2: `NatSafe(major_reduced,major_safe)`; 3: `CtorData(k,len(ctor_prefix),len(fields))`; 4: `ConstType(r)=(len(us),Slot[r].type)`; 5: `IotaCertificate(r,us,before_major,k,family_slot,levels(ctor_head),ctor_prefix,ctor_args,indices,premise_3_rank)` if `certificate`, otherwise `FormerPositive(family_slot)` |
| `red-iota-k` | E: `e, e_prime, head, major, major_reduced, ctor_head, rhs, rhs_shifted, prefix_app, field_app, major_type, family, family_head, rec_tail, major_sort_ty, major_sort`; EA: `args, prefix, indices, before_major, through_major, tail, ctor_args, ctor_prefix, fields, family_args, family_indices`; C: `r, k, family_slot`; LA: `us`; N: `j`; L: `major_level` | `Red(e,e_prime)` @r | 0: `RecData(r, prefix_count, index_count)`; 1: `RecK(r, parameter_count)`; 2: `Infer(major,major_type)`; 3: `Red(major_type,family)` ? (`major_type=family`); 4: `DefEq(major,major_reduced,1)` ? (`major=major_reduced`); 5: `CtorData(k,len(ctor_prefix),len(fields))`; 6: `ConstType(r)=(len(us),Slot[r].type)`; 7: `Infer(major_type,major_sort_ty)`; 8: `Red(major_sort_ty,major_sort)` ? (`major_sort_ty=major_sort`) |
| `red-iota-eta` | E: `e, e_prime, head, major, major_reduced, ctor_head, rhs, rhs_shifted, prefix_app, field_app, eta_target, rec_tail`; EA: `args, prefix, indices, before_major, through_major, tail, ctor_args, ctor_prefix, fields`; C: `r, k, family_slot`; LA: `us`; N: `j, ordinal, certificate` | `Red(e,e_prime)` @r | 0: `RecData(r, prefix_count, index_count)`; 1: `Red(major,eta_target)` ? (`major=eta_target`); 2: `EtaMajor(eta_target,major_reduced)`; 3: `Stuck(eta_target)=1`; 4: `CtorData(k,len(ctor_prefix),len(fields))`; 5: `ConstType(r)=(len(us),Slot[r].type)`; 6: `IotaCertificate(r,us,before_major,k,family_slot,levels(ctor_head),ctor_prefix,ctor_args,indices,premise_4_rank)` if `certificate`, otherwise `FormerPositive(family_slot)` |
| `red-app` | E: `e, f, a, f_prime, e_prime` | `Red(e,e_prime)` @r | 0: `Red(f,f_prime)` |
| `red-trans` | E: `e, e1, e2` | `Red(e,e2)` @r | 0: `Red(e,e1)`; 1: `Red(e1,e2)` |
| `defeq-symm` | E: `a, b`; N: `strict` | `DefEq(a,b,strict)` @r | 0: `DefEq(b,a,strict)` |
| `defeq-red` | E: `a, b, a_prime`; N: `strict` | `DefEq(a,b,strict)` @r | 0: `Red(a,a_prime)`; 1: `DefEq(a_prime,b,strict)` ? (`a_prime=b`) |
| `defeq-red-ev` | E: `a, b, a_prime, b_safe, P, S, sort_l, b_full`; N: `strict, b_normal, proof`; L: `l` | `DefEq(a,b,strict)` @r | 0: `Red(a,a_prime)`; 1: `DefEq(a_prime,b,strict)` ? (`a_prime=b`); 2: `NatSafe(b_full,b_safe)` ? (`b_full=b_safe`); 3: `Normal(b_full,2)` if `b_normal`; 4: `Normal(b,1)` if `proof`; 5: `Infer(b,P)` if `proof`; 6: `Infer(P,S)` if `proof`; 7: `Red(S,sort_l)` ? (`S=sort_l`); 8: `Red(b,b_full)` ? (`b=b_full`) |
| `defeq-app` | E: `a, b, f, x, g, y`; N: `strict` | `DefEq(a,b,strict)` @r | 0: `DefEq(f,g,strict)` ? (`f=g`); 1: `DefEq(x,y,strict)` ? (`x=y`) |
| `defeq-app-ev` | E: `a, b, f, x, g, y, a_safe, b_safe`; N: `strict, a_normal, b_normal` | `DefEq(a,b,strict)` @r | 0: `DefEq(f,g,strict)` ? (`f=g`); 1: `DefEq(x,y,strict)` ? (`x=y`); 2: `NatSafe(a,a_safe)` ? (`a=a_safe`); 3: `NatSafe(b,b_safe)` ? (`b=b_safe`); 4: `Normal(a,2)` if `a_normal`; 5: `Normal(b,2)` if `b_normal` |
| `defeq-delta-nat` | E: `a, b, a_prime, op, t, v, b_safe, b_full`; C: `c`; EA: `args`; N: `strict, b_normal` | `DefEq(a,b,strict)` @r | 0: `ConstValue(c)=v`; 1: `ConstType(c)=(0,t)`; 2: `DefEq(a_prime,b,strict)` ? (`a_prime=b`); 3: `NatSafe(b_full,b_safe)` ? (`b_full=b_safe`); 4: `Normal(b_full,2)` if `b_normal`; 5: `Red(b,b_full)` ? (`b=b_full`) |
| `defeq-lam` | E: `a, b, A, A_prime, s, t, z, s_prime, t_prime, U, V`; EA: `args, nil`; N: `d, strict` | `DefEq(a,b,strict)` @r | 0: `DefEq(A,A_prime,strict)` ? (`A=A_prime`); 1: `DefEq(s_prime,t_prime,strict)` ? (`s_prime=t_prime`); 2: `Check(s_prime,U)` ? (`s_prime=t_prime`); 3: `Check(t_prime,V)` ? (`s_prime=t_prime`); 4: `DefEq(U,V,0)` ? (`U=V`) |
| `defeq-pi` | E: `a, b, A, A_prime, s, t, z, s_prime, t_prime`; EA: `args, nil`; N: `d, strict` | `DefEq(a,b,strict)` @r | 0: `DefEq(A,A_prime,strict)` ? (`A=A_prime`); 1: `DefEq(s_prime,t_prime,strict)` ? (`s_prime=t_prime`) |
| `defeq-sort` | E: `a, b`; L: `u, v, n`; N: `strict` | `DefEq(a,b,strict)` @r | — |
| `defeq-const` | E: `a, b`; C: `c`; LA: `us, vs`; N: `strict` | `DefEq(a,b,strict)` @r | 0: `LvlEqA(us,vs)` |
| `defeq-eta` | E: `f_head, a, A, s, f, F, P, A_prime, B, z, y, s_prime, U, V`; EA: `f_args, args, nil`; N: `d, strict` | `DefEq(a,f,strict)` @r | 0: `Infer(f,F)`; 1: `Red(F,P)` ? (`F=P`); 2: `DefEq(A,A_prime,strict)` ? (`A=A_prime`); 3: `DefEq(s_prime,y,strict)` ? (`s_prime=y`); 4: `Normal(f,2)`; 5: `Check(s_prime,U)`; 6: `DefEq(U,V,0)` ? (`U=V`) |
| `defeq-irrel` | E: `a, b, P, S, sort_l, Q`; L: `l`; N: `strict` | `DefEq(a,b,strict)` @r | 0: `Infer(a,P)`; 1: `Infer(P,S)`; 2: `Red(S,sort_l)` ? (`S=sort_l`); 3: `Infer(b,Q)`; 4: `DefEq(P,Q,strict)` ? (`P=Q`); 5: `Normal(a,1)`; 6: `Normal(b,1)` |
| `defeq-proj` | E: `a, b, x, y`; C: `c`; N: `i, strict` | `DefEq(a,b,strict)` @r | 0: `DefEq(x,y,strict)` ? (`x=y`); 1: `Normal(a,1)`; 2: `Normal(b,1)` |
| `parameter-pairs-nil` | EA: `xs, ys` | `ParameterPairs(xs,ys)` @r | — |
| `parameter-pairs-snoc` | EA: `xs, ys, xp, yp`; E: `x, y` | `ParameterPairs(xs,ys)` @r | 0: `ParameterPairs(xp,yp)`; 1: `DefEq(x,y,0)` ? (`x=y`) |
| `former-positive` | C: `c`; N: `depth`; E: `tail`; L: `l` | `FormerPositive(c)` @r | 0: `ConstType(c)=(Slot[c].u,Slot[c].type)` |
| `projection-guard-former` | C: `c, k`; LA: `us`; N: `np, i, depth`; E: `tail`; L: `l` | `ProjectionGuard(c,k,us,np,i)` @r | — |
| `projection-guard-fields` | C: `c, k`; LA: `us`; N: `np, i`; E: `raw, cursor, A, S, sort`; L: `l` | `ProjectionGuard(c,k,us,np,i)` @r | 0: `FieldPrefix(raw,np,np+i,cursor)`; 1: `Infer(A,S)`; 2: `Red(S,sort)` ? (`S=sort`) |
| `field-prefix-start` | E: `raw`; N: `np` | `FieldPrefix(raw,np,0,raw)` @r | — |
| `field-prefix-param` | E: `raw, cursor, A, body, z, opened`; N: `np, d`; EA: `args, nil` | `FieldPrefix(raw,np,d+1,opened)` @r | 0: `FieldPrefix(raw,np,d,cursor)` |
| `field-prefix-independent` | E: `raw, cursor, A, body, z, opened`; N: `np, d`; EA: `args, nil` | `FieldPrefix(raw,np,d+1,opened)` @r | 0: `FieldPrefix(raw,np,d,cursor)` |
| `field-prefix-proof` | E: `raw, cursor, A, body, z, opened, S, sort`; N: `np, d`; EA: `args, nil`; L: `l` | `FieldPrefix(raw,np,d+1,opened)` @r | 0: `FieldPrefix(raw,np,d,cursor)`; 1: `Infer(A,S)`; 2: `Red(S,sort)` ? (`S=sort`) |
| `iota-certificate` | C: `r, k, family_slot`; LA: `us, ctor_levels, vs`; EA: `before_major, ctor_prefix, ctor_args, indices, domain_args, params, domain_indices`; E: `rec_instance, major_pi, domain, domain_head, ctor_instance, residual` | `IotaCertificate(r,us,before_major,k,family_slot,ctor_levels,ctor_prefix,ctor_args,indices,premise_0_rank)` @r | 0: `ConstType(k)=(len(vs),Slot[k].type)`; 1: `PeelArgs(0,rec_instance,before_major,major_pi)`; 2: `LevelEqArray(ctor_levels,vs)` ? (`ctor_levels=vs`); 3: `ParameterPairs(ctor_prefix,params)`; 4: `PeelArgs(1,ctor_instance,ctor_args,residual)` |
| `iota-certificate-indexed` | C: `r, k, family_slot`; LA: `us, ctor_levels, vs`; EA: `before_major, ctor_prefix, ctor_args, indices, domain_args, params, domain_indices, residual_args, residual_params, residual_indices`; E: `rec_instance, major_pi, domain, domain_head, ctor_instance, residual, residual_head` | `IotaCertificate(r,us,before_major,k,family_slot,ctor_levels,ctor_prefix,ctor_args,indices,premise_0_rank)` @r | 0: `ConstType(k)=(len(vs),Slot[k].type)`; 1: `PeelArgs(0,rec_instance,before_major,major_pi)`; 2: `LevelEqArray(ctor_levels,vs)` ? (`ctor_levels=vs`); 3: `ParameterPairs(ctor_prefix,params)`; 4: `PeelArgs(1,ctor_instance,ctor_args,residual)`; 5: `ParameterPairs(residual_indices,indices)` |
| `peel-start` | N: `checked`; E: `t`; EA: `args` | `PeelArgs(checked,t,args,t)` @r | — |
| `peel-step` | E: `t, x, cursor, A, body, opened`; EA: `args, p, args_one` | `PeelArgs(0,t,args,opened)` @r | 0: `PeelArgs(0,t,p,cursor)` |
| `peel-checked` | E: `t, x, cursor, A, body, opened, T`; EA: `args, p, args_one` | `PeelArgs(1,t,args,opened)` @r | 0: `PeelArgs(1,t,p,cursor)`; 1: `Check(x,T)`; 2: `DefEq(T,A,0)` ? (`T=A`) |
| `eta-fields-nil` | E: `a`; EA: `fields`; C: `c`; N: `exact` | `EtaFields(c,a,fields,exact)` @r | — |
| `eta-fields-snoc` | E: `a, proj, value`; C: `c`; EA: `fields, p`; N: `exact` | `EtaFields(c,a,fields,exact)` @r | 0: `EtaFields(c,a,p,exact)`; 1: `DefEq(proj,value,1)` ? (`proj=value`) |
| `defeq-struct` | E: `a_head, a, b, A, head, B, family, family_head`; EA: `a_args, params, fields, args, family_params`; C: `c, k`; N: `strict`; LA: `us, vs` | `DefEq(a,b,strict)` @r | 0: `Infer(a,A)`; 1: `Infer(b,B)`; 2: `DefEq(A,B,strict)` ? (`A=B`); 3: `IndData(c, parameter_count, 0, 1, 0)`; 4: `CtorData(k, parameter_count, field_count)`; 5: `EtaFields(c,a,fields,0)`; 6: `Normal(a,2)`; 7: `Normal(b,2)`; 8: `Red(A,family)` ? (`A=family`); 9: `LevelEqArray(us,vs)` ? (`us=vs`); 10: `ParameterPairs(params,family_params)` |
| `eta-major` | E: `A, a, b, family, family_head, head`; EA: `args, fields, params`; C: `c, k`; LA: `us` | `EtaMajor(a,b)` @r | 0: `Infer(a,A)`; 1: `Red(A,family)` ? (`A=family`); 2: `IndData(c, parameter_count, 0, 1, 0)`; 3: `CtorData(k, parameter_count, field_count)`; 4: `EtaFields(c,a,fields,1)`; 5: `EtaData(family)` |
| `eta-data` | E: `S, family, sort`; L: `l` | `EtaData(family)` @r | 0: `Infer(family,S)`; 1: `Red(S,sort)` ? (`S=sort`) |
| `defeq-unit` | E: `a_head, b_head, a, b, A, B, T, head`; EA: `a_args, b_args, params`; C: `c, k`; N: `strict, check_lambda` | `DefEq(a,b,strict)` @r | 0: `Infer(a,A)`; 1: `Red(A,T)` ? (`A=T`); 2: `IndData(c, parameter_count, 0, 1, 0)`; 3: `CtorData(k, parameter_count, 0)`; 4: `Infer(b,B)`; 5: `DefEq(T,B,strict)` ? (`T=B`); 6: `Normal(a,2)`; 7: `Normal(b,2)`; 8: `Check(b,B)` if `check_lambda` |
| `adm-axiom` | C: `c`; N: `u`; E: `t, S, sort_l`; L: `l`; AX: `ax` | `Admitted(c)` @r | 0: `Check(t,S)`; 1: `Red(S,sort_l)` ? (`S=sort_l`) |
| `adm-def` | C: `c`; N: `u`; E: `t, S, sort_l, v, V`; L: `l`; AX: `ax` | `Admitted(c)` @r | 0: `Check(t,S)`; 1: `Red(S,sort_l)` ? (`S=sort_l`); 2: `Check(v,V)`; 3: `DefEq(V,t,0)` ? (`V=t`) |
| `adm-thm` | C: `c`; N: `u`; E: `t, S, sort_l, v, V`; L: `l`; AX: `ax` | `Admitted(c)` @r | 0: `Check(t,S)`; 1: `Red(S,sort_l)` ? (`S=sort_l`); 2: `Check(v,V)`; 3: `DefEq(V,t,0)` ? (`V=t`) |
| `recursor-rule` | E: `actual, at_indices, expected, lhs, major, rec, rec_applied, reduct, rhs, rhs_shifted, rhs_tail`; EA: `binders, indices, prefix, reversed` | `RecursorRuleCheck(rec,prefix,indices,major,binders,rhs)` @r | 0: `Infer(lhs,expected)`; 1: `Infer(reduct,actual)`; 2: `DefEq(actual,expected,0)` ? (`actual=expected`) |
| `recursor-direct-rule` | E: `entry, major, rec, rhs, rhs_open`; EA: `binders, fields, indices, prefix`; N: `count, nfields` | `DirectRuleCheck(rec,entry,rhs,count,nfields)` @r | — |
| `adm-empty` | E: `rec_S`; C: `c, r`; N: `first` | `Admitted(c), Admitted(r), ConstType(c,u), ConstType(r,u+1)` @r | 0: `Check(rec_ty,rec_S)` |
| `adm-opaque` | C: `c`; N: `u`; E: `t, S, sort_l, v, V`; L: `l`; AX: `ax` | `Admitted(c)` @r | 0: `Check(t,S)`; 1: `Red(S,sort_l)` ? (`S=sort_l`); 2: `Check(v,V)`; 3: `DefEq(V,t,0)` ? (`V=t`) |
| `lam-prefix-nil` | E: `e, t` | `LamPrefix(t,e,0)=e` | — |
| `lam-prefix-step` | E: `e, e_body, t, t_body, tail`; N: `n` | `LamPrefix(t,e,n)=tail` | — |
| `bvar-app-nil` | E: `head`; N: `index` | `BvarApp(head,head,index,0)` | — |
| `bvar-app-snoc` | E: `e, f, head`; N: `index, n` | `BvarApp(e,head,index,n)` | — |
| `adm-direct` | E: `rec, rec_S`; EA: `ctors, rules`; LA: `levels`; C: `c, r`; N: `first` | `Admitted(c,r,ctors) and ConstType for each member` @r | 0: `Check(rec_ty,rec_S)` |
| `adm-direct-prop` | E: `rec, rec_S`; EA: `ctors, rules`; LA: `levels`; C: `c, r`; N: `first` | `Admitted(c,r,ctors) and ConstType for each member` @r | 0: `Check(rec_ty,rec_S)` |
| `nat-add-nil` | E: `a, b, sum` | `NatAdd(a,b,sum,0,0)` | — |
| `nat-add-snoc` | E: `a, b, sum`; N: `carry, da, db, ds, i, next` | `NatAdd(a,b,sum,i+1,next)` | — |
| `ctor-parent` | C: `c, k`; N: `i, j`; D: `root` | `CtorOf(k,c,j)` | — |
| `block-type` | C: `c`; N: `count, i, params, u`; D: `interfaces`; Ds: `specs` | `BlockType(root,u,params,count,i,c)` | — |
| `inductive-interfaces` | N: `admission`; D: `interfaces` | `Interface commitment for an inductive admission` | — |
| `pi-tail-nil` | E: `t` | `PiTail(t,0,t)` | — |
| `pi-tail-step` | E: `body, t, tail`; N: `n` | `PiTail(t,n,tail)` | — |
| `lam-tail-nil` | E: `t` | `LamTail(t,0,t)` | — |
| `lam-tail-step` | E: `body, t, tail`; N: `n` | `LamTail(t,n,tail)` | — |
| `nested-miss-head` | E: `e, head`; EA: `args, block` | `NestedMiss(e,block)` @r | — |
| `nested-miss-constant` | E: `e, head`; EA: `args, block`; C: `c` | `NestedMiss(e,block)` @r | — |
| `nested-site-short` | E: `e, head`; EA: `all, block`; C: `c`; N: `is_rec, nctors, ni, np` | `NestedMiss(e,block)` @r | 0: `IndData(c,np,ni,nctors,is_rec)` |
| `nested-site-clear` | E: `e, head`; EA: `all, block, indices, params`; C: `c`; N: `is_rec, nctors, ni, np` | `NestedMiss(e,block)` @r | 0: `IndData(c,np,ni,nctors,is_rec)` |
| `nested-site-replace` | E: `e, head`; EA: `all, block, indices, params`; C: `c`; N: `is_rec, nctors, ni, np` | `NestedSite(e,block,c,levels,params,indices)` @r | 0: `IndData(c,np,ni,nctors,is_rec)` |
| `ctor-field` | E: `A, S, self, sort_a`; L: `l_a, l_i`; EA: `block`; C: `c, k` | `CtorField(c,k,A)` @r | 0: `Check(A,S)`; 1: `Red(S,sort_a)` ? (`S=sort_a`); 2: `LvlLeq(l_a,0,l_i,0)` |
| `bldigest` | E: `e`; EA: `block`; D: `D` | `BlockDigest(e,block)=D` | — |
| `ind-args-base` | EA: `block, params` | `IndArgs(params,params,block)` | — |
| `ind-args-snoc` | E: `x`; EA: `args, block, p, params` | `IndArgs(args,params,block)` | — |
| `ind-app` | E: `e, head, member`; EA: `args, block, params`; LA: `levels`; C: `c`; N: `i, nidx` | `IndApp(e,block,i,levels,params,nidx)` | — |
| `admission-span` | EA: `owner`; N: `first, last` | `AdmissionSpan(owner,first,last)` | — |
| `concat-nil` | EA: `a, b` | `Concat(a,b)=a` | — |
| `concat-snoc` | E: `x`; EA: `a, b, out, p, q` | `Concat(a,b)=out` | — |
| `apps-nil` | E: `f`; EA: `xs` | `Apps(f,xs)=f` | — |
| `apps-snoc` | E: `f, g, out, x`; EA: `p, xs` | `Apps(f,xs)=out` | — |
| `close-pi-nil` | E: `e`; EA: `xs` | `ClosePi(e,xs)=e` | — |
| `close-pi-snoc` | E: `A, body, e, out, wrapped, x`; EA: `args, nil, p, xs`; N: `d` | `ClosePi(e,xs)=out` | — |
| `close-lam-nil` | E: `e`; EA: `xs` | `CloseLam(e,xs)=e` | — |
| `close-lam-snoc` | E: `A, body, e, out, wrapped, x`; EA: `args, nil, p, xs`; N: `d` | `CloseLam(e,xs)=out` | — |
| `locals-after-nil` | EA: `xs`; N: `d` | `LocalsAfter(xs,d)` | — |
| `locals-after-snoc` | E: `x`; EA: `p, xs`; N: `d` | `LocalsAfter(xs,d)` | — |
| `adm-family-type` | E: `S, entry, sort`; EA: `block`; C: `c`; N: `i, last` | `FamilyType(block,c,last), ConstType(c,u,t)` @r | 0: `Check(t,S)`; 1: `Red(S,sort)` ? (`S=sort`) |
| `family-fields-nil` | L: `l`; EA: `block, domains, fields, result_indices` | `FamilyFields(block,fields,domains,result_indices,l)=1` @r | — |
| `family-fields-prop` | E: `A, S, sort, x`; L: `field_level, l`; EA: `block, domains, fields, p, previous_domains, result_indices`; N: `erasable, prefix_erasable, visible` | `FamilyFields(block,fields,domains,result_indices,l)=erasable` @r | 0: `FamilyFields(block,p,previous_domains,result_indices,l)=prefix_erasable`; 1: `Check(A,S)`; 2: `Red(S,sort)` ? (`S=sort`) |
| `family-fields-snoc` | EA: `block, p, fields, result_indices, domains, previous_domains`; E: `x, A, S, sort`; L: `l, field_level`; N: `visible, erasable, prefix_erasable` | `FamilyFields(block,fields,domains,result_indices,l)=erasable` @r | 0: `FamilyFields(block,p,previous_domains,result_indices,l)=prefix_erasable`; 1: `Check(A,S)`; 2: `Red(S,sort)` ? (`S=sort`); 3: `LvlLeq(field_level,0,l,0)` |
| `adm-family` | C: `c, r`; AX: `ax`; EA: `block, params, indices, full_indices, major_args, major_array, prefix, ctors, minors, rhses, rec_entries, motives, shared_params, domains`; E: `t_shifted, result_sort, ind_const, major_type, major, motive_sort, motive_tail, motive_ty, motive, at_major, conclusion, rec_body, rec_const, rec_applied, ind_entry, rec_entry, terminal, rec_S`; LA: `shifted, rec_levels`; L: `l, result_level, n`; N: `first, has_k, large, i, offset, ready` | `Admitted(c), Admitted(r)` @r | 0: `OpenTele(t_shifted,block,shared_params,0,len(params)+1,full_indices,domains,terminal)`; 1: `Red(terminal,result_sort)` ? (`terminal=result_sort`); 2: `Check(rec_ty,rec_S)` |
| `family-ctor` | C: `c, r, k`; AX: `ax`; EA: `block, params, prefix, fields, full_fields, result_indices, full_result_indices, hyps, calls, minor_binders, rhs_binders, ctors, minors, rhses, rec_entries, motives, param_domains, domains, full_domains, recursive_fields`; E: `ind_const, motive, rec_applied, S, sort, k_shifted, ctor_const, result, constructor, at_result, minor_result, minor_ty, minor, rhs_body, rhs_tail, rhs, ctor_entry, rec_const`; LA: `shifted`; L: `l`; N: `erasable, j, nidx, large, i, offset, is_rec, ready` | `Admitted(k), FamilyChain(block,r,j+1)` @r | 0: `Check(k_ty,S)`; 1: `Red(S,sort)` ? (`S=sort`); 2: `FamilyFields(block,fields,domains,result_indices,l)=erasable`; 3: `OpenTele(k_shifted,block,params,1,0,full_fields,full_domains,result)`; 4: `FamilyHyps(block,rec_entries,params,shifted,prefix,motives,min_depth,fields,domains,hyps,calls,recursive_fields)=is_rec` |
| `contains-nil` | E: `x`; EA: `xs` | `Contains(xs,x)=0` | — |
| `contains-snoc` | E: `tail, x`; EA: `p, xs`; N: `bit, inner` | `Contains(xs,x)=bit` | — |
| `family-hyps-nil` | EA: `block, params, fields, hyps, calls, rec_entries, prefix, motives, domains, recursive_fields`; N: `min_depth`; LA: `shifted` | `FamilyHyps(block,rec_entries,params,shifted,prefix,motives,min_depth,fields,domains,hyps,calls,recursive_fields)=0` @r | — |
| `family-hyps-plain` | EA: `block, params, fields, hyps, calls, previous_fields, rec_entries, prefix, motives, domains, previous_domains, recursive_fields, subject, nil`; N: `min_depth, prior_rec`; E: `x, domain`; LA: `shifted` | `FamilyHyps(block,rec_entries,params,shifted,prefix,motives,min_depth,fields,domains,hyps,calls,recursive_fields)=prior_rec` @r | 0: `FamilyHyps(block,rec_entries,params,shifted,prefix,motives,min_depth,previous_fields,previous_domains,hyps,calls,recursive_fields)=prior_rec` |
| `family-hyps-rec` | EA: `block, params, fields, hyps, calls, previous_fields, previous_hyps, previous_calls, args, recursive_indices, full_recursive_indices, rec_entries, prefix, motives, nil, domains, previous_domains, argument_domains, recursive_fields, subject, previous_recursive_fields`; N: `min_depth, nidx, target, prior_rec`; E: `x, h, hyp_ty, recur_call, domain, terminal, argument, motive_at_ix, hyp_body, rec_at_ix, call_body, ind_const, motive, rec_applied, cursor`; LA: `shifted` | `FamilyHyps(block,rec_entries,params,shifted,prefix,motives,min_depth,fields,domains,hyps,calls,recursive_fields)=1` @r | 0: `FamilyHyps(block,rec_entries,params,shifted,prefix,motives,min_depth,previous_fields,previous_domains,previous_hyps,previous_calls,previous_recursive_fields)=prior_rec`; 1: `OpenTele(domain,block,nil,0,0,args,argument_domains,cursor)`; 2: `Red(cursor,terminal)` ? (`cursor=terminal`) |
| `adm-family-block` | L: `l`; EA: `block, minors, motives, params, prefix, prefix_with_motives, rec_entries`; LA: `shifted`; AX: `ax`; N: `first, large, ready` | `BlockDone(block,first,last,family)` @r | — |
| `open-tele-nil` | E: `t`; EA: `xs, block, params, domains`; N: `raw, index_start` | `OpenTele(t,block,params,raw,index_start,xs,domains,t)` @r | — |
| `open-tele-snoc` | E: `t, cursor, pi, A, X, body, x, result, stripped, X_type, X_sort, A_type, A_sort`; EA: `p, xs, nil, args, block, params, domains, previous_domains`; N: `d, raw, shared, index_start, index_domain` | `OpenTele(t,block,params,raw,index_start,xs,domains,result)` @r | 0: `OpenTele(t,block,params,raw,index_start,p,previous_domains,cursor)`; 1: `Red(cursor,pi)` ? (`cursor=pi`); 2: `DefEq(A,X,0)` ? (`A=X`); 3: `Check(X,X_type)` ? (`A=X`); 4: `Red(X_type,X_sort)` ? (`X_type=X_sort`); 5: `Check(A,A_type)` if `index_domain`; 6: `Red(A_type,A_sort)` ? (`A_type=A_sort`) |
| `uniform-plain` | E: `e`; EA: `block, params`; LA: `levels` | `Uniform(e,block,params,levels)` | — |
| `uniform-target` | E: `e`; EA: `block, params`; LA: `levels`; N: `i` | `Uniform(e,block,params,levels)` | — |
| `uniform-app` | E: `a, b, e`; EA: `block, params`; LA: `levels` | `Uniform(e,block,params,levels)` | — |
| `uniform-lam` | E: `a, b, e`; EA: `block, params`; LA: `levels` | `Uniform(e,block,params,levels)` | — |
| `uniform-pi` | E: `a, b, e`; EA: `block, params`; LA: `levels` | `Uniform(e,block,params,levels)` | — |
| `uniform-proj` | E: `e, x`; LA: `levels`; EA: `block, params` | `Uniform(e,block,params,levels)` | — |
| `uniform-let` | E: `a, b, e, v`; EA: `block, params`; LA: `levels` | `Uniform(e,block,params,levels)` | — |
| `family-hyps-erased` | EA: `block, params, fields, hyps, calls, previous_fields, rec_entries, prefix, motives, args, nil, domains, previous_domains, argument_domains, recursive_fields, subject`; N: `min_depth, prior_rec`; E: `x, domain, cursor, terminal`; LA: `shifted` | `FamilyHyps(block,rec_entries,params,shifted,prefix,motives,min_depth,fields,domains,hyps,calls,recursive_fields)=1` @r | 0: `FamilyHyps(block,rec_entries,params,shifted,prefix,motives,min_depth,previous_fields,previous_domains,hyps,calls,recursive_fields)=prior_rec`; 1: `OpenTele(domain,block,nil,0,0,args,argument_domains,cursor)`; 2: `Red(cursor,terminal)` ? (`cursor=terminal`) |
| `annotation-leaf` | E: `e, h`; EA: `args` | `Annotation(e)=e` | — |
| `annotation-const` | E: `e, h`; EA: `args`; C: `c` | `Annotation(e)=e` | — |
| `annotation-step` | E: `e, h, inner, out`; EA: `args`; C: `c` | `Annotation(e)=out` | — |
| `array-occurs-nil` | EA: `block, xs` | `ArrayOccurs(xs,block)=0` | — |
| `array-occurs-snoc` | E: `e`; EA: `block, p, xs`; N: `bit, head, inner` | `ArrayOccurs(xs,block)=bit` | — |

| Rule | Fields | Conclusion | Earlier premises |
|---|---|---|---|
| `nested-copy-type` | E: `instance, out, shifted, t, tail`; EA: `args, params, reversed`; LA: `us`; C: `c`; N: `count, i, np, u`; D: `root` | `NestedCopy(c,c,us,args,params,out)` @r | 0: `ConstType(c)=(u,t)` |
| `nested-copy-ctor` | E: `instance, out, shifted, t, tail`; EA: `args, params, reversed`; LA: `us`; C: `c, k`; N: `count, i, j, np, u`; D: `root`; Ds: `member, specs` | `NestedCopy(c,k,us,args,params,out)` @r | 0: `ConstType(k)=(u,t)` |
| `nested-expand-leaf` | E: `e, out`; EA: `block, params, shadows, templates`; LA: `levels`; N: `after, before` | `NestedExpand(block,shadows,templates,params,levels,e,out,before,after)` @r | — |
| `nested-expand-const` | E: `e, out`; EA: `block, params, shadows, templates`; LA: `levels`; C: `c`; N: `after, before` | `NestedExpand(block,shadows,templates,params,levels,e,out,before,after)` @r | — |
| `nested-expand-shadow` | E: `e, entry, out, replacement`; EA: `block, params, shadows, templates`; LA: `levels`; C: `c, target`; N: `after, before, i` | `NestedExpand(block,shadows,templates,params,levels,e,out,before,after)` @r | — |
| `nested-expand-app` | E: `e, out, x, x_new, y, y_new`; EA: `block, params, shadows, templates`; LA: `levels`; N: `after, before, middle` | `NestedExpand(block,shadows,templates,params,levels,e,out,before,after)` @r | 0: `NestedMiss(e,block)`; 1: `NestedExpand(block,shadows,templates,params,levels,x,x_new,before,middle)`; 2: `NestedExpand(block,shadows,templates,params,levels,y,y_new,middle,after)` |
| `nested-expand-lam` | E: `e, out, x, x_new, y, y_new`; EA: `block, params, shadows, templates`; LA: `levels`; N: `after, before, middle` | `NestedExpand(block,shadows,templates,params,levels,e,out,before,after)` @r | 0: `NestedExpand(block,shadows,templates,params,levels,x,x_new,before,middle)`; 1: `NestedExpand(block,shadows,templates,params,levels,y,y_new,middle,after)` |
| `nested-expand-pi` | E: `e, out, x, x_new, y, y_new`; EA: `block, params, shadows, templates`; LA: `levels`; N: `after, before, middle` | `NestedExpand(block,shadows,templates,params,levels,e,out,before,after)` @r | 0: `NestedExpand(block,shadows,templates,params,levels,x,x_new,before,middle)`; 1: `NestedExpand(block,shadows,templates,params,levels,y,y_new,middle,after)` |
| `nested-expand-let` | E: `e, out, x, x_new, y, y_new, z, z_new`; EA: `block, params, shadows, templates`; LA: `levels`; N: `after, before, middle, next` | `NestedExpand(block,shadows,templates,params,levels,e,out,before,after)` @r | 0: `NestedExpand(block,shadows,templates,params,levels,x,x_new,before,middle)`; 1: `NestedExpand(block,shadows,templates,params,levels,y,y_new,middle,next)`; 2: `NestedExpand(block,shadows,templates,params,levels,z,z_new,next,after)` |
| `nested-expand-proj` | E: `e, out, x, x_new`; EA: `block, params, shadows, templates`; LA: `levels`; C: `owner`; N: `after, before, i` | `NestedExpand(block,shadows,templates,params,levels,e,out,before,after)` @r | 0: `NestedExpand(block,shadows,templates,params,levels,x,x_new,before,after)` |
| `nested-expand-reuse` | E: `abstracted, app, applied, e, entry, head, matched, out, probe, recipe, target_head`; EA: `args, block, indices, params, shadows, templates`; LA: `levels, us`; C: `c, target`; N: `after, before, i`; D: `D` | `NestedExpand(block,shadows,templates,params,levels,e,out,before,after)` @r | 0: `NestedSite(e,block,c,us,args,indices)` |
| `template-absent-nil` | EA: `templates`; N: `nparams`; D: `D` | `TemplateAbsent(templates,nparams,0,D)` | — |
| `template-absent-step` | E: `entry, tail`; EA: `templates`; N: `i, nparams`; D: `D, entry-digest` | `TemplateAbsent(templates,nparams,i+1,D)` | — |
| `nested-group-nil` | EA: `args, block, params, shadows, templates`; LA: `us`; N: `count, np, start, u`; D: `root` | `NestedTypeGroup(block,shadows,templates,params,args,us,start,u,np,count,root,0)` @r | — |
| `nested-group-step` | E: `app, entry, head, out, recipe`; EA: `args, block, params, shadows, templates`; LA: `us`; C: `source, target`; N: `count, i, np, start, u`; D: `root` | `NestedTypeGroup(block,shadows,templates,params,args,us,start,u,np,count,root,i+1)` @r | 0: `NestedTypeGroup(block,shadows,templates,params,args,us,start,u,np,count,root,i)`; 1: `NestedCopy(source,source,us,args,params,out)` |
| `nested-expand-new` | E: `abstracted, app, applied, e, entry, head, matched, out, probe, recipe, target_head`; EA: `args, block, indices, params, shadows, templates`; LA: `levels, us`; C: `c, target`; N: `after, before, count, i, np, position, u`; D: `D, root` | `NestedExpand(block,shadows,templates,params,levels,e,out,before,after)` @r | 0: `NestedSite(e,block,c,us,args,indices)`; 1: `NestedTypeGroup(block,shadows,templates,params,args,us,before,u,np,count,root,count)` |
| `nested-ctors-nil` | EA: `args, ctors, params, raw`; LA: `us`; C: `c` | `NestedCtorCopies(c,us,args,params,raw,ctors,0)` @r | — |
| `nested-ctors-step` | E: `entry, ty`; EA: `args, ctors, params, raw`; LA: `us`; C: `c, k`; N: `j` | `NestedCtorCopies(c,us,args,params,raw,ctors,j+1)` @r | 0: `NestedCtorCopies(c,us,args,params,raw,ctors,j)`; 1: `NestedCopy(c,k,us,args,params,ty)` |
| `nested-ctors-seal` | E: `app, head, recipe`; EA: `args, ctors, params, raw`; LA: `us`; C: `c`; N: `is_rec, nctors, ni, np` | `NestedCtorList(recipe,raw,ctors)` @r | 0: `IndData(c,np,ni,nctors,is_rec)`; 1: `NestedCtorCopies(c,us,args,params,raw,ctors,nctors)` |
| `nested-visit-nil` | E: `recipe`; EA: `block, ctor_recipes, local_sources, public_ctors, raw, shadow_ctors, shadows, source_ctors, templates`; LA: `levels`; C: `parent`; N: `np, offset, original, shadow_offset, start` | `NestedVisit(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,parent,raw,start,offset,original,shadow_offset,local_sources,recipe,0,start)` @r | — |
| `nested-visit-step` | E: `body, entry, new_ty, out, private_entry, recipe, source_entry, ty`; EA: `block, ctor_recipes, local_sources, params, public_ctors, raw, shadow_ctors, shadows, source_ctors, templates`; LA: `levels`; C: `k, original_ctor, parent`; N: `after, before, j, np, offset, original, shadow_offset, start, u` | `NestedVisit(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,parent,raw,start,offset,original,shadow_offset,local_sources,recipe,j+1,after)` @r | 0: `NestedVisit(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,parent,raw,start,offset,original,shadow_offset,local_sources,recipe,j,before)`; 1: `NestedExpand(block,shadows,templates,params,levels,body,out,before,after)`; 2: `ConstType(k)=(u,new_ty)` |
| `nested-scan-nil` | EA: `block, ctor_recipes, public_ctors, shadow_ctors, shadows, source_ctors, templates`; LA: `levels`; N: `np` | `NestedScan(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,0,0,0,0)` @r | — |
| `nested-scan-original` | E: `entry, original_entry`; EA: `block, ctor_recipes, public_ctors, raw, shadow_ctors, shadows, source_ctors, templates`; LA: `levels`; C: `c, parent`; N: `after, before, count, i, is_rec, ni, np, offset, shadow_offset` | `NestedScan(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,i+1,after,offset+count,shadow_offset+count)` @r | 0: `NestedScan(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,i,before,offset,shadow_offset)`; 1: `IndData(parent,np,ni,count,is_rec)`; 2: `NestedVisit(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,parent,raw,before,offset,1,shadow_offset,0,0,count,after)` |
| `nested-scan-aux` | E: `entry, recipe`; EA: `block, ctor_recipes, ctor_sources, public_ctors, raw, shadow_ctors, shadows, source_ctors, templates`; LA: `levels`; C: `parent`; N: `after, before, count, i, is_rec, ni, np, offset, shadow_offset` | `NestedScan(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,i+1,after,offset,shadow_offset+count)` @r | 0: `NestedScan(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,i,before,offset,shadow_offset)`; 1: `IndData(parent,np,ni,count,is_rec)`; 2: `NestedVisit(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,parent,raw,before,offset,0,shadow_offset,ctor_sources,recipe,count,after)`; 3: `NestedCtorList(recipe,raw,ctor_sources)` |
| `nested-scan-finish` | EA: `block, ctor_recipes, public_ctors, shadow_ctors, shadows, source_ctors, templates`; LA: `levels`; N: `np` | `NestedCompiled(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes)` @r | 0: `NestedScan(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,type_count,aux_count,original_ctor_count,all_ctor_count)` |
| `nested-restore-plain` | E: `e, out`; EA: `aliases, aux_ctors, aux_types, ctor_recipes, ctor_sources, params, targets, templates`; LA: `shifted` | `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,e,out)` @r | — |
| `nested-restore-alias` | E: `e, from, out, to`; EA: `aliases, aux_ctors, aux_types, ctor_recipes, ctor_sources, params, targets, templates`; LA: `shifted`; C: `new, old`; N: `i` | `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,e,out)` @r | — |
| `nested-restore-type` | E: `app, e, entry, head, instantiated, out, recipe, tail`; EA: `aliases, all, aux_ctors, aux_types, ctor_recipes, ctor_sources, leading, params, rest, reversed, targets, templates`; LA: `shifted`; C: `aux`; N: `i` | `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,e,out)` @r | — |
| `nested-restore-ctor` | E: `app, applied, container, ctor_head, e, entry, head, instantiated, out, recipe, source, tail`; EA: `aliases, all, args, aux_ctors, aux_types, ctor_recipes, ctor_sources, leading, params, rest, reversed, targets, templates`; LA: `shifted`; C: `aux, external`; N: `i` | `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,e,out)` @r | — |
| `nested-restore-app` | E: `e, head, out, x, x_new, y, y_new`; EA: `aliases, all, aux_ctors, aux_types, ctor_recipes, ctor_sources, params, targets, templates`; LA: `shifted`; C: `head_slot` | `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,e,out)` @r | 0: `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,x,x_new)`; 1: `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,y,y_new)` |
| `nested-restore-lam` | E: `e, out, x, x_new, y, y_new`; EA: `aliases, aux_ctors, aux_types, ctor_recipes, ctor_sources, params, targets, templates`; LA: `shifted` | `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,e,out)` @r | 0: `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,x,x_new)`; 1: `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,y,y_new)` |
| `nested-restore-pi` | E: `e, out, x, x_new, y, y_new`; EA: `aliases, aux_ctors, aux_types, ctor_recipes, ctor_sources, params, targets, templates`; LA: `shifted` | `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,e,out)` @r | 0: `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,x,x_new)`; 1: `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,y,y_new)` |
| `nested-restore-let` | E: `e, out, x, x_new, y, y_new, z, z_new`; EA: `aliases, aux_ctors, aux_types, ctor_recipes, ctor_sources, params, targets, templates`; LA: `shifted` | `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,e,out)` @r | 0: `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,x,x_new)`; 1: `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,y,y_new)`; 2: `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,z,z_new)` |
| `nested-restore-proj` | E: `e, out, x, x_new`; EA: `aliases, aux_ctors, aux_types, ctor_recipes, ctor_sources, params, targets, templates`; LA: `shifted`; C: `owner`; N: `i` | `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,e,out)` @r | 0: `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,x,x_new)` |
| `nested-restore-rec` | E: `body, e, out, restored`; EA: `aliases, aux_ctors, aux_types, ctor_recipes, ctor_sources, params, targets, templates`; LA: `shifted`; N: `np` | `NestedRestored(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,np,e,out)` @r | 0: `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,body,restored)` |
| `nested-restore-rule` | E: `body, e, out, restored`; EA: `aliases, aux_ctors, aux_types, ctor_recipes, ctor_sources, params, targets, templates`; LA: `shifted`; N: `np` | `NestedRestored(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,np,e,out)` @r | 0: `NestedRestore(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,params,body,restored)` |
| `nested-map-seal` | EA: `aliases, aux_ctors, aux_names, aux_types, block, ctor_recipes, ctor_sources, hidden, original_ctors, original_public, original_shadow, original_types, public_ctors, public_recs, shadow_ctors, shadow_recs, shadows, source_ctors, targets, templates`; LA: `levels, shifted`; N: `count, is_rec, large, nminors, np, u` | `NestedMaps(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,shadow_recs,public_recs,u,count,nminors,is_rec,large,private_rank,hidden)` @r | 0: `NestedCompiled(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes)`; 1: `FamilySeal(shadows,shadow_recs,u,np,count,nminors,is_rec,large)` |
| `nested-template-nil` | EA: `hidden, templates` | `NestedTemplatesChecked(templates,hidden)` @r | — |
| `nested-template-snoc` | E: `recipe, ty`; EA: `hidden, prefix, templates` | `NestedTemplatesChecked(templates,hidden)` @r | 0: `NestedTemplatesChecked(prefix,hidden)`; 1: `Check(recipe,ty)` |
| `nested-recursor-type` | E: `old_entry, old_ty, rec_entry, shadow_type_entry`; EA: `aliases, aux_ctors, aux_types, block, ctor_recipes, ctor_sources, hidden, public_ctors, public_recs, shadow_ctors, shadow_recs, shadows, source_ctors, targets, templates`; LA: `levels, shifted`; C: `old, parent, r`; N: `count, i, is_rec, large, nctors, ni, nminors, np, private_rank, u` | `NestedRecType(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,shadow_recs,public_recs,u,count,nminors,is_rec,large,private_rank,hidden,i,r,ni,nctors)` @r | 0: `NestedMaps(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,shadow_recs,public_recs,u,count,nminors,is_rec,large,private_rank,hidden)`; 1: `IndData(parent,np,ni,nctors,is_rec)`; 2: `ConstType(old,u+large,old_ty)`; 3: `NestedRestored(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,np,old_ty,public_type)` |
| `nested-recursor-rule` | E: `ctor_entry, old_entry, old_rhs, rec_entry, rhs, shadow_type_entry, source_entry`; EA: `aliases, aux_ctors, aux_types, block, ctor_recipes, ctor_sources, hidden, public_ctors, public_recs, shadow_ctors, shadow_recs, shadows, source_ctors, targets, templates`; LA: `levels, shifted`; C: `k, old, parent, r, source`; N: `before, count, i, is_rec, j, large, nctors, nfields, ni, nminors, np, offset, private_rank, shadow_offset, u` | `NestedRecRule(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,shadow_recs,public_recs,u,count,nminors,is_rec,large,private_rank,hidden,i,r,j,source,nfields,rhs)` @r | 0: `NestedMaps(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,shadow_recs,public_recs,u,count,nminors,is_rec,large,private_rank,hidden)`; 1: `IndData(parent,np,ni,nctors,is_rec)`; 2: `NestedScan(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,i,before,offset,shadow_offset)`; 3: `CtorData(k,np,nfields)`; 4: `NestedRestored(aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,np,old_rhs,rhs)` |
| `nested-spec-nil` | EA: `block, ctor_recipes, public_ctors, shadow_ctors, shadows, source_ctors, templates`; LA: `levels`; N: `np` | `NestedBlockSpec(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,0,0,block_header,empty)` @r | — |
| `nested-spec-ctor-nil` | E: `entry`; EA: `block, ctor_recipes, public_ctors, shadow_ctors, shadows, source_ctors, templates`; LA: `levels`; C: `member, parent`; N: `i, nctors, np, offset`; D: `relative` | `NestedCtorSpec(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,i,offset,nctors,0,initial_spec,BlockAxioms(type(member)))` @r | — |
| `nested-spec-ctor-step` | E: `ctor_entry, entry`; EA: `block, ctor_recipes, public_ctors, shadow_ctors, shadows, source_ctors, templates`; LA: `levels`; C: `member, parent`; N: `i, j, nctors, np, offset`; D: `previous, relative` | `NestedCtorSpec(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,i,offset,nctors,j+1,updated_spec,ax_prev+BlockAxioms(type(member)))` @r | 0: `NestedCtorSpec(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,i,offset,nctors,j,previous,ax_prev)` |
| `nested-spec-member` | EA: `block, ctor_recipes, public_ctors, shadow_ctors, shadows, source_ctors, templates`; LA: `levels`; N: `after, before, i, nctors, np, offset`; D: `ctor_spec, previous` | `NestedBlockSpec(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,i+1,offset+nctors,updated_chain,ax_prev+ax_member)` @r | 0: `NestedBlockSpec(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,i,offset,previous,ax_prev)`; 1: `NestedScan(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,i,before,offset,offset)`; 2: `NestedScan(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,i+1,after,offset+nctors,offset+nctors)`; 3: `NestedCtorSpec(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,i,offset,nctors,nctors,ctor_spec,ax_member)` |
| `nested-spec-root` | EA: `block, ctor_recipes, public_ctors, shadow_ctors, shadows, source_ctors, templates`; LA: `levels`; N: `np`; D: `chain` | `NestedRoot(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,root,ax_block)` @r | 0: `NestedCompiled(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes)`; 1: `NestedBlockSpec(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,count,npublic_ctors,chain,ax_block)` |
| `nested-stage` | EA: `block`; C: `c`; N: `first, last` | `ConstType(c,u,t)` @r | — |
| `adm-nested-block` | EA: `aliases, aux_ctors, aux_types, block, ctor_recipes, ctor_sources, hidden, public_ctors, public_recs, shadow_ctors, shadow_recs, shadows, source_ctors, targets, templates`; LA: `levels, shifted`; AX: `ax`; N: `count, first, is_rec, large, nminors, np, private_rank, u`; D: `chain, root` | `BlockDone(block,first,last,nested), NestedOuter(C,0,0,0,block_header)` @r | 0: `NestedMaps(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,shadow_recs,public_recs,u,count,nminors,is_rec,large,private_rank,hidden)`; 1: `NestedRoot(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,root,ax_block)`; 2: `NestedTemplatesChecked(templates,hidden)` |
| `nested-publish-type` | E: `S, entry`; EA: `aliases, aux_ctors, aux_types, block, ctor_recipes, ctor_sources, hidden, public_ctors, public_recs, shadow_ctors, shadow_recs, shadows, source_ctors, targets, templates`; LA: `levels, shifted`; C: `c, r`; AX: `ax`; N: `count, first, i, is_rec, large, nctors, ni, nminors, np, offset, private_rank, total, u`; D: `ctor_spec, root, rules, spec` | `Admitted(c), Admitted(r), NestedOuter(C,i+1,offset+nctors,total+nctors,spec+ctor_spec), NestedInner(C,i,0,offset,recursor_seed)` @r | 0: `NestedRecType(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,shadow_recs,public_recs,u,count,nminors,is_rec,large,private_rank,hidden,i,r,ni,nctors)`; 1: `NestedCtorSpec(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,i,offset,nctors,nctors,ctor_spec,ax_member)`; 2: `Check(rec_type,S)` |
| `nested-publish-aux` | E: `S, entry`; EA: `aliases, aux_ctors, aux_types, block, ctor_recipes, ctor_sources, hidden, public_ctors, public_recs, shadow_ctors, shadow_recs, shadows, source_ctors, targets, templates`; LA: `levels, shifted`; C: `c, r`; AX: `ax`; N: `count, first, i, is_rec, large, nctors, ni, nminors, np, offset, private_rank, total, u`; D: `root, rules, spec` | `Admitted(r), NestedOuter(C,i+1,offset,total+nctors,spec), NestedInner(C,i,0,offset,recursor_seed)` @r | 0: `NestedRecType(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,shadow_recs,public_recs,u,count,nminors,is_rec,large,private_rank,hidden,i,r,ni,nctors)`; 1: `Check(rec_type,S)` |
| `nested-publish-ctor` | E: `S, ctor_S, entry, rhs`; EA: `aliases, aux_ctors, aux_types, block, ctor_recipes, ctor_sources, hidden, public_ctors, public_recs, shadow_ctors, shadow_recs, shadows, source_ctors, targets, templates`; LA: `levels, shifted`; C: `k, r`; AX: `ax`; N: `count, first, i, is_rec, j, large, nfields, nminors, np, offset, private_rank, u`; D: `previous, root` | `Admitted(k), RecItem(r,j,rule), NestedInner(C,i,j+1,offset,previous+rule)` @r | 0: `NestedRecRule(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,shadow_recs,public_recs,u,count,nminors,is_rec,large,private_rank,hidden,i,r,j,k,nfields,rhs)`; 1: `Check(rhs,S)`; 2: `Check(ctor_type,ctor_S)` |
| `nested-publish-rule` | E: `S, rhs`; EA: `aliases, aux_ctors, aux_types, block, ctor_recipes, ctor_sources, hidden, public_ctors, public_recs, shadow_ctors, shadow_recs, shadows, source_ctors, targets, templates`; LA: `levels, shifted`; C: `k, r`; AX: `ax`; N: `count, first, i, is_rec, j, large, nfields, nminors, np, offset, private_rank, u`; D: `previous, root` | `RecItem(r,j,rule), NestedInner(C,i,j+1,offset,previous+rule)` @r | 0: `NestedRecRule(block,shadows,templates,public_ctors,levels,np,shadow_ctors,source_ctors,ctor_recipes,aliases,targets,aux_types,templates,aux_ctors,ctor_sources,ctor_recipes,shifted,shadow_recs,public_recs,u,count,nminors,is_rec,large,private_rank,hidden,i,r,j,k,nfields,rhs)`; 1: `Check(rhs,S)` |
| `reverse-nil` | EA: `xs` | `ArrayReverse(xs,xs)` | — |
| `reverse-snoc` | E: `x`; EA: `args, nil, out, p, prev, xs` | `ArrayReverse(xs,out)` | — |
| `local-absent` | N: `d`; E: `e` | `LocalAbsent(d,e)` | — |
| `local-array-absent` | N: `d`; EA: `xs` | `LocalArrayAbsent(d,xs)` | — |
| `locals-array-absent` | EA: `locals, xs` | `LocalsArrayAbsent(locals,xs)` | — |
| `scope-clear` | E: `e`; EA: `hidden` | `ScopeClear(e,hidden)` | — |
| `adm-quot-type` | C: `c, eq`; E: `S` | `Admitted(c)` @r | 0: `ConstType(eq,1,type(eq))`; 1: `Check(type(c),S)` |
| `adm-quot-mk` | C: `c, eq`; E: `S` | `Admitted(c)` @r | 0: `ConstType(eq,1,type(eq))`; 1: `Check(type(c),S)` |
| `adm-quot-lift` | C: `c, eq, k`; E: `S` | `Admitted(c)` @r | 0: `ConstType(eq,1,type(eq))`; 1: `Check(type(c),S)`; 2: `ConstType(k,1,type(k))` |
| `adm-quot-ind` | C: `c, eq`; E: `S` | `Admitted(c)` @r | 0: `ConstType(eq,1,type(eq))`; 1: `Check(type(c),S)` |
| `red-quot-lift` | C: `c, k`; E: `e, e_prime, head, ctor_head, major, mk, function, x, fx, alpha, ctor_alpha, relation, ctor_relation, rep_type`; EA: `args, prefix, through, tail, ctor_args`; LA: `first, vs`; N: `check_rep` | `Red(e,e_prime)` @r | 0: `ConstType(c,u(c),type(c))`; 1: `ConstType(k,1,type(k))`; 2: `Red(major,mk)` ? (`major=mk`); 3: `DefEq(alpha,ctor_alpha,1)` ? (`alpha=ctor_alpha`); 4: `DefEq(relation,ctor_relation,1)` ? (`relation=ctor_relation`); 5: `LvlEqA(first,vs)` ? (`first=vs`); 6: `Check(x,rep_type)` if `check_rep`; 7: `DefEq(rep_type,alpha,0)` ? (`rep_type=alpha`) |
| `red-quot-ind` | C: `c, k`; E: `e, e_prime, head, ctor_head, major, mk, function, x, fx, alpha, ctor_alpha, relation, ctor_relation`; EA: `args, prefix, through, tail, ctor_args`; LA: `first, vs` | `Red(e,e_prime)` @r | 0: `ConstType(c,u(c),type(c))`; 1: `ConstType(k,1,type(k))`; 2: `Red(major,mk)` ? (`major=mk`); 3: `DefEq(alpha,ctor_alpha,1)` ? (`alpha=ctor_alpha`); 4: `DefEq(relation,ctor_relation,1)` ? (`relation=ctor_relation`); 5: `LvlEqA(first,vs)` ? (`first=vs`) |
| `string-list-nil` | E: `s, xs`; N: `i` | `StringList(s,i,xs)` @r | 0: `ConstType(nil,1,type(nil))`; 1: `ConstType(char,0,type(char))` |
| `string-list-cons` | E: `s, xs, tail`; N: `i, scalar` | `StringList(s,i,xs)` @r | 0: `StringList(s,i+1,tail)`; 1: `ConstType(cons,1,type(cons))`; 2: `ConstType(char,0,type(char))`; 3: `ConstType(ofNat,0,type(ofNat))` |
| `string-expand` | E: `s, expanded, list, T` | `StringExpansion(s,expanded)` @r | 0: `StringList(s,0,list)`; 1: `ConstType(ofList,0,type(ofList))`; 2: `Check(s,T)` |
| `defeq-string` | E: `a, b, expanded, normalized`; N: `strict` | `DefEq(a,b,strict)` @r | 0: `StringExpansion(a,expanded)`; 1: `Red(expanded,normalized)` ? (`expanded=normalized`); 2: `DefEq(normalized,b,strict)` ? (`normalized=b`); 3: `ConstType(rightHead,0,type(rightHead))` |
| `red-proj-string` | E: `e, x, major, head, e_prime, s, expanded`; EA: `args`; C: `c, k`; N: `i, j, np, nf, rec` | `Red(e,e_prime)` @r | 0: `Red(x,s)` ? (`x=s`); 1: `CtorData(k,np,nf)`; 2: `StringExpansion(s,expanded)`; 3: `Red(expanded,major)` ? (`expanded=major`); 4: `IndData(c,np,0,1,rec)` |
| `red-iota-string` | E: `e, e_prime, head, major, major_reduced, ctor_head, rhs, rhs_shifted, prefix_app, field_app, s, expanded, rec_tail`; EA: `args, prefix, indices, before_major, through_major, tail, ctor_args, ctor_prefix, fields`; C: `r, k, family_slot`; LA: `us`; N: `j, ordinal, certificate` | `Red(e,e_prime)` @r | 0: `RecData(r, prefix_count, index_count)`; 1: `Red(major,s)` ? (`major=s`); 2: `StringExpansion(s,expanded)`; 3: `Red(expanded,major_reduced)` ? (`expanded=major_reduced`); 4: `CtorData(k,len(ctor_prefix),len(fields))`; 5: `ConstType(r)=(len(us),Slot[r].type)`; 6: `IotaCertificate(r,us,before_major,k,family_slot,levels(ctor_head),ctor_prefix,ctor_args,indices,premise_4_rank)` if `certificate`, otherwise `FormerPositive(family_slot)` |

### 14.2 Import info fields

All listed keys are mandatory even when binding flags are false. There are no extra keys.
These open the info hash, not the address hash: opaque info has no value digest despite its
address binding the value. `type` and `value` are digests, not local expression ids. The
`Import.address`, `info`, and `axioms` digests and slot name digest remain in their typed fields.

| Slot kind | Integer fields | Digest fields |
|---|---|---|
| axiom | `u` | `type` |
| definition | `u` | `type`, `value` |
| theorem | `u` | `type` |
| opaque | `u` | `type` |
| inductive | `u`, `num_params`, `num_indices`, `num_ctors`, `is_rec` | `type` |
| constructor | `u`, `num_params`, `num_fields` | `type` |
| recursor | `u`, `num_params`, `num_indices`, `num_motives`, `num_minors`, `k`, `num_rules` | `type` |
| quot | `u` | `type` |
| quot_mk | `u` | `type` |
| quot_lift | `u` | `type` |
| quot_ind | `u` | `type` |

The checkers bind `u` to the slot's universe count and recomputes the kind-tagged info digest using
`docs/hashing.md` section 5.1. Type/value binding flags govern which local expression digests
must agree, and which constant facts become available. Only a definition may bind/provide a
value; an enabled value binding requires a local value id. These semantic checks are separate
from the inventory's key/type checks. Import openings for the three block-member kinds provide
only `ConstType` at rank zero. Their info hashes follow hashing
section 5.2, using the exact fields above; `is_rec` and `k` must be Boolean. Recursor imports also
carry `Import.recursor_rules`, an ordered vector of canonical REC_RULE digests: its length must
equal `num_rules`, and INFO_REC hashes the name and type digests followed by that vector. Other import
kinds require an empty vector. These openings bind the type interface and the ordered rule
digests to the imported commitment. The validity of the imported block-member core remains an
assumption of the batch.

### 14.3 Judgment boundary fields

The ordered imports are a sum Declaration(Import) or Judgment(J), and the
exports are Declaration(slot C) or Judgment(J, provider_rank N > 0).
J carries kind, endpoint IDs (E,E for Check, Infer, Red and DefEq, L,L
for LvlLeq), and kl and kr (zero for expression facts). The store rows
determine every free occurrence's level and carried type. Local slot
openings are the ordinary
declaration imports or admissions of this certificate. Recompute address,
info, empty-set digest and core from these fields. If transport includes
cached digests compare each with its computed value. No free-form core field
can provide a bus fact. Rank and IDs are witness fields and do not enter F.
The declaration import payload, slot exports and rule rows keep their
meanings. The mixed sequences use an explicitly distinguishable transport;
declaration-only JSON and binary certificates remain decodable. Disallow
ambiguous or trailing inputs, unknown discriminants and partial J records.
