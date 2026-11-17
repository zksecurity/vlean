# vlean rule catalog v0: the base calculus

Status: v0, 2026-11-17 (roadmap step 4). Paper catalog; the reference checker of step 5 is written
against it, and the rule DSL (roadmap phase D) replaces it as the source of truth.

Scope: the type theory without inductive types, literals, projections, and quotients. Stores,
structural relations, the five judgments, admission of axioms, definitions, theorems, and opaque
constants, and the batch boundary. Section numbers `8.x` refer to `DESIGN.md`.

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
  Every judgment premise is of this form; the DSL adds the comparison.
- `F(...) @q` with `q < r` is a constant fact (`ConstType`, `ConstValue`) at admission rank `q`.
- Structural relations (section 3) carry no rank.
- Comparisons of small numbers (`d >= fvb(e)`, `i < len(a)`) are range checks of the difference;
  both sides are range-checked values (section 12, item 6 of `DESIGN.md`).
- A premise marked *optional* is skipped when its two identifiers are equal: `Red(T, P)` when
  `T = P` (zero steps), `DefEq(A, B)` when `A = B`. There is no reflexivity rule for `Red` or
  `DefEq`; optional premises play its role.
- Identifiers are compared, never contents. Two identifiers for one term are harmless (section 8.4).
- **Subjects are closed.** Every expression field of a judgment message (`Check`, `Infer`, `Red`,
  `DefEq`) has `lbr = 0`. The DSL enforces this on every row that provides a judgment fact, by a
  lookup of the field's store entry with `lbr = 0`, so individual rule displays do not repeat it.
  For example, `red-beta` cannot provide `Red(app (lam (sort 0) (bvar 0)) (bvar 0), bvar 0)`.
- **Preconditions of structural relations** are enforced on every row that provides the fact,
  including shortcut rows: `Inst(e, s, k)` requires `lbr(s) = 0`; `LInst(e, us)` requires
  `fvb(e) = 0`; `Abs(e, s, d, k)` requires that the entries of `s` are free variables at levels
  `d + len(s) - 1, ..., d`.

## 2. Stores and attributes

All stores give identifiers `seq * N + tag` with `seq` strictly increasing along the valid rows of
each store AIR, and children with smaller identifiers than their parents (section 8.4).

### 2.1 Levels

Nodes: `zero`, `succ l`, `max a b`, `imax a b`, `param i`.

| Attribute | Definition |
|---|---|
| `lpb(l)` | `0` for `zero`; `i + 1` for `param i`; the maximum over children otherwise |

### 2.2 Level arrays

Snoc cells (decision 36): `lnil` with `len = 0`, and `lsnoc(p, u)` with `len = len(p) + 1`. An
array is identified by its last cell; arrays share prefixes. `lpb(a)` is the maximum over entries.
Universe argument lists of constants are level arrays.

### 2.3 Expressions

Nodes in v0: `bvar i`, `fvar(d, A)`, `sort l`, `const(c, us)` (a slot and a level array),
`app f a`, `lam A b`, `pi A b`, `let A v b`.

| Attribute | `bvar i` | `fvar(d, A)` | `sort l` | `const(c, us)` | `app f a` | `lam A b`, `pi A b` | `let A v b` |
|---|---|---|---|---|---|---|---|
| `lbr` | `i + 1` | 0 | 0 | 0 | max | `max(lbr A, lbr b - 1)` (floored at 0) | `max(lbr A, lbr v, lbr b - 1)` |
| `fvb` | 0 | `d + 1` | 0 | 0 | max | max | max |
| `lpb` | 0 | `lpb A` | `lpb l` | `lpb us` | max | max | max |
| `ax` | empty | `ax A` | empty | axiom set of slot `c` | union | union | union |

A `fvar(d, A)` row requires `lbr(A) = 0` and `fvb(A) <= d`: a variable's type mentions only lower
variables. `ax` is the axiom-set identifier of section 8.4; its list layout and merge AIR are
milestone M1 work.

### 2.4 Expression arrays

Snoc cells `nil` and `snoc(p, e)`, with `len`, and `lbr`, `fvb` as maxima over entries. Used for
substitutions, application spines, and (with inductives) telescopes.

### 2.5 Constant slots

A slot row `Slot(c, kind, u, t, v)` binds slot `c` to a declaration: its kind (axiom, definition,
theorem, opaque), number of universe parameters `u`, type `t`, and value `v` (a fixed dummy
identifier for axioms). Slot identifiers are unique by the store discipline, so a slot has exactly
one content. Every import row and admission row looks up its slot row; constant facts are keyed by
the slot.

## 3. Structural relations

Each is a function of its inputs, defined by recursion on store identifiers; facts are memoised
and need no rank (section 8.6). Where a rule list is not exhaustive, no fact exists for the missing
cases.

### 3.1 Array lookup

```
get-last      a = snoc(p, e)       i + 1 = len(a)             ==>  Get(a, i) = e
get-prev      a = snoc(p, _)       i < len(p)    Get(p, i) = e    ==>  Get(a, i) = e
```

`LGet` is the same on level arrays. A lookup of entry `i` costs `len(a) - i` rows, memoised
(decision 36).

### 3.2 Level substitution and instantiation

`LSubst(l, i, w) = l'` replaces `param i` by `w` (used for case splits, section 5):

```
lsub-param-hit    l = param i                       ==>  LSubst(l, i, w) = w
lsub-param-miss   l = param j      j != i           ==>  LSubst(l, i, w) = l
lsub-zero         l = zero                          ==>  LSubst(l, i, w) = l
lsub-succ         l = succ a    LSubst(a, i, w) = a'    l' = succ a'          ==>  LSubst(l, i, w) = l'
lsub-max          l = max a b   LSubst(a, ...) = a'   LSubst(b, ...) = b'   l' = max a' b'   ==>  ...
lsub-imax         likewise with imax
```

`j != i` is shown as `j < i` or `j > i` with a range check. `LInstL(l, us) = l'` replaces every
`param i` by `LGet(us, i)`; it has the same shape, with `linst-param: l = param i, LGet(us, i) =
u ==> LInstL(l, us) = u` and a shortcut `lpb(l) = 0 ==> LInstL(l, us) = l`. `LInstA(vs, us) = vs'`
maps `LInstL` over a level array, cell by cell.

### 3.3 Universe instantiation of expressions

`LInst(e, us) = e'` replaces universe parameters inside a closed term (`fvb(e) = 0`; constant
types and values are closed):

```
linst-skip     lpb(e) = 0     fvb(e) = 0                        ==>  LInst(e, us) = e
linst-sort     e = sort l     LInstL(l, us) = l'     e' = sort l'          ==>  LInst(e, us) = e'
linst-const    e = const(c, vs)   LInstA(vs, us) = vs'   e' = const(c, vs')  ==>  LInst(e, us) = e'
linst-app      e = app f a    LInst(f, us) = f'   LInst(a, us) = a'   e' = app f' a'   ==>  ...
linst-lam, linst-pi, linst-let   likewise
```

Every row requires `fvb(e) = 0` (section 1), so no fact exists for a term with free variables.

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
```

`fvar`, `sort`, and `const` have `lbr = 0` and are covered by `inst-skip`. A bound variable at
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
```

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

Total and functional. In v0 it is not needed by any rule; the inductive rules use it.

### 3.7 Digests

`Digest(e) = D`, `LDigest(l) = D`, and `LADigest(us) = D` (a level list) compute
`docs/hashing.md` digests by recursion on the store. `Digest` has no rule for `fvar` (declarations
are closed; bound variables do hash). A constant hashes with the address of its slot, which the
slot's import or export row computes. Only the batch boundary uses digests.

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

A `param` is neither; it must be split first (section 5).

## 4. Judgments

| Judgment | Message | Reading |
|---|---|---|
| `Check(e, T)` | `(e, T, r)` | `e` is well-typed and has type `T` |
| `Infer(e, T)` | `(e, T, r)` | if `e` is well-typed, `T` is its type |
| `Red(e, e')` | `(e, e', r)` | if `e` is well-typed, `e'` is well-typed and definitionally equal to `e`, reached by head steps |
| `DefEq(a, b)` | `(a, b, r)` | if `a` and `b` are well-typed, they are definitionally equal |
| `LvlLeq(u, ku, v, kv)` | `(u, ku, v, kv, r)` | `u + ku <= v + kv` under every assignment of the universe parameters |
| `LvlEqA(us, vs)` | `(us, vs, r)` | the level arrays have equal lengths and pairwise equivalent entries |

`ku`, `kv` are small natural offsets (decision 35); `LvlLeq(u, v)` abbreviates
`LvlLeq(u, 0, v, 0)`.

**Free variables.** A judgment about terms with free variables is read in every well-formed
context that contains the variables reached from the terms of the fact (through their nodes and
the types those variables carry), ordered by fv-level. Variables at equal levels have types over
strictly lower levels, so any order among them is a valid telescope. A context is well-formed when
each carried type is a type in the context below it. Rules create a variable only for a binder
whose domain is known, or assumed by the reading of the conclusion, to be a type.

**Context extension.** The soundness arguments below rely on one lemma, stated here and to be
proved with the reference checker (step 5) as part of the catalog review:

> Let `Γ` be a well-formed context (a telescope of free-variable nodes ordered by fv-level, each
> carried type a type over the variables below it). If a premise holds in every well-formed
> context containing the variables it reaches, then it holds in every well-formed `Γ` that
> contains those variables, in particular in a `Γ` extended by variables the conclusion does not
> mention. Conversely, if `x = fvar(d, A)` with `d >= fvb(e)` and `Abs(B', [x], d, 0) = B` with
> `fvb(B) <= d`, then `B'` is `B` instantiated at `x`, and a judgment about `b[x]` and `B'` in a
> context ending in `x : A` corresponds to lean4lean's judgment about `b` and `B` in the context
> extended by `A`.

The first half is weakening (lean4lean `IsDefEq.weakN`, `HasType.weakN`) read through the
translation of contexts. The second half is the locally nameless correspondence: because `d` is at
least the `fvb` of everything opened, `x` occurs in none of `b`, `A`, or the carried types of the
variables reached from them, and because `fvb(B) <= d`, no variable at level `d` or above survives
abstraction, so `Abs` is the inverse of `Inst` on the terms involved. A premise whose inferred type
or reduct mentions variables beyond those of its subject is covered by the first half; `check-lam`
and `check-pi` are the cases that use the second.

**Conditional premises** (section 8.7). A rule concluding `Check` uses an `Infer`, `Red`, or
`DefEq` premise only about: the subject or type of one of its own `Check` premises; a sub-term of
such a term, opened with the rule's own fresh variables; the result of a `Red` premise from such a
term. A rule concluding `Infer`, `Red`, or `DefEq` may also use conditional premises about
sub-terms and reducts of its own subjects. Each rule below says which case applies.

## 5. Universe levels

Decision 35 (user): certificates by case split. A split on parameter `i` replaces it by `zero` and
by `succ (param i)`; every natural number is 0 or `n + 1` with `n` again arbitrary, so the two
cases together cover every assignment. After every parameter that occurs in the second argument of
an `imax` has been split, each such argument is `LZero` or `LPos`, and the decomposition rules
apply.

```
leq-split      LSubst(u, i, zero) = u0   LSubst(v, i, zero) = v0
               LSubst(u, i, w) = u1      LSubst(v, i, w) = v1      w = succ (param i)
               LvlLeq(u0, ku, v0, kv) @<r      LvlLeq(u1, ku, v1, kv) @<r
               ----------------------------------------------------------
               LvlLeq(u, ku, v, kv) @r

leq-zero       u = zero         ku <= kv                                  ==>  LvlLeq(u, ku, v, kv) @r
leq-param      u = param i      v = param i      ku <= kv                 ==>  LvlLeq(u, ku, v, kv) @r
leq-succ-l     u = succ a       LvlLeq(a, ku + 1, v, kv) @<r              ==>  LvlLeq(u, ku, v, kv) @r
leq-succ-r     v = succ b       LvlLeq(u, ku, b, kv + 1) @<r              ==>  LvlLeq(u, ku, v, kv) @r
leq-max-l      u = max a b      LvlLeq(a, ku, v, kv) @<r   LvlLeq(b, ku, v, kv) @<r   ==>  LvlLeq(u, ku, v, kv) @r
leq-max-r1     v = max a b      LvlLeq(u, ku, a, kv) @<r                  ==>  LvlLeq(u, ku, v, kv) @r
leq-max-r2     v = max a b      LvlLeq(u, ku, b, kv) @<r                  ==>  LvlLeq(u, ku, v, kv) @r
leq-imax-l0    u = imax a b     LZero(b)    LvlLeq(zero, ku, v, kv) @<r    ==>  LvlLeq(u, ku, v, kv) @r
leq-imax-l+    u = imax a b     LPos(b)     LvlLeq(a, ku, v, kv) @<r   LvlLeq(b, ku, v, kv) @<r   ==>  ...
leq-imax-r0    v = imax a b     LZero(b)    LvlLeq(u, ku, zero, kv) @<r    ==>  LvlLeq(u, ku, v, kv) @r
leq-imax-r1    v = imax a b     LPos(b)     LvlLeq(u, ku, a, kv) @<r       ==>  LvlLeq(u, ku, v, kv) @r
leq-imax-r2    v = imax a b     LPos(b)     LvlLeq(u, ku, b, kv) @<r       ==>  LvlLeq(u, ku, v, kv) @r

lvleqa-nil     us = lnil     vs = lnil                                     ==>  LvlEqA(us, vs) @r
lvleqa-snoc    us = lsnoc(p, u)   vs = lsnoc(p', v)   LvlEqA(p, p') @<r
               LvlLeq(u, v) @<r   LvlLeq(v, u) @<r                          ==>  LvlEqA(us, vs) @r
```

`leq-zero` also serves a constant left side `succ^k zero`, which `leq-succ-l` turns into
`zero` with offset `k`.

**Soundness.** Each rule is valid for every assignment: `succ a + k = a + (k + 1)`;
`max a b + k <= v` iff both are; `x <= max a b` if `x <= a` or `x <= b`; `imax a b` is `0` when `b`
is `0` and `max a b` when `b > 0`; `LZero` and `LPos` are sound by induction on the level; the split
rule covers all assignments. This is lean4lean's `VLevel.LE` (`∀ ls, a.eval ls <= b.eval ls`).

**Completeness.** Suppose `u + ku <= v + kv` holds for every assignment. Split every parameter
occurring in the second argument of an `imax` in `u` or `v` (finitely many; a split substitutes
but does not remove `imax`). After the splits, every parameter in such an argument occurs under a
`succ`, so the sign of every `imax` second argument is decided bottom-up: `LZero` and `LPos` are
derivable for its sub-levels from the leaves up, and then for the argument itself. Then every
`imax` resolves. The left side decomposes through `max`, `succ`, and `imax` into atoms `zero + k` and
`param i + k`. For an atom `x` of the left side, `x <= v'` holds for every assignment, where `v'`
is the right side; decomposing `v'` through `succ` and the resolved `imax` gives a maximum of atoms,
and an atom is below a maximum of atoms for all assignments iff it is below one of them: for
`param i + k`, make `param i` large and every other parameter zero, which leaves only right atoms
`param i + k'` able to dominate, and those need `k' >= k`; for `zero + k`, make every parameter
zero, which makes each right atom equal to its offset, so some right atom has offset at least `k`.
Offsets are accumulated by `leq-succ-l` and `leq-succ-r`, so the atom rules compare `zero + k` with
any atom of offset `>= k` (`leq-zero`) and `param i + k` with `param i + k'` (`leq-param`). Hence a
derivation exists. Its size is linear in the sizes of `u` and `v` for each combination of split
cases, so at most `2^s` times that for `s` split parameters. How large `s` gets in Lean's library is
measured in step 5. Lean's own `is_geq` is a sound but incomplete
approximation of the same order, so this system accepts every level inequality the kernel accepts.

## 6. Typing

Every typing rule has a `Check` form and an `Infer` form. `Infer` forms omit the checks of
arguments and binder domains, as the kernel's infer-only mode does.

```
check-fvar     e = fvar(d, A)                                                   ==>  Check(e, A) @r

check-sort     e = sort l     T = sort (succ l)                                 ==>  Check(e, T) @r

check-const    e = const(c, us)     ConstType(c) = (n, t) @q     q < r
               len(us) = n     LInst(t, us) = T                                 ==>  Check(e, T) @r

check-app      e = app f a
               Check(f, F) @<r     Red(F, P) @<r (optional)     P = pi A B
               Check(a, A') @<r    DefEq(A', A) @<r (optional)
               Inst(B, [a], 0) = R                                              ==>  Check(e, R) @r

check-lam      e = lam A b
               Check(A, S) @<r     Red(S, sort u) @<r (optional)
               x = fvar(d, A)      d >= fvb(e)
               Inst(b, [x], 0) = b'      Check(b', B') @<r
               Abs(B', [x], d, 0) = B    fvb(B) <= d     P = pi A B             ==>  Check(e, P) @r

check-pi       e = pi A b
               Check(A, S) @<r     Red(S, sort u) @<r (optional)
               x = fvar(d, A)      d >= fvb(e)
               Inst(b, [x], 0) = b'      Check(b', S') @<r    Red(S', sort v) @<r (optional)
               T = sort (imax u v)                                              ==>  Check(e, T) @r

check-let      e = let A v b
               Check(A, S) @<r     Red(S, sort u) @<r (optional)
               Check(v, V) @<r     DefEq(V, A) @<r (optional)
               Inst(b, [v], 0) = b'      Check(b', T) @<r                       ==>  Check(e, T) @r
```

`[x]` is the one-entry array `snoc(nil, x)`. Every subject has `lbr = 0` (section 8.7); the rules
above preserve it, and admission requires it of declarations.

Infer forms: `infer-fvar`, `infer-sort`, `infer-const` as above with `Infer`. `infer-app` drops
`Check(a, A')` and `DefEq(A', A)` and uses `Infer(f, F)`. `infer-lam` drops `Check(A, S)` and
`Red(S, sort u)` and uses `Infer(b', B')`. `infer-pi` uses `Infer` for both sort premises. `infer-let`
keeps only `Inst(b, [v], 0) = b'` and `Infer(b', T)`. Finally

```
infer-check    Check(e, T) @<r                                                  ==>  Infer(e, T) @r
```

**Conditional premises.** `check-app`: `F` is the type of the checked `f`, `P` a reduct of `F`, `A`
a sub-term of `P`, `A'` the type of the checked `a`. `check-lam`, `check-pi`: `S` and `S'` are types
of checked terms. `check-let`: `V` is the type of the checked `v`, `A` is a checked type. No `Check`
rule has an `Infer` premise.

**Soundness against lean4lean** (by induction on derivations; `Γ` is the context of section 4):

- `check-fvar`: lean4lean's `bvar` rule after reading the context as a telescope.
- `check-sort`: `sortDF` with `l ≈ l`. lean4lean requires `l.WF uvars`; admission requires
  `lpb <= u` for whole declarations, which bounds every level in them.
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

## 7. Reduction

```
red-beta       e = app f a     f = lam A b     Inst(b, [a], 0) = e'            ==>  Red(e, e') @r
red-zeta       e = let A v b   Inst(b, [v], 0) = e'                            ==>  Red(e, e') @r
red-delta      e = const(c, us)   ConstValue(c) = v @q   ConstType(c) = (n, _) @q   q < r
               len(us) = n     LInst(v, us) = e'                               ==>  Red(e, e') @r
red-app        e = app f a     Red(f, f') @<r     e' = app f' a                ==>  Red(e, e') @r
red-trans      Red(e, e1) @<r    Red(e1, e2) @<r                               ==>  Red(e, e2) @r
```

`ConstValue` exists only for definitions: theorems and opaque constants are never unfolded
(decision 6, section 5.5).

**Soundness.** Each rule is one step of lean4lean's weak head reduction `WHRed` (or a composition
of steps): `red-beta` is its beta step, `red-zeta` is the identity under the `let` translation,
`red-delta` is its `extra` step for the definition's unfolding equation instantiated at `us`, and
`red-app` reduces the head of an application. The conditional reading needs, for a well-typed `e`,
that the result is well-typed with the same type and definitionally equal to `e`. lean4lean states
this as `WHRed.hasType` and `WHRedS.hasType` (`Typing/HeadReduction.lean`), under the hypotheses
that the environment is well-formed (`VEnv.WF`) and the context consists of types
(`OnCtx Γ (env.IsType U)`); `red-trans` composes them. Both hypotheses hold for a batch by
induction on admission rank (section 9) and by the context-extension lemma. Whether these
lean4lean theorems are fully proved at revision `67f63b0` (no `sorry` in their dependencies) is to
be checked; the corner cases where subject reduction fails for Lean's full theory (section 8.7 of
`DESIGN.md`) involve inductive types, which v0 does not cover.

## 8. Definitional equality

```
defeq-symm     DefEq(b, a) @<r                                                 ==>  DefEq(a, b) @r
defeq-red      Red(a, a') @<r     DefEq(a', b) @<r (optional)                  ==>  DefEq(a, b) @r
defeq-app      a = app f x     b = app g y     DefEq(f, g) @<r (opt.)   DefEq(x, y) @<r (opt.)   ==>  DefEq(a, b) @r
defeq-lam      a = lam A s     b = lam A' t    DefEq(A, A') @<r (opt.)
               z = fvar(d, A)     d >= fvb(a), fvb(b)
               Inst(s, [z], 0) = s'     Inst(t, [z], 0) = t'     DefEq(s', t') @<r (opt.)   ==>  DefEq(a, b) @r
defeq-pi       likewise with pi
defeq-sort     a = sort u     b = sort v     LvlLeq(u, v) @<r     LvlLeq(v, u) @<r   ==>  DefEq(a, b) @r
defeq-const    a = const(c, us)   b = const(c, vs)   LvlEqA(us, vs) @<r        ==>  DefEq(a, b) @r
defeq-eta      a = lam A s     Infer(f, F) @<r     Red(F, P) @<r (opt.)     P = pi A' B
               DefEq(A, A') @<r (opt.)
               z = fvar(d, A)     d >= fvb(a), fvb(f)     y = app f z
               Inst(s, [z], 0) = s'     DefEq(s', y) @<r (opt.)                ==>  DefEq(a, f) @r
defeq-irrel    Infer(a, P) @<r     Infer(P, S) @<r     Red(S, sort l) @<r (opt.)
               LvlLeq(l, zero) @<r     Infer(b, Q) @<r     DefEq(P, Q) @<r (opt.)   ==>  DefEq(a, b) @r
```

`defeq-const` requires the same slot. There is no transitivity rule (section 8.7, decision 16);
equalities chain only through `defeq-red` and `defeq-symm`.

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
the types). `defeq-sort`: `sortDF` with `≈` from `LvlLeq` in both directions. `defeq-const`:
`constDF`. `defeq-eta`: `eta` after aligning `A` and `A'`. `defeq-irrel`: `proofIrrel`, since `P`
is a proposition (`S ≡ sort 0` because `l ≈ 0`) and `a, b : P` (`Q ≡ P`).

## 9. Admission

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

adm-thm        as adm-def with kind theorem, plus  LvlLeq(l, zero) @<q;  provides no ConstValue
adm-opaque     as adm-def with kind opaque;  provides no ConstValue
```

The value's `Check` cannot use `ConstType(c)`: that fact has rank `q`, and the premise has rank
below `q`. So no declaration is used in its own admission (section 8.3).

`adm-thm` accepts a type whose sort is `sort l` with `l` equivalent to zero; Lean's `is_prop`
requires `sort 0` syntactically after head reduction. The rule is more permissive and still sound.

**Soundness.** By induction on admission rank: when the row is valid, `t` is a closed type with
declared universe parameters (`IsType ... [] t`, which is `VConstant.WF`), the value has type `t`
(`VDefEq.WF` for the unfolding equation of a definition), and a theorem's type is a proposition.
These are the conditions under which lean4lean's environment extension is well-formed.

## 10. Batch boundary

**Import rows** (section 8.11). Each row looks up `Slot(c, kind, u, t, v)`, holds a core and its
opened fields (address, info, axiom-set digest, and the info's fields per `docs/hashing.md`), and
is absorbed into the `imports` chain. It provides `ConstType(c) = (u, t)` at rank 0 only if it
binds `Digest(t)` to the info's type digest, and `ConstValue(c) = v` at rank 0 only if the kind is
definition and it binds `Digest(v)` to the info's value digest. A multiplicity is non-zero only if
the corresponding binding is made (the flags are columns, constrained as in section 8.2,
condition 3). The kind is fixed by the info's tag.

**Export rows.** Each looks up `Admitted(c)`, binds `Digest(t)` (and `Digest(v)` for definitions
and opaque constants) and the axiom-set digest, computes address, info, and core per
`docs/hashing.md`, and feeds the core to the export tree.

**Soundness.** A batch proof shows: if every imported core is valid, every exported core is valid.
Import rows provide exactly the facts the imported info states, about expressions whose digests
match it; export rows hash exactly the admitted content.

## 11. Normal forms (open question 2, for this fragment)

No rule needs a term to be in normal form or to be stuck. Every use of `Red` asks for a positive
head shape: `F` to `pi` (`check-app`, `infer-app`, `defeq-eta`), a type's sort to `sort l`
(`check-lam`, `check-pi`, `check-let`, admission, `defeq-irrel`), or one side towards the other
(`defeq-red`). Each shape, once reached, is kept by every further head step, so a prover stops
reducing as soon as the shape appears. Definitional equality is certified only when it holds; the
kernel's failure paths (stuck terms, lazy-delta giving up) never need a certificate. Level
comparisons are complete without normal forms (section 5).

## 12. Coverage review

Against `src/kernel/type_checker.cpp` as read at Lean `cc15f31` (the research-pass revision; the
pinned toolchain is v4.36.0, and step 5's differential tests run against that) and lean4lean's
`IsDefEq`. "Search" means the step only guides the kernel's search; it is not a
rule of the theory and vlean needs none.

| Kernel step | vlean |
|---|---|
| `infer_fvar`, `infer_constant`, `infer_lambda`, `infer_pi`, `infer_app`, `infer_let`, `check` | typing rules, section 6 |
| `infer_constant`: unsafe or partial constants in safe declarations | not needed: such constants have no address (section 5.5) |
| `check_level`, undeclared universe parameters | `lpb <= u` at admission |
| `ensure_sort_core`, `ensure_pi_core` | optional `Red` premises to `sort` and `pi` |
| `is_prop` | `LvlLeq(l, zero)` after `Red` to `sort l` |
| `whnf_core`: beta, `let` | `red-beta`, `red-zeta` |
| `whnf_fvar`: let-bound free variables | not needed: `let` substitutes its value (decision 17) |
| `unfold_definition`, `is_delta` | `red-delta`; theorems are not unfolded (divergence, section 5.5) |
| `is_def_eq_core`: `quick_is_def_eq`, caches, `lazy_delta_reduction` order, hints | search |
| `is_def_eq_binding` | `defeq-lam`, `defeq-pi` |
| `is_def_eq_app`, `is_def_eq_args` | `defeq-app` (one argument per step) |
| constants with equal levels; sorts | `defeq-const`, `defeq-sort` |
| `is_def_eq_proof_irrel` | `defeq-irrel` |
| `try_eta_expansion` | `defeq-eta` |
| `Bool.true` eager check | search (`defeq-red` covers it) |
| failure caches, success cache (union-find) | search; the union-find's transitivity is not available (open question 7) |
| `infer_proj`, `reduce_proj`, `lazy_delta_proj_reduction`, `try_unfold_proj_app` | projections: with inductives |
| `reduce_recursor`, `try_eta_struct`, `is_def_eq_unit_like` | inductives |
| `infer_lit`, `reduce_nat`, `reduce_bin_nat_op`, `reduce_pow`, `reduce_bin_nat_pred`, `is_def_eq_offset`, `try_string_lit_expansion` | literals |
| quotient reduction (`quot_reduce_rec`) | quotients |
| `mdata` | stripped at import |

Every kernel step without a rule here is search, or belongs to inductives, literals, or quotients.
lean4lean's `IsDefEq` constructors map as follows: `bvar` to `check-fvar`; `symm` to `defeq-symm`;
`sortDF`, `constDF`, `appDF`, `lamDF`, `forallEDF`
to the congruence and typing rules; `defeqDF` to the optional `DefEq` and `Red` premises of typing
rules; `beta`, `eta`, `proofIrrel` to their rules; `extra` to `red-delta` (and, later, iota and
quotient rules). Its general `trans` has no counterpart (decision 16): chaining through `Red`
covers the transitivity the kernel's algorithm uses, but it does not translate an arbitrary
lean4lean derivation that uses `trans`. Completeness relative to the kernel therefore rests on the
kernel's algorithm, which reaches every equality it accepts by reductions and congruences (the
tracer of step 5 checks this empirically), not on a translation of lean4lean derivations.

## 13. Left to milestone M1

- Bus message layouts and column allocation (the naive circuit of roadmap A4, then the DSL of phase D).
- The axiom-set list layout and merge AIR (section 8.4).
- Rule groups behind selectors.
- Whether `Infer` facts are worth keeping separate from `Check` facts or should be derived only
  through `infer-check` and the `Infer` forms the eta and irrelevance rules need; step 5 measures.
