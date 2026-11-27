# vlean hashing specification

This document fixes every encoding that goes into an address, an info digest, an axiom-set digest,
a core, a leaf, a tree node, or a batch export tree. It is normative: the circuits, the importer,
and the verifier must compute exactly these values. `DESIGN.md` section 6 explains why the hashed
objects contain what they contain; this document says how they are encoded. This is version 3 of the encoding.

## 1. Field and permutation

- **Field.** BabyBear, `p = 2^31 - 2^27 + 1 = 2013265921`. A field element is written as its
  canonical integer in `[0, p)`.
- **Permutation.** `P` is Poseidon2 over BabyBear with width 16, exactly as constructed by
  `p3_baby_bear::default_babybear_poseidon2_16()` in `p3-baby-bear` 0.4.3: S-box `x^7`, 8 full
  rounds (4 initial, 4 final) and 13 partial rounds, the HorizenLabs round constants
  (`BABYBEAR_RC16_EXTERNAL_INITIAL`, `BABYBEAR_RC16_EXTERNAL_FINAL`, `BABYBEAR_RC16_INTERNAL`), and
  Plonky3's linear layers for BabyBear (the `4x4` MDS-based external layer and the internal layer
  `1 + Diag(V)` with V as documented in that crate). This is the permutation that
  `openvm_stark_sdk::config::baby_bear_poseidon2::poseidon2_perm()` returns and that the
  Poseidon2 AIR of the OpenVM recursion circuit evaluates. A known-answer vector is in
  `vectors/vectors.json`.
- **Digest.** 8 field elements.
- **Compression.** For digests `a` and `b`, `compress(a, b)` is the first 8 elements of
  `P(a || b)`. This is `poseidon2_compress_with_capacity(a, b).0` in `openvm-stark-sdk`, and the
  output of a lookup on the recursion circuit's `Poseidon2CompressBus` with input `a || b`.
- `ZERO` is the digest of eight zeros.

## 2. The object hash

Every hashed object has a **header** `H`, which is 8 field elements, and a **payload**, which is a
sequence of `k` digests `D1, ..., Dk`. Its digest is

```
hash(H; )            = compress(H, ZERO)
S_0                  = H
S_i                  = compress(S_(i-1), D_i)       1 <= i <= k
hash(H; D1, ..., Dk) = S_k                          k >= 1
```

It costs `max(1, k)` permutations.

Rules for headers:

1. `H[0]` is the object's **tag** (section 3). Tags are unique across all object kinds.
2. `H[1..]` holds the object's small fields in the order the tables below give, followed by zeros.
   A small field is an integer in `[0, 2^30)`; booleans are 0 or 1. An importer must reject an
   input whose small field would be `2^30` or more. Lean imposes no such limit; none is expected
   to be reached.
3. The tag and the small fields determine `k`. Hence two objects with the same header have
   payloads of the same length.

**Packed sequences.** A sequence of small values `v0, ..., v(n-1)` (Nat digits, code points) is
stored as follows. The header holds `n` and then the first values inline, as many as fit, which is
6 for every packed kind here. The remaining values `v6, v7, ...` are cut into blocks of 8, the last
block padded with zeros, and each block is one payload digest, in order, after any other payload
digests of the object. The number of blocks is `ceil(max(0, n - 6) / 8)`. Unused inline slots are
zero.

**Lists of digests.** A list is an object whose header holds a list tag and the length `n`, and
whose payload is the `n` digests in order.

**Binding.** The first half entering each permutation is a header or the result
of an earlier absorption. For a fixed header, arity is fixed even when its empty
payload is represented by one zero block. A proper prefix of a longer absorption
is an intermediate value, not a second completed encoding with that header.
Working backwards from equal outputs, identical final inputs allow removal of
a common suffix. Different inputs with the same truncated output require a
collision on *reachable* inputs. If one history reaches its header while the other still has absorptions
left, that header equals an intermediate state of the other history. The identical-input argument alone does not exclude
this event.

In an ideal width-16 permutation, write N = p^8. Fresh forward output halves
collide with birthday probability of order q²/N after q queries. Inverse queries
can prescribe the output half, so this bound alone does not apply to arbitrary
compression inputs. A candidate inverse input must connect to a reachable
carried half, including any allowed initial header. A fresh uniform half hits
a set of h headers with probability h/N (up to sampling without replacement).
Header hits do not by themselves establish a second opening. The common suffix
must realize the other header's prescribed length, payload and use-site checks.
Binding for completed, possibly differently typed openings of the concrete
Poseidon2 constructions is an assumption. The backend proof-security calculator
does not measure it.

**Recursor imports (decision 87).** A locally valid INFO_REC opening passes K's
metadata, count and rule-chain checks. When the import does not bind its type,
the first payload is an opaque digest. Unused rule items can also be opaque.
For one prescribed count there are h = 2(2^28)^5 possible K headers. In the
ideal-permutation model the expected number of matching-count pairs among q
candidate inverse first halves at a common truncated output is approximately
q(q−1) M h²/(2N²), for M eligible counts and N=p^8. The pair scale
N/(h sqrt(M)) is about 2^98.3 if only M=2^16 rule counts are eligible.
K does not enforce that restriction. Its 28-bit range check on numRules admits
M=2^28 counts, giving a pair scale of about 2^92.3 before trace limits.
Both figures concern two freely chosen local openings with equal remaining
rule items. For a recursor info anchored by an honest admission, the ideal-model
work scale for a targeted second opening is N/h, about 2^106.3. No second
opening of an honestly admitted info or proof of a false declaration has been
shown. For a recursor info authenticated by admission or a before-root
interpretation, assume it is infeasible to supply a conflicting opening usable
by the kernel in that interpretation. Section 7.2 of the design permits
arbitrary before roots. Local consistency alone cannot discharge that premise.

## 3. Tags

| Tag | Name | Header after the tag | Payload |
|---|---|---|---|
| 1 | `LEVEL_ZERO` | | |
| 2 | `LEVEL_SUCC` | | level |
| 3 | `LEVEL_MAX` | | level a, level b |
| 4 | `LEVEL_IMAX` | | level a, level b |
| 5 | `LEVEL_PARAM` | index i | |
| 6 | `LEVEL_LIST` | length n | n levels |
| 16 | `EXPR_BVAR` | de Bruijn index | |
| 17 | `EXPR_SORT` | | level |
| 18 | `EXPR_CONST` | | address, level list |
| 19 | `EXPR_APP` | | function, argument |
| 20 | `EXPR_LAM` | | binder type, body |
| 21 | `EXPR_PI` | | binder type, body |
| 22 | `EXPR_LET` | | type, value, body |
| 23 | `EXPR_PROJ` | field index | structure address, term |
| 24 | `EXPR_NAT` | n, then up to 6 digits | digit blocks |
| 25 | `EXPR_STR` | n, then up to 6 code points | code point blocks |
| 26 | `EXPR_SELF` | inductive index i | level list |
| 32 | `NAME_ANON` | | |
| 33 | `NAME_STR` | n, then up to 6 code points | prefix name, code point blocks |
| 34 | `NAME_NUM` | n, then up to 6 digits | prefix name, digit blocks |
| 48 | `ADDR_AXIOM` | u | name, type |
| 49 | `ADDR_DEF` | u | name, type, value |
| 50 | `ADDR_THM` | u | name, type |
| 51 | `ADDR_OPAQUE` | u | name, type, value |
| 52 | `ADDR_BLOCK` | u, numParams, numTypes | one `IND_SPEC` per inductive, in block order |
| 53 | `IND_SPEC` | numCtors | name, type, then for each constructor in order its name and its type (types block-relative) |
| 54 | `ADDR_MEMBER` | role, i, j | block address |
| 58 | `BLOCK_INTERFACE` | | structural root, interface root |
| 59 | `MEMBER_INTERFACE` | role, i, j | relative info |
| 60 | `MEMBER_REFERENCE` | role, i, j | empty |
| 61 | `MEMBER_INTERFACES` | member count | ordered member interface digests |
| 55 | `ADDR_QUOT_PKG` | | address of `Eq` |
| 56 | `ADDR_QUOT` | kind | quotient package address |
| 64 | `INFO_AXIOM` | u | type |
| 65 | `INFO_DEF` | u | type, value |
| 66 | `INFO_THM` | u | type |
| 67 | `INFO_OPAQUE` | u | type |
| 68 | `INFO_IND` | u, numParams, numIndices, numCtors, isRec | type |
| 69 | `INFO_CTOR` | u, numParams, numFields | type |
| 70 | `INFO_REC` | u, numParams, numIndices, numMotives, numMinors, k, numRules | type, then each `REC_RULE` |
| 71 | `REC_RULE` | nfields | constructor address, rhs |
| 72 | `INFO_QUOT` | u | type |
| 80 | `AXSET` | n | n axiom addresses, sorted |
| 81 | `CORE` | | address, info, axiom set |
| 82 | `LEAF` | | core |
| 83 | `NODE` | | absorb left, then right (section 7) |
| 84 | `EMPTY` | | |
| 85 | `EXPORT_NODE` | | left, right |
| 86 | `EXPORT_EMPTY` | | |
| 87 | `IMPORTS` | count n | n cores in occurrence order |

Tags 7 to 15, 28 to 31, 35 to 47, 58 to 63, 74 to 79, 88 to 89, and 91 and above are reserved. Section 4.1 allocates 27, 57, 73 and 90.

### Header counts and arities

Divide each count below by N = p^8 for its fraction of the eight-limb space.
These are header-format counts under scalar range checks. Store availability,
trace-height limits, and equality to a particular declaration may further
restrict a use site. K's `Spec::range` reconstructs the value from a 16-bit low limb and a
12-bit high limb, each checked against its own range table, hence R = 2^28. The native
format has B = 2^30. K opens admitted slot names with the R bound on component depth and length. When it constructs recursor names,
the NAME_STR headers encode `rec` or `rec_1` through `rec_99` (100 headers).
For native name constructors substitute B for R. Quotient templates are constants in K.

| Tags | Count per tag | Payload arity in table order |
|---|---:|---|
| 1, 2, 3, 4 | 1 | 0, 1, 2, 2 |
| 5, 16 | R−1 | 0 (the range-checked parameter or loose-variable bound also includes index+1) |
| 6, 80, 87 | R | n |
| 17, 18, 19, 20, 21, 22 | 1 | 1, 2, 2, 2, 2, 3 |
| 23, 26 | R, at most R−1 respectively | 2, 1 (self index is a position in a bounded array) |
| 24, 25 | F(R,d,true), F(R,c,false) | blocks(n) |
| 27 | R−1 | 1 |
| 32 | 1 | 0 |
| 33, 34 | F(R,c,false), F(R,d,true) | 1+blocks(n) |
| 48, 49, 50, 51 | R | 2, 3, 2, 3 |
| 52 | R²(R−1) for nonempty blocks | numTypes |
| 53 | R | 2+2 numCtors |
| 54 | R²+2R under the role and index field bounds | 1 |
| 55, 56 | 1, 4 | 1 |
| 57 | 1 | 1 |
| 64, 65, 66, 67 | R | 1, 2, 1, 1 |
| 68, 69, 70, 71, 72 | 2R⁴, R³, 2R⁶, R, 2 | 1, 1, 1+numRules, 2, 1 |
| 73 | 1 | 0 |
| 81, 82, 83, 84, 85, 86 | 1 | 3, 1, 2, 0, 2, 0 |
| 90 | 4+R² | 2 |

Here blocks(n) = ceil(max(0,n−6)/8), d = 2^24 and c = 0x110000−0x800.
F(M,a,t) counts padded inline strings by length. It is one for length zero,
plus the sum of a^(n−1) times (a−1 if t else a) for n=1 through 6,
plus (M−7)a^6 for 7 ≤ n < M. The nonzero final Nat digit is outside the
header for n>6. Recursor k and inductive isRec are boolean even on import.
The INFO_REC fraction is about 2^−78.3 in K. Scalar restrictions alone give
no 124-bit generic separation estimate. The same count with B replacing R
in native INFO_REC gives about 2^−66.3.

Fixed arities come from constructor-specific lookups. Level arrays begin at
length zero and each snoc adds one. Axiom prefixes count from one to the
opened set length. Literal rows start after six inline positions, advance
eight at a time and end exactly at n. Each block type contributes one spec,
each constructor contributes two fields to its spec, and each rule contributes
one digest after the recursor type. The direct, family and nested admissions
must use the counts of these same traversals. An imported recursor binds its
rule-chain index to numRules, even when individual rules are unused. Every prefix calculation must bind the complete initial header, including
all inline literal values and all recursor fields. A level-list prefix
state depends on the final list length as well as the prefix array id.
Only lists with the same header may share that prefix computation.
Names follow the native traversal. Opaque digests do not certify a new opening.

The largest K header domains by scalar checks are NAME_NUM and EXPR_NAT, approximately
2^−75.3 of the state space. For a prescribed nonzero block count its
fraction is at most 8d^6/N, approximately 2^−100.3. Its blocks must also
pass the digit and padding checks. For EXPR_STR, the corresponding fractions
are about 2^−98.7 across all K lengths and 2^−123.7 at fixed positive block
count. Native NAME_NUM and EXPR_NAT have header fraction about 2^−73.3,
and native NAME_STR and EXPR_STR about 2^−96.7, since the native count bound
is 30 bits. A valid header hit still requires compatible suffix length and
payload fields, including the prefix name for a native name.
INFO_REC at a prescribed rule count has
fraction 2R^5/N, approximately 2^−106.3. At a K recursor import the type
digest can remain opaque: `bind-type` gates the expression lookup, while
RecData, the rule chain and (when k=1) RecK are independent of that flag.
A rule item is a supplied digest until a consumer opens it. Security of
these openings cannot be justified by requiring every type to be opened.
Section 13 question 11 of the design distinguishes fixed-count and
variable-count comparisons.

The first absorbed block has the following constraints. Each entry describes
the corresponding opening, including the weakest permitted import binding.

| Tags | First block |
|---|---|
| 1, 5, 16, 32, 84, 86 | ZERO |
| 2–4, 6, 17, 19–22, 26 | A level, expression or level-list digest checked through its provider (ZERO for an empty list). |
| 18, 23 | Address authenticated for a slot. Some imported addresses are opaque. |
| 24, 25 | ZERO for no overflow, otherwise range-checked and canonically padded digits or scalars. |
| 33, 34 | Prefix name digest. A native name computes its prefix recursively; K accepts a prefix digest when it constructs a recursor suffix. |
| 48–51, 53 | Name digest, opaque at a slot. |
| 52 | Member-spec digest, computed at admission and supplied in an independent block opening. |
| 54–56 | Block, Eq address or quotient package digest respectively. The quotient package and its members are pinned in K. |
| 64–70 | Type digest computed at admission. Imports can carry it without binding a local expression. |
| 71, 72 | Constructor address from a slot or a checked member address, and type of a pinned quotient respectively. |
| 80 | Address constrained by set order, or ZERO if empty. |
| 81, 82 | Address and core respectively. L opens the complete core at each export leaf. |
| 83, 85 | Left child, arbitrary at an accumulator node, or authenticated by the K export-tree lookup. |
| 87 | Verified import core, or ZERO for no imports. |
| 27 | Checked open digest of the very fvar row’s carried type. |
| 57 | Checked fact digest. |
| 73 | ZERO. |
| 90 | Checked left expression or level digest for the selected kind. |

## 4. Levels, expressions, names

**Levels.** `zero`, `succ l`, `max a b`, `imax a b`, `param i`, with `i` the position of the
universe parameter in the declaration's parameter list, starting at 0. Levels are hashed as given,
never normalised. A level list (the universe arguments of a constant) is a `LEVEL_LIST`; the empty
list is `hash([6, 0, 0, ...]; )`.

**Expressions.** As in the tag table. Binder names, binder info, the `nondep` flag of `let`, and
metadata nodes are not hashed: an `mdata` node has the digest of the expression it wraps. Free
variables never occur in hashed declarations. Section 4.1 defines their boundary encoding. `EXPR_CONST` takes the referenced declaration's address
(section 5) and the digest of its universe arguments. `EXPR_PROJ` takes the address of the
structure (an inductive type, section 5.2), the field index as exported (starting at 0), and the
term.

**Export erasure.** A leaf denotes the declaration after erasure. Before assigning an
address, readers check the following conditions. Class A preserves kernel admission,
B requires a syntactic restriction, and C can affect the C++ kernel's search (design
section 5.5). Generated fields and proof witnesses have different roles as noted below.

| Export representation | Class and reason |
|---|---|
| Binder names, including let names, and binder info | A. Variables are de Bruijn indices. Kernel expression equivalence ignores binder names and info (`expr_eq_fn<false>`); generated binder info affects elaboration. |
| `mdata` expression and payload | B. Inductive admission inspects constructor spines, result heads, parameter arguments and nested applications syntactically. Metadata can hide a binder annotation from `consume_type_annotations`, including after unfolding. Quotient initialization compares the types of `Eq` and its constructor structurally. The four exported quotient signatures represent kernel-generated terms. Projection typing itself sees through outer metadata by taking weak head normal forms of the major type and constructor telescope. |
| Metadata admission policy | Readers accept chains of metadata wrappers at the root of a theorem or opaque value. Inference checks the enclosed value. Every other reachable position of an addressable declaration must be metadata-free, including recursor types and rule bodies. Unused expression rows contribute nothing. This conservative restriction also excludes some Lean-accepted metadata, for example in ordinary field domains and definitions. |
| Let `nondep` | B. Let typing and substitution ignore this flag, but kernel expression equivalence compares it, including when identifying equal nested specializations. Readers require the canonical false flag. |
| Universe parameter names | A for consistent renaming of distinct bound names. B for duplicate binders (`environment.cpp`) and the parameter lists of kernel-generated quotient signatures (`quot.cpp`). Readers check distinctness before positional encoding and require `u` or, for `Quot.lift`, `u, v`. Parameter order and level expression structure are preserved. |
| Definition reducibility hints | C. Lazy delta reduction uses the hints to choose the next side to unfold, which can determine whether evaluation reaches a resource guard. |
| Theorem proof | Existential witness, outside A–C. Lean checks the supplied proof. Admission proves that **some** proof has the statement's type and the declared axiom bound. A theorem address or statement-only publication never identifies a particular exported proof. The verifier accepts a statement-only theorem record with its value omitted. The importer and tracer require the proof term. An opaque value is committed in the address even though its info omits it. |
| Safety, partiality | B. Safety affects recursive definitions and permitted dependencies (`environment.cpp`). Only safe declarations have addresses. Inductive member records must agree with the block's safety. |
| Simple declaration `all` | A. Informational membership for a single exported constant. Kernel admission of a mutual definition uses the declaration array itself and requires unsafe or partial safety; safe declarations here are individual declarations. |
| Inductive and recursor `all`, constructor ownership, index, shared parameters, recursor record order | B for block membership and parameter consistency. The kernel generates these records from the declaration. The ordered inductive and constructor lists and member addresses encode ownership and index. Readers check each constructor's owner, position in its owner's list, shared parameters and field count against rules that name it. Every listed constructor must have exactly one record. Recursor order in the file is immaterial because names identify the generated recursors. |
| `numNested`, `isReflexive` | A as declaration inputs. These describe results computed by the kernel. The original inductive declaration has neither field. Nested admission justifies the auxiliary construction and recursor interfaces separately. |
| Natural and numeric name spellings, string and name component escapes | A. Decimal parsing preserves the natural, and JSON decoding preserves the scalar sequence. Digit packing preserves the value, including zero; strings have no Unicode normalization. |
| Intern table IDs, sharing, export header and serialization order | A for a well-formed export of the same ordered declarations. IDs resolve to the referenced terms and structural names. Each structural name must have a single table ID. The format version selects the decoder; exporter identification has no kernel meaning. Declaration dependency order still matters. |
| Block-relative constants and derived names | A. A self index identifies the ordered inductive member. Recursor and quotient names follow their roles. Ordinary constant and projection-owner names resolve to named addresses. |
| Axiom-set order and repeated dependencies | A. The set asserts an upper bound on assumptions; sorting and deduplication preserve membership. |

**Nat literals.** In the export, `natVal` holds a JSON string and a numeric name component
(`num.i`) holds a JSON number. Both require ASCII decimal digits with no leading zero except
for zero itself. Signs (including `-0`), exponents, fractions and the opposite JSON type are rejected.
The value in base `2^24`, least significant digit first, without trailing zero
digits; zero has `n = 0` digits. Digits are packed as in section 2. A value below `2^144` therefore
costs one permutation.

**String literals.** The sequence of Unicode scalar values of the string (what Lean's `String.data`
holds, and what the kernel's expansion to `String.ofList` uses), one per element, packed as in
section 2. `n` is the number of scalar values, not of bytes.

**Self-references (block-relative mode).** When hashing the content of an inductive block
(section 5.2), a constant whose address would be the inductive type at position `i` of that same
block is hashed as `EXPR_SELF` with index `i` and the constant's level list. Every other node,
including references to other blocks, is hashed as usual. A term that does not mention the block's
own types therefore has the same digest in both modes. Outside the block content (in infos, in
dependents) the same constant is an ordinary `EXPR_CONST` with the member's address.

**Names.** A declaration's name is part of its address (section 5). K opens admitted slot names,
checks constructor suffixes at nested sites and derives recursor names. The verifier computes
the digest from the exported name. `anonymous` is
`NAME_ANON`. `str p s` is `NAME_STR` with the code points of `s` packed as in section 2 and the
digest of `p` as the first payload digest, before the blocks. `num p i` is `NAME_NUM` with `i` in
base `2^24` digits as for Nat literals, and the digest of `p` first.

### 4.1 Open operands of judgment entries

Use the object hash of section 2 with the following headers. Brackets give the
small fields in order. Unused header limbs are zero. Tags and field counts
below are normative. They occur only at the judgment boundary.

| Tag | Object | Fields | Payload in absorption order |
|---|---|---|---|
| 27 | EXPR_FVAR | fv-level d | open digest of carried type |
| 57 | ADDR_FACT | none | fact digest |
| 73 | INFO_FACT | none | empty |
| 90 | FACT | kind, left offset, right offset | left operand, right operand |

FACT is a tagged fact over ordered digests. K accepts exactly kinds 1 Check,
2 Infer, 3 Red, 4 DefEq and 5 LvlLeq. Kinds 1–4 take two expression
digests in catalog order and require zero offsets. Kind 5 takes two ordinary
level digests and their respective natural offsets, each in [0, 2^28) at the certificate and K boundary. Future
facts require an assigned kind and checked operand schema. If they need a
different arity, assign a new payload encoding without changing the CORE.
All fields obey section 2 and K's range checks. The header domains are bounded
by R−1 for tag 27 (fvb=d+1 is checked), one each for 57 and 73, and 4+R²
for 90. Tag 73 absorbs ZERO. The other three absorb checked digests.

Use section 4's ordinary recursive level and expression encodings. For a
free-variable row fvar(d,A) bind its fields by lookup and compute
hash(H(27,d); open-digest(A)). Its carried type has lbr=0 and fvb≤d.
Strict child order terminates hashing. Thus equal type digests bind recursively
equal structural types under the section 2 assumption, independently of IDs.
A closed term has its usual digest. Only OpenExprHash provides the tag-27
case. ExprHash and BlockHash cannot consume an OpenExprHash result. No EXPR_SELF is permitted in a judgment opening.
Both top-level expression operands have lbr=0. Universes are positional in
both operands and the entire transitive support; no implicit instantiation or
normalization occurs. Let F = hash(H(90,kind,kl,kr); left, right).

```
address = hash(H(57); F)
info    = hash(H(73); empty)
axioms  = hash(H(80,0); empty)
core    = hash(H(81); address, info, axioms)
```

Here “empty” denotes zero payload items, hence one ZERO compression under
section 2. CORE, LEAF, both canonical trees and the counted occurrence fold
keep their section 7 encodings. Declaration address and info openings use their
original tags and closed expression mode.

## 5. Declarations

`u` is always the number of universe parameters of the declaration, and `name` the digest of its
Lean name (section 4). Binding the name makes a constant's identity its name together with its
content: two declarations with the same content and different names have different addresses.

### 5.1 Simple kinds

| Kind | Address | Info |
|---|---|---|
| axiom | `ADDR_AXIOM [u]; name, type` | `INFO_AXIOM [u]; type` |
| definition | `ADDR_DEF [u]; name, type, value` | `INFO_DEF [u]; type, value` |
| theorem | `ADDR_THM [u]; name, type` | `INFO_THM [u]; type` |
| opaque | `ADDR_OPAQUE [u]; name, type, value` | `INFO_OPAQUE [u]; type` |

Reducibility hints, the `all` lists of mutual definitions, and safety are not hashed. `unsafe` and
`partial` declarations are dropped before hashing and have no address.

### 5.2 Inductive blocks

A block is a list of inductive types `I0, ..., I(m-1)` in the order Lean exports them (the order of
the `all` list), with shared `u` and `numParams`. Inductive `Ii` has a type and constructors
`Ci,0, ..., Ci,(ci-1)` in the order of its `ctors` list.

```
spec_i  = hash(IND_SPEC [ci]; N(Ii), T(Ii), N(Ci,0), T(Ci,0), ..., N(Ci,(ci-1)), T(Ci,(ci-1)))
                                       N = name digest, T = block-relative digest
structure = hash(ADDR_BLOCK [u, numParams, m]; spec_0, ..., spec_(m-1))
```

Members and their addresses, `hash(ADDR_MEMBER [role, i, j]; block)`:

| Member | role | i | j |
|---|---|---|---|
| inductive type `Ii` | 0 | i | 0 |
| constructor `Ci,j` | 1 | i | j (its position, Lean's `cidx`) |
| recursor `Ii.rec` | 2 | i | 0 |

Members' names are fixed by the block: types and constructors are named in the specs, and the
recursor of `Ii` is the constant named `Ii.rec`. lean4export lists the recursors of a mutual
block in no fixed order, so an importer identifies them by name, not by position in the export.

A block itself is not a leaf. Its members are, and every member carries the axiom set of the whole
block (`DESIGN.md` section 6.4).

Infos of the members. All terms here are hashed in normal mode, so a reference to a member of the
block is an `EXPR_CONST` with the member's address.

| Member | Info |
|---|---|
| inductive type | `INFO_IND [u, numParams, numIndices, numCtors, isRec]; type` |
| constructor | `INFO_CTOR [u, numParams, numFields]; type` |
| recursor | `INFO_REC [u', numParams, numIndices, numMotives, numMinors, k, numRules]; type, rule_0, ..., rule_(numRules-1)` |
| recursor rule | `REC_RULE [nfields]; constructor address, rhs` |

The address also commits to those same info preimages in relative mode. Whenever a constant,
projection owner, or rule constructor names a member of this block, its address in the preimage
is replaced by `hash(MEMBER_REFERENCE [role, i, j]; ∅)`. External references use their ordinary
addresses. The relative infos are wrapped and ordered by ascending `(role, i, j)`.

```
item       = hash(MEMBER_INTERFACE [role, i, j]; relative_info)
interfaces = hash(MEMBER_INTERFACES [number of members]; ordered items)
block      = hash(BLOCK_INTERFACE []; structure, interfaces)
```

The fields are the ones Lean's type checker reads when it checks dependents: `isRec`,
`numIndices`, and the number of constructors decide whether a type is structure-like (eta and
projections); the recursor fields and rules drive iota reduction and K-like reduction. `u'` is the
recursor's own number of universe parameters (one more than the block's when it eliminates into
any universe). Lean's informational fields `isReflexive`, `numNested`, `cidx`, and `all` are not
hashed; `cidx` and the inductive of a constructor are in its address. Rules are listed in the
order of Lean's `rules` array, which is constructor order. The canonical info is the one computed
from Lean's export; the circuit certifies that it is sound (`DESIGN.md` section 8.9).

### 5.3 Quotients

```
package  = hash(ADDR_QUOT_PKG; address of Eq)
member   = hash(ADDR_QUOT [kind]; package)        kind: Quot 0, Quot.mk 1, Quot.lift 2, Quot.ind 3
                                                  (the kind fixes the name: Quot, Quot.mk, ...)
info     = hash(INFO_QUOT [u]; type)
```

## 6. Axiom sets

The axiom set of a declaration is the set of axiom addresses defined in `DESIGN.md` section 6.4.
Its digest is `hash(AXSET [n]; a1, ..., an)` with the addresses sorted in increasing order and
without duplicates. The order compares two digests element by element, as canonical integers,
starting at element 0. The empty set is `hash([80, 0, 0, ...]; )`.

## 7. Cores, leaves, trees

```
core   = hash(CORE; address, info, axiom set)            3 permutations
leaf   = hash(LEAF; core)                       1 permutation
node   = compress(compress(H(83), left), right)                          2 permutations
EMPTY  = hash(EMPTY; )
```

H(83) is the eight-limb header with tag 83 and seven zeros. The name is inside
the address. A tree is `EMPTY`, a leaf, or a `NODE` of two trees (DESIGN.md section 7.1).

**Canonical shape.** For a list `x1, ..., xn` of items and a node constructor `N`, the canonical
tree is: `E` (the empty tree) for `n = 0`; `x1` for `n = 1`; otherwise, with `m` the largest power
of two strictly below `n`, `N(tree(x1..xm), tree(x(m+1)..xn))`. This is the shape of RFC 6962
(Certificate Transparency) Merkle trees.

**Batch export tree.** The public value `exports` of a kernel proof is the canonical tree over
the sequence of admitted declaration or exported judgment cores selected by the prover through numbered export leaves. The
certificate trace numbers leaves in certificate order. Valid traces can choose another order. Each selected admitted slot supplies exactly one leaf. Distinct admitted slots may carry equal declaration core values. Separate judgment openings can repeat a judgment core. The tree uses `N = EXPORT_NODE` and
`E = hash(EXPORT_EMPTY; )`, with distinct tags for its core items and the accumulator's leaves.

**Batch imports.** Hash the ordered occurrence sequence with H(87,n).
For n=0 use compress(H(87,0), ZERO). K and L check that the initial count
equals the number of live import occurrences. This binds arity without
adding public limbs. For repeated cores absorb once per occurrence.

**Link output.** The subtree a link proof contributes is the canonical tree over the batch's leaves,
in the same order, with `N = NODE` and `E = EMPTY`.

## 8. Nested inductive blocks

A nested block is a declaration of original types `I0, ..., I(m-1)`, in the order of their `all`
list, with shared `u` and `numParams`, some of whose constructor types mention the block's types
inside the arguments of another inductive type (a *container*, such as `List` in
`Rose.node : List (Rose α) → Rose α`). Lean's kernel admits it through an auxiliary mutual block:
the original types followed by one copy of each container block specialized to each nested
occurrence. The encoding hashes only the original declaration and Lean's exported members:

- **Block address.** The structural root opens the original types and constructors. The interface
  root opens every public member, including the original and auxiliary recursors. The private
  auxiliary types, constructors, and recursors used to derive them have local structural addresses.
- **Members.** `hash(ADDR_MEMBER [role, i, j]; block)` with:

  | Member | role | i | j |
  |---|---|---|---|
  | original type `Ii` | 0 | i | 0 |
  | constructor `Ci,j` of `Ii` | 1 | i | j (its position in `Ii`'s `ctors` list) |
  | recursor `Ii.rec` | 2 | i | 0 |
  | auxiliary recursor `I0.rec_k`, `k = 1, 2, ...` | 2 | m + k - 1 | 0 |

  The auxiliary recursors continue the recursor index after the original types, in the order of
  `k`, which is the order of the auxiliary types in the auxiliary block. All of them are named
  after the first original type: `I0` followed by the string component `rec_k`, with `k` in
  decimal. The auxiliary block's types and constructors are not members of the block and have no
  address in it.
- **Infos.** As in section 5.2, all terms in normal mode:

  | Member | Info |
  |---|---|
  | original type | `INFO_IND [u, numParams, numIndices, numCtors, isRec]; type`, with the original type's index and constructor counts; `isRec` is Lean's, which the kernel computes on the auxiliary block: true when a binder domain of some constructor type of the auxiliary block mentions one of its types (`is_rec` in `third_party/lean4-kernel/kernel/inductive.cpp`) |
  | constructor | `INFO_CTOR [u, numParams, numFields]; type`, with the original (nested) constructor type |
  | recursor, original or auxiliary | `INFO_REC [u', numParams, numIndices, numMotives, numMinors, 0, numRules]; type, rule_0, ..., rule_(numRules-1)` |
  | recursor rule | `REC_RULE [nfields]; constructor address, rhs` |

  A recursor's type and rule right-hand sides are Lean's exported ones: the auxiliary block's
  recursor type and rules with every auxiliary type and constructor replaced by the container
  application it stands for (the restoration that the circuit checks, `docs/rules.md`
  section 9.3). `u'` is the recursor's own universe count (one more than `u` when it eliminates
  into any universe). `numIndices` is the recursor's own type's index count (for an auxiliary
  recursor, the specialized container type's). `numMotives` is the number of types of the
  auxiliary block (`m` plus the number of auxiliary types) and `numMinors` the number of its
  constructors. The K flag is always 0: the auxiliary block has at least two types. The rules
  are in constructor order of the recursor's type in the auxiliary block. The constructor address
  of an original recursor's rule is the original constructor's member address; that of an
  auxiliary recursor's rule is the address of the **container's constructor** that the auxiliary
  constructor specializes (an external constant, for example `List.cons`); `nfields` is the
  auxiliary constructor's field count.
- **Axiom set.** The union over the original types and constructors (`DESIGN.md` section 6.4);
  every member carries it. The restored recursor types and rules add no axiom outside it.

The test vector `rose` in `crates/vlean-hash/vectors/` fixes this layout for a block with one
original type, two constructors, and one auxiliary recursor whose rules name external
constructors.

**Known non-canonicity.** The address depends only on the original declaration, but a recursor's
info hashes its restored type and rules, which contain the specialized container types. The
circuit accepts any equivalent spelling of the universes that specialization produces
(`docs/rules.md` section 3.10), so two certificates can publish different recursor infos at one
address. Every spelling is sound; the honest recorder reproduces the kernel's spelling and hence
Lean's export (`DESIGN.md` sections 8.9 and 11.9).

## 9. Not covered

Primitive addresses used by kernel rules are specified in `DESIGN.md` section 8.10.

## 10. Test vectors

The JSON object in `vectors/vectors.json` identifies v3 in its `format` string.
Its `cases` array gives named cases with typed inputs
and an `expect` map. Each digest is eight canonical integers in limb order.
A digest argument is a literal `{"digest":[...]}` or an earlier output
`{"ref":"case/field"}`. The case schemas are in the vector directory README.
Both the Rust tests and the independent Python checker must reproduce the same outputs.
