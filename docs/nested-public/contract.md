# The nested public certificate: bus contract

This is the specification of the rule families of the nested public certificate
(`docs/rules.md` section 9.5): the conventions every family follows (section 0), each family's
buses and rules (section 1), and the totals (section 2). The buses are declared in
`crates/vlean-circuit/src/rule/nested_public/contract.tsv`, from which
`scripts/nested-public-contract.py` generates the `Bus` variants, the circuit's message builders
and the reference checker's facts. Each family's rule inventory is `docs/nested-public/<family>.md`
and its schema `<family>.json`.

**Citations.**
* `RC` is `fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean`; `NestedPublic*.lean`,
  `NestedSources.lean`, `NestedLiteral.lean` and `Block.lean` are in `fv/Spec/Rules/Families/`.
* Every other Lean file named without a directory is con-leche's (the revision pinned in
  `fv/lake-manifest.json`), under `ConLeche/`: `Kernel/` for `CoreDefs`, `Expr`, `ExprOps`,
  `Install` and `Level`; `Kernel/Inductives/` for `BlockInstall`, `BlockShape`, `ClassRead`,
  `FieldTele`, `GenRec`, `IotaEq`, `IotaRead`, `Positivity`, `RecCheck`, `StreamRecs` and
  `StructParts`; `Verify/` for `Shift`; `Verify/Inductives/` for `PosDeriv`. The `.lean` suffix
  may be omitted, `CL:` also marks a con-leche path, and a bare `:n` cites the file named last.
* `K<n>` labels a con-leche function and `C<n>` a field of the relaxed certificate (a trailing
  letter is a sub-clause of the field); the tables at the end give each label's source.
* `S0`, `F1`, `C2` and `G3` name the four views: the source view, and the views extended by the
  formers, by the constructors and by the generated recursors.
* Rust paths are relative to `crates/vlean-circuit/src/`; `1c75dc83:` cites the removed nested
  pipeline at that revision.

## 0. Encodings and global rules

**Field types.** `E` expression id, `L` level id, `EA` expression array id, `LA` level array id,
`C` slot id, `N` natural (28-bit, auto range-checked), `D` 8-limb digest, `AX` axiom-set id.

**Existing relations read as literally the same function:**
* `Spine` (getAppFn/getAppArgs), `Apps` (mkAppN), `Concat` (`++`); and, owned by
  `level`, `LConcat` (`++` on level arrays).
* `Get`/`LGet` (index from the front, `docs/rules.md:125–133`), `ArrayReverse`.
* `IndMember` (slot membership in a const array, `rule.rs:522–544`; slot ids are unique, so both
  bits are sound).
* `Contains`, **positive bit only**.
* Store records (kind, fields, `lbr`, `fvb`, `lpb`; slot record `kind, u, ty, rank, name`); level
  `positive`.
* Context facts: `ConstType`, `ConstValue`, `IndData`, `CtorData` (ranked); `CtorOf`, `Address`
  (unranked); `AdmissionSpan`, `InterfaceAdmission`; the axiom-set relations (`AxiomUnion`,
  `axiom::set`).
* Also:
  * `LevelParams(us, start)` (`rule.rs:371–383`: `us = [param start, …]`);
  * `ExprHash` (closed digest; for a literal, the validated digest of `literal.rs:118`);
  * `NatBounded` (`literal.rs:87`);
  * `BlockHash` (block-relative digest, `hash_air.rs`);
  * `BlockAxioms`.
* `PiTail(t, n, tail)` (`fv/Spec/Rules/InductiveStructural.lean:77`;
  `Bus::PiTail`, `rule.rs:268`).
* `BlockSpecPrefix` (the `block-spec-prefix` AIR, `hash_air.rs`, restored from
  `1c75dc83:hash_air.rs:94–125`).

**Decision 1 (store canonicity).** `store.rs:129–134` (expression ids are
`seq·4+arity`), `:352–449` (levels and arrays are sequenced). Nothing deduplicates, so:
* **Positive equality** (`x == y`, `x = y`) is **id equality**: sound, because one id has one
  record; complete, because the recorder interns.
* **Negative equality** is a **structural disequality** relation, never id inequality:
  * `NpNeq` (expressions, family `occur`);
  * `ClNeq`/`NpLvNeqA` (levels and level arrays, family `level`).
  * The reference is the derived `BEq` on con-leche `Expr`/`Level`: same constructor and equal
    fields, fvar annotations included. Constants compare by slot id (encoding); level parameters
    by raw index (see Level representation).
* Slots and naturals compare by value.
* The `bvar 0` sentinel of `NpRepF` is read from the store record (kind `BVAR`, index 0), never by
  id.

**Names.** A con-leche name is a slot. A list of names is an `EA` of `const(slot, lnil)`. Encoded
names are `Name.num .anonymous c`, so `c ≠ quotName` and `c ≠ natZeroName` always hold.

**Level representation (A2).**
* `motive ↦ param 0`, `num j ↦ param (j+L)`, with `L = large`.
* A stored former or constructor type `T` enters as `T* = NpLInst(T, shLv)`, with
  `shLv = [param L … param (nu-1+L)]`.
* Stored recursor types and rules are already in the representation.
* `ps` codes: `0` = `formals nu` (raw params in `[L, nu+L)`), `1` = `recursorFormals`
  (`[0, nu+L)`).

**Lists.** `[x0, …]` is a snoc array with `Get(a, i) = x_i`. `take`/`drop` are total (`NpTake`,
`NpDropL`). `fv :: fvs` is `Concat(snoc(nil, fv), fvs)`.

**Rule granularity.** Rule lists are checked one to one against the source:
* **One rule per pattern.** For a definition by pattern matching:
  * every arm gives one rule;
  * an or-pattern arm `| p1 | p2 => …` gives one rule per alternative;
  * an `if`/`match` inside an arm gives one rule per branch;
  * a helper inlined into a rule (no relation of its own) gives one rule per case it can reach
    (e.g. `classOfMotiveVar`'s two `none` cases);
  * a wildcard arm `_` gives one rule whose guard negates the earlier patterns. Where a
    wildcard is split by constructor (`phapp` `badkind`/`zero`/`constn`/`other`), the sub-rules
    partition the arm.
  * Arms of the relation's own definition get rules even when the store makes them unreachable.
    Helper cases that cannot arise get none, e.g. `fvarTypeD` on an entry of `NpOpen`'s `fvs`,
    which is always an `fvar`.
* **Store bounds.** Six shift rules use the identity equations checked in
  `fv/Proof/Families/NestedShiftBounds.lean`. The bound comes from the expression
  record. The original structural rules remain available.
  * **no shortcut** for these operations:
    * `repf` (`Positivity.lean:481–491`);
    * `erase` (`RecCheck.lean:134–135`, `replaceFVars` at a total map);
    * `lplow` with a positive lower bound (`allLevelParamsDefined`, `Level.lean:254–265`).
  * **shortcut**, because the definition tests it first:
    * `bocc` `skip` (`hasLooseBVarB`, `CoreDefs.lean:878`; the store's `lbr` is the exact
      `bvarB`, `store.rs:278–292`);
    * `site` `none` (`literalSite`, `NestedPublicSites.lean:22`);
    * `lvleq` `id` (`a == b ||`, `IotaRead.lean:103`);
    * `eq` `id`/`simp` (`isEquiv`, `Level.lean:164–166`).
  * Attribute premises and derived rules using store bounds
    * `Syntax` (vlean `e.lbr`, `e.fvb`, `exprLpb`; C7c);
    * con-leche `bvarB`/`fvarB` on a single term (= `bvarBound`/`fvarRange`, the `lbr`/`fvb`
      recurrences).
    * `looseBVarsBounded`, `hasFvar` and `allLevelParamsDefined` are read through `NpLBB`,
      `NpNoFv` and `NpLpIn`.
    * An `all`/`∀` over a list goes through `NpScopeA`.
    * `nestWalkStack` is checked against its source (`NpFvbAll`).
* **Core list combinators** (`take`, `drop`, `map`, `all`, `any`, `filter`, `contains`) are ported
  by their defining equations, `[]` and `a :: as`. `a :: as` is the index form (`Get(xs, j)`,
  then `drop (j+1)`) where the bus has an index, and `Concat(snoc(nil, a), as)` otherwise.
  Exception: a list built by `List.range` (`NpBvarSeq`, `NpFvarSeq`, `NpMotPos`) is checked
  element by element in index order, because `List.range` is an accumulator loop with no
  structural equation to follow.
* **Carried vs fixed Bools.** A rule whose conclusion carries a Bool computes `&&`/`||`
  arithmetically, reading every operand, when the operand relations are total on its inputs
  (`NpOcc` `app`). A rule that fixes one outcome of an uncarried Bool (premise, `if` condition,
  `filter` predicate), or whose other carried fields depend on the arm (`NpRowClsCtor.at`), gets
  one rule per arm (`scalar-head`, `minors-miss`). Several `∀ x ∈ l` premises over one list may
  share a chain. Two traversals may share a chain only over the same indices, each step
  being its own definition's equation (`NpGenStep`, `NpMinorIhs`).
* **Known restrictions**, where the circuit is deliberately stricter than the Lean (it rejects
  some certificates the Lean accepts):
  * at most 99 auxiliary recursors (`publish-aux` names; `RC:182–183` has no bound);
  * naturals and packed codes `< 2^28` (`N`, `NatBounded`);
  * level `leq` diffs `|diff| < 2^20`;
  * positive equality is id equality, so completeness needs the recorder to intern;
  * every recursor type and rule right-hand side stays inside the block's axiom set, the union
    over the former and constructor types (`family_expression_axioms`): a certificate whose
    recursor type differs from the generated one up to definitional equality and mentions a
    constant with another axiom is refused.
  * Not restrictions (arms no premise of an accepted certificate reads): `nestContainer`'s
    failure, `nonProofHead`'s `find? = none` arm (§1.8), `rootfuel`'s `none` arm (§1.10).
  * Not a restriction either (a premise stated per rule that the Lean rule implies through other
    premises of the same certificate): a level list that instantiates a stored (raw) type covers
    that declaration's universe parameters (§0 "View representation"). It makes each fact hold on
    its own; no certificate the Lean rule accepts has a shorter list at these rules.
* **Positional level substitution.** With `ks = formals n` (distinct), `Level.subst.go`
  first matches at position `i`; this is the level representation above.

**View representation.** Every view entry is `⟨c, ps, encode ps raw⟩`, with `ps` its own
`levelParams`, and the view buses carry **`raw`**, never `T*`:
* sources: `ps = formals arity` (`formals`, `NestedSources.lean:21–22`; `SourceEntry.value`, `:53–54`); `type`
  is the stored `ConstType` term and `value` the stored `ConstValue` term (an alias's is
  `const(target, lnil)`);
* block formers and constructors (views F1 and C2): `ps = formals nu` (`typedEntry`, `extendView`,
  `NestedPublicWalk.lean:20–25`; `formerView`/`ctorView`, `NestedPublicLayout.lean:52–60`);
  `type` is `NpMem.type`/`NpCtorE.type`, never `typeR`;
* generated recursors (view G3): `ps = recursorFormals` (`NestedPublicLayout.lean:21–24`), and the
  type is the witness's `gty` (`generatedConsts`, `NestedPublicRelaxedCertificate.lean:60, 94`).
  Raw and the level representation agree here (motive at 0, `num j` at `j+L`).

`arity = |ps|`. A reader computes `instantiateLevelParams ps us (encode ps raw)` as
`NpLInst(raw, us)` with `us` in the level representation. This is exact because `ps` is distinct and `encode` sends raw
`param i` to `ps[i]`, **provided `|us| ≥ arity`**: `Level.subst` keeps a parameter past `us` as
`param (num j)`, encoded `param (j + L)`, while the raw instantiation leaves raw `param j`. Every
reader therefore states `|us| ≥ arity` itself (`major-outside`, `formerty-outside`,
`ctor-outside`, `partsat-nested`, `ctors-cons`; `|us| = arity` in `const`, `def-delta`,
`pins-outside` and `family_at`, `|shLv| = nu` in `header-mem`/`-ctor`). This refuses no
certificate the Lean rule accepts, whose other premises fix each such list's length to the
declaration's: `PinsAt` (`RC:138–139`, `M.lvls.length = cv.levelParams.length`) through
`classes` (`RC:230–234`) for `major-outside`, through `agree` (`RC:252`) for `formerty-outside`,
and with the sources (`SourceEntry.arity`, `NestedSources.lean:40–42`: a constructor's arity
is its group's `numUniverses`, as its former's; `SourceEntry.value`, `:53–54`) for `ctor-outside` (`targetCtorAt`, `RecCheck.lean:377–380`)
and for `partsat-nested` (`majorsFire`/`ruleShapes`, `RC:288–293`; `streamNestedOk` pins the
nested levels to `M.lvls`); `WalkAt.frame`'s `hinst` and `hkty` (`InstLit`,
`NestedPublicWalk.lean:38`; `KeyAt`, `NestedPublicPositiveWalk.lean:37`) for `ctors-cons`; and
`shape`'s `formals numUniverses` (`NestedPublicLayout.lean:30–36`) for `shLv`. Stated per rule,
it makes each fact true on its own. `T* = NpLInst(T, shLv)` is the level-representation image of a block former's or
constructor's **shape** type (`shape`, `NestedPublicLayout.lean:30–36`). It lives only in
`NpMem.typeR`/`NpCtorE.typeR`, never in a view.

**Codes.**
* `Option Bool`: `0` none, `1` some false, `2` some true.
* `Int` diff: `diff + 2^20`, with `|diff| < 2^20` checked.
* Kind lists: `bvar(c + 8t)`, with `t < 2^25` so `c + 8t < 2^28` (every packed `a·x + b` with
  constant `a > 1` bounds `x` so the code cannot wrap in BabyBear):
  * `NestFieldKind`: `c` = 0 ordinary, 1 recursive, 2 reflexive, 3 inProgress, 4 nested false,
    5 nested true;
  * `ClassField`: `NpKind.code` 0 ordinary, 1 recursive.
* Natural lists (motive positions): `bvar(n)`, compared through their index field.

**Keys and frames.**
* A `NestKey ⟨c, us, ds⟩` is three fields. In a list it is the key term `Apps(const(c,us), ds)`.
* `act` is an `EA` of key terms.
* `prog` is three parallel `EA`s of `prog.reverse`: `pK` (key terms), `pH` (hole fvars), `pB`
  (`bvar(base)`).
* `grp` is `gN: EA` (consts) with `gT: EA` (types).
* `cs` is an `EA` of `const(k, lnil)`, with `nF` from `NpFCtor`.

**Rows.** A `NestCtorNf` is `(ctor: C, lvls: LA, ds: EA, ty: E)`.

**Bundles.** `b: N`: `0` before, `1` former, `2` ctorRow, `3` ctorRec, `4` rules=stream.
* `stage(b)` = 0, 1, 2, 2, 3.
* `view(b)` = S0, F1, C2, C2, G3.
* `ps(b)` = 0, 0, 0, 1, 1.

**Key and anchoring (decision 3).**
* `K = (block: EA, first: N)`. Every keyed bus starts with these two fields.
* **Uniqueness per `K`.** The seal row `np-seal-adm` is R@q. It is unique per rank, because it
  `provide_once`s `InterfaceAdmission(q)` and the interface AIR consumes each rank once
  (`interface.rs:38–41`).
* It `provide_once`s **`NpAnchor(K, q)`**. Exactly one `np-header-hdr` consumes it.
* Every witness table is a chain of `provide_once` tokens `NpChain(K, tab, p1, p2, i, a1, a2)`
  started by `hdr` or by the parent entry, each consumed by exactly one entry row. So each
  `(K, tab, parent, i)` has exactly one entry, and every entry fact (`give`, readable many times)
  has exactly one provider row.
* `a1`, `a2` are running sums, closed against the header counts.
* Derived function facts are functional (one applicable case per input), so duplicates are
  harmless.

**Ranks (decision 4).** From the source:
* **Ranked** (`conclusion`): `ConstType`, `ConstValue`, `IndData`, `CtorData`, `RecData`,
  `RecK`, `Admitted`, `FamilyType`.
* **Unranked** (`give`):
  * `RecItem` (as the ordinary families give it, `rule/family.rs:977`, `rule/inductive.rs:695`);
  * `CtorOf` (`rule.rs:519`), `IndMember` (`:543`);
  * `Address` (`rule.rs:1656`, `rule/quotient.rs:52`, `rule/inductive.rs:380`,
    `boundary.rs:179`);
  * `BlockType`, `BlockSpecPrefix`;
  * store records.
* Every read of "the context before the block" is in an **R@first** row (`rank == first`,
  `r.premise` for ranked facts, so `premise rank < first`).
* An unranked fact about a slot `c` is used only together with the slot record's
  `rank(c) < first`, or with a ranked fact of `c` at `< first`. Imports have rank 0.

**Provide-once balance.** LogUp only balances multisets, so two providers of a token with
two readers would pass. No provide-once fact admits this:
* `InterfaceAdmission(q)`: the interface root AIR sequences ranks and looks up each once
  (`interface.rs:38–41`). So at most one `np-seal-adm` row exists per `q`.
* `NpAnchor(K, q)`: `adm` is its only provider. Admission spans are disjoint and increasing
  (`admission-span`, `rule.rs:1752`: `last < next.first`), so `(block, first)` fixes `q`. At most
  one `adm` row exists per `K`, and the balance makes it exactly one `np-header-hdr` per `K`.
* `NpChain(K, tab, p1, p2, i, ·, ·)`: the only provider that consumes no token is `hdr`, which
  consumes the anchor and starts each top-level table at `i = 0`. Every other provider is an entry
  row. It consumes the token at `i` and provides `i+1` of the same `(tab, p1, p2)`, or `i = 0` of
  its child tab at `(p1, p2)` = its own index. The tab tree has one parent tab per child tab, and
  that index map is injective. By induction on (tab depth, `i`), each coordinate
  `(K, tab, p1, p2, i)` carries at most one provided token of multiplicity one. So the balance
  allows exactly one consuming row per coordinate. A second provider would need a second token at
  its predecessor coordinate, and none exists.
* Table 13 (`auxRule`) is started by the tab-10 (`aux`) entry rows, like every child table.
* `NpOuter` (the publication outer chain) is started and closed by the unique `adm` row, and each
  recursor's `NpInner` (its rule chain) by that recursor's unique `publish-type`/`-aux` row. They
  advance the index by one per row, and the same argument applies.

**Heights.** `h: N` on every recursive keyed judgment; premises satisfy `lt(h', h)`. Structural
relations recurse on store children, or on a decreasing count, index or fuel.

**Negative results (decision 2).** Every `none`, error, `some false`, fuel exhaustion, or total
list operation out of range that some premise reads is derived by a **named rule**. That rule
reads the failing guard as a store field, a numeric comparison, a slot comparison, or a
structural disequality. `stripPis n e = none` is read as `NpPiAll(e).n < n`, which is exact. "No
rule fires" is never used for such a result. An arm that no premise reads (every premise reads
the `some`/success outcome) gets no rule: the throw and `none` arms of `classFieldsOf`,
`classMinorSlot`'s wildcard and `find?`'s `[]` (§1.14), `nestContainer`'s failure, `rootfuel`'s
`none` arm (§1.10) and `nonProofHead`'s `find? = none` arm (§1.8). More generally, a function
the Lean rule reads only at `some`/`true` (or `hasFvar … = false`) is ported at that outcome only;
`docs/rules.md` section 9.5 lists them by family.

---

## 1. Buses and rules by family

Format: `Bus(fields)` — holds iff — ref. Then the rules: `name` — case — reads.

### 1.1 `shift`

| bus | holds iff | ref |
| --- | --- | --- |
| `NpInst1(e:E, v:E, d:N, out:E)` | `out = e.instantiate1 v d` | K1 `CL:Kernel/ExprOps.lean:28` |
| `NpInstL(e:E, vs:EA, d:N, out:E)` | `out = e.instantiateList vs d` | K2 `:552–571` |
| `NpLift(e:E, n:N, c:N, out:E)` | `out = liftLooseBVars n c e` | K3 `:678` |
| `NpInstLift(e:E, vs:EA, d:N, out:E)` | `out = instantiateLift e vs d` | K4 `:943–961` |
| `NpDrop(e:E, n:N, out:E)` | `out = dropVars n e` | K5 `:1161` |
| `NpAbs1(e:E, i:N, k:N, out:E)` | `out = e.abstract1 i k` (by index) | K6 `:740` |
| `NpAbsPre(n:N, c:N, e:E, out:E)` | `out = Expr.abstractPrefix n c e` | K29 `RecCheck.lean:431` |
| `NpRange(e:E, i:N, n:N, c:N, out:E)` | `out = e.abstractRange i n c` | `ExprOps.lean:767` |
| `NpCloseT(ds:EA, j:N, i:N, body:E, out:E)` | `out = closeAt false i j (ds.drop j) body` | `NestedTelescopeRules.lean`, K7 at j = 0 |
| `NpCloseL(ds:EA, j:N, i:N, body:E, out:E)` | `closeAt true` the same way | `NestedTelescopeRules.lean`, K8 at j = 0 |
| `NpLInst(e:E, us:LA, out:E)` | `out = instantiateLevelParams` (positional) | K22 `Level.lean:234` |
| `NpMap(op:N, n1:N, n2:N, n3:N, ea:EA, la:LA, xs:EA, ys:EA)` | `ys = xs.map f_op` | list map |

`NpMap` ops:
* `1` inst1 (`v = Get(ea,0)`, `d = n1`)
* `2` lift (`n1`, `n2`)
* `3` liftj: `List.mapIdx (fun j d => d.liftLooseBVars n1 j)` (K93, `IotaEq.lean:112`) as core's
  `mapIdx.go`: `n2 = 0`, `n3` = suffix index, `ea` = the accumulator; readers pass
  `(n3, ea) = (0, nil)`
* `4` drop (`n1`)
* `5` droplift (dropVars `n1`, then lift by `n2` at cutoff `n3`; the index lift of K93)
* `6` abspre (`n1`, `n2`)
* `7` repf (`f = ea`)
* `8` linst (`us = la`)
* `9` fvtype (`fvarTypeD`)
* `10` instlift (`vs = ea`, `d = n1`)
* `11` erase
* `12` hole: `mapIdx.go (fun i ty => fvar(n1 + i, ty))` (`grpHoles`, `PosDeriv.lean:84–85`), state
  as op 3: `n3` suffix index, `ea` accumulator, read at `(0, nil)`

`ea:EA`/`la:LA` are typed for every op: a reader of an op that ignores them passes a
valid array id, never a bare 0.

Rules (109):
* Six `skip` rules return the same expression id. `inst1`, `instl` and `instlift`
  require `lbr ≤ d`, and `lift` requires `lbr ≤ c`. For `abs1` the guard is
  `fvb ≤ i`. These bounds agree with con-leche's `bvarBound` and `fvarRange`.
  At `fvar i ty`, the store checks `ty.lbr = 0` and `ty.fvb ≤ i` and sets
  `lbr = 0`, `fvb = i + 1` and `lpb = ty.lpb`. For `linst` the guard is
  `lpb = 0`, including annotations. With no parameters the raw and judged
  representations coincide.
* inst1 (`ExprOps.lean:28–40`) — `eq` (`bvar d` ↦ `v`), `gt` (`bvar i`, `i>d` ↦ `bvar(i-1)`),
  `below` (`i<d`), `fvar`, `sort`, `const`, `lit`, `app`, `lam`, `pi`, `let` (binders `d+1`),
  `proj`: 12
* instl (`:552–571`) — `below` (`j<d`), `hit` (`Get`, `NpTake`, `NpInstL`), `high`, `fvar`,
  `sort`, `const`, `lit`, `app`, `lam`, `pi`, `let`, `proj`: 12
* instl `fvhit` uses `ArrayReverse(xs, vs)` and `Get(xs, len(xs) - 1 - (j - d))`.
  It requires `d ≤ j`, `j - d < len(xs)` and an fvar result. The remaining substitutions
  preserve that fvar by `instantiateList_bvar_reverseSubs`. This adds one rule.
* lift (`:678–692`) — `var` (`i ≥ c`), `below` (`i < c`), `fvar`, `sort`, `const`, `lit`, `app`,
  `lam`, `pi`, `let`, `proj`: 11
* instlift (`:943–961`) — `below`, `hit` (`Get`, `NpLift`), `high`, `fvar`, `sort`, `const`,
  `lit`, `app`, `lam`, `pi`, `let`, `proj`: 12
* drop — `zero`, `step` (`NpInst1(e, sort zero, 0)`): 2
* abs1 (`:740–752`) — `bvar`, `hit` (`fvar i`), `keep` (`fvar`, index ≠ `i`), `sort`, `const`,
  `lit`, `app`, `lam`, `pi`, `let`, `proj`: 11
* range — `zero` for `n = 0` (con-leche's `abstractRange_zero`), `skip` for `fvb ≤ i`,
  `keep` for an fvar at `idx ≥ i+n`, `hit` at `i ≤ idx < i+n` returning
  `bvar(c + i+n-1-idx)`, and `app`, `lam`, `pi`, `let`, `proj` with the cursor
  incremented under binders. Fvar annotations are opaque. Nine rules.
* abspre — `zero`, `step`, `range` using `NpRange(e,0,n,c,out)`. Three rules.
* closet and closel each have two rules. At `nil`, abstract the body with
  `NpRange(body,i,j,0,out)`. At `cons`, abstract domain `Get(ds,j)` over the same
  range, recurse at `j+1` and construct a Pi or lambda. All external uses start at
  `j = 0`. See `closeAt_tele`, `closeAt_lams`, `abstractRange_skip` and
  `abstractPrefix_eq_range` in `fv/Proof/Families/NestedTelescope.lean`.
* linst (`Level.lean:234–247`) — `bvar`, `lit`, `fvar` (annotation), `sort` (`NpLSubst`), `const`
  (`NpLSubstA`), `app`, `lam`,
  `pi`, `let`, `proj`: 10
* map — `nil` (`op ∉ {3, 12}`), op 3 `go-nil` (`len(xs) ≤ n3`, `ys = ea` by id) and `go-cons` (`Get(xs, n3) =
  d`, `NpLift(d, n1, |ea|)`, `ea' = snoc(ea, ·)`, `n3+1`), op 12 `hole-go-nil`/`-cons`, plus one `cons` rule
  per other op, two for op 9: 16 (`xs = Concat(snoc(nil, x), xs')`,
  likewise `ys`; core `List.map`). Each `cons` reads its element
  relation: `NpInst1`, `NpLift`, `NpLift`, `NpDrop`, `NpDrop`+`NpLift`, `NpAbsPre`, `NpRepF`,
  `NpLInst`, the record (`fvtype-fvar`: `.fvar _ ty ↦ ty`; `fvtype-other`: `e ↦ e`,
  `ExprOps.lean:914–916`), `NpInstLift`, `NpErase`.

### 1.2 `apps`

| bus | holds iff | ref |
| --- | --- | --- |
| `NpRepF(e:E, f:EA, out:E)` | `out = e.replaceFVars f'`, with `f' i = f[i]` unless `i ≥ \|f\|` or `f[i]`'s record is `(BVAR, 0)` (the sentinel for `none`; a reader whose table may hold a genuine `bvar 0` image must exclude it) | K17 `Positivity.lean:482` |
| `NpErase(e:E, out:E)` | `out = e.eraseFVarTys` | K18 `RecCheck.lean:134` |
| `NpPhApp(e:E, b:N, n:N, ok:N, c:C, us:LA)` | `phApp? b e n` = `ok ? some (c,us) : none` (`c = us = 0` if none) | K48 `Positivity.lean:530` |
| `NpRepApps(e:E, names:EA, us:LA, b:N, n:N, out:E)` | `replaceApps (nestCanonSub names us n) b n` | K49/K50 `Positivity.lean:545`, `:565` |
| `NpRepConst(e:E, names:EA, us:LA, holes:EA, out:E)` | `targetAbs names us holes e` | K67 `RecCheck.lean:68` |

Rules (58):
* repf (`Positivity.lean:481–491`) — `bvar`, `hit` (record of `x` is not `(BVAR,0)`), `keep` (it
  is), `high`, `sort`, `const`, `lit`, `app`, `lam`, `pi`, `let`, `proj`: 12
* erase (`RecCheck.lean:134`, `replaceFVars` at `i ↦ fvar(i, sort zero)`) — `bvar`, `fvar`, `sort`,
  `const`, `lit`, `app`, `lam`, `pi`, `let`, `proj`: 10
* phapp — `const` (`n=0`), `step`, `badkind` (arg not fvar), `badidx` (fvar index ≠ `b+n-1`),
  `zero` (app, `n=0`), `constn` (const, `n>0`), `other`: 7
* repapps, `Positivity.lean:545–557`:
  * `app-hit`, `const-hit`: `NpPhApp ok=1`, `v == us` by id, `Get(names,m) = const(c,_)`, `NpTake(names,m)` with
    `IndMember(c,·) = 0`. ↦ `fvar(n+m, sort zero)`.
  * `app-nophapp`, `app-levels` (`NpLvNeqA(v,us)`), `app-member` (`IndMember(c,names)=0`):
    recurse into both children.
  * `const-nophapp`, `const-levels`, `const-member`: ↦ itself.
  * `lam`, `pi`, `let`, `proj`, `bvar`, `fvar`, `sort`, `lit`.
* repconst, `RecCheck.lean:68–85`:
  * `hit`: `vs == us` by id; first `t`; `t < \|holes\|` ↦ `holes[t]`.
  * `miss-levels` (`NpLvNeqA`), `miss-member` (`IndMember=0`), `miss-range` (`t ≥ \|holes\|`).
  * `bvar`, `fvar`, `sort`, `lit`, `app`, `lam`, `pi`, `let`, `proj`.

### 1.3 `occur`: scans and structural disequality

| bus | holds iff | ref |
| --- | --- | --- |
| `NpOcc(e:E, names:EA, lo:N, hi:N, bit:N)` | `bit = e.nestOcc names lo hi` | K19 `Positivity.lean:259` |
| `NpOccAny(xs:EA, names:EA, lo:N, hi:N, j:N, bit:N)` | OR of `NpOcc` over `xs.drop j` | list `any` |
| `NpMent(e:E, slots:EA, bit:N)` | `mentionsAny` (= `mentionsAnyConst`) | `NestedPublicLayout.lean:64`, K86 |
| `NpPiDomMent(e:E, slots:EA, bit:N)` | `piDomainsMention` | `NestedPublicLayout.lean:72` |
| `NpPiDomsOcc(e:E, names:EA, lo:N, hi:N, n:N, bit:N)` | `Expr.piDomsOcc` | K54 `Positivity.lean:1000` |
| `NpBOcc(e:E, i:N, bit:N)` | `hasLooseBVarB i e` (the function `structUsedLater` calls) | `CoreDefs.lean:876–891`, K20 |
| `NpDepth(e:E, n:N)` | `Expr.depth` | K16 `:319` |
| `NpWsc(e:E, d:N)` | `WScoped d e` | K56 `Shift.lean:93` |
| `NpWscA(xs:EA, d:N, j:N)` | `WScoped d` for all of `xs.drop j` | K57 |
| `NpLpIn(e:E, lo:N, hi:N)` / `NpLvIn(l:L, lo:N, hi:N)` / `NpLvInA(us:LA, lo:N, hi:N)` | `allLevelParamsDefined ps` with `ps` the positional range `[lo, hi)` (were `NpLpLow`/`NpLvLow`/`NpLvLowA`) | K23 `Level.lean:254–265` |
| `NpLBB(e:E, k:N)` | `looseBVarsBounded k e = true` | `ExprOps.lean:47–56` |
| `NpNoFv(e:E)` | `hasFvar e = false` | `ExprOps.lean:61–67` |
| `NpScopeA(xs:EA, d:N, j:N)` | `(xs.drop j).all (fun x => x.bvarB == 0 && x.fvarB ≤ d)` | `RC:227–228`, `NestedPublicGenerator.lean:88`, `NestedPublicPositiveWalk.lean:95` |
| `NpNeq(x:E, y:E)` | `(x == y) = false` (structural, annotations included) | decision 1 |

Rules (117):
* Three `bound` rules read the checked expression record. `lbb` requires `lbr ≤ k`,
  `nofv` requires `fvb = 0` and `lplow` requires `lo = 0` and `lpb ≤ hi`.
  The last bound includes annotations. See `fv/Proof/Families/NestedOccurrenceBounds.lean`.
  The structural derivations remain available, including positive lower bounds.
* occ (`Positivity.lean:259–270`) — `bvar`, `sort`, `lit`, `fvar` (`[lo ≤ i < hi]`), `const`
  (`IndMember`), `app`, `lam`, `pi`, `let`, `proj` (target only): 10
* occany — `end` (`j = \|xs\|`), `step` (entry `j`, then `j+1`): 2
* ment — `leaf`, `fvar` (annotation), `const`, `app`, `lam`, `pi`, `let`, `proj` (owner or
  target): 8
* pdm — `pi` (`NpMent(dom)`, `NpPiDomMent(body)`), `other`: 2
* pdo — `zero`, `pi`, `short`: 3
* bocc (`hasLooseBVarB`) — `skip` (`lbr(e) ≤ i` ↦ 0, the definition's first test), then, each
  with `lbr(e) > i`: `bvar` (`[i = j]`), `fvar`, `sort`, `const`, `lit` (↦ 0), `app`, `lam`, `pi`
  (body at `i+1`), `let`, `proj`: 11
* depth (`Positivity.lean:319–325`) — `app`, `lam`, `pi`, `let`, `proj`, `leaf` (the `_` arm): 6
* wsc (`Verify/Shift.lean:93–99`) — `fvar` (`i < d`, `NpWsc(ty, i)`), `app`, `lam`, `pi`, `let`,
  `proj`, `bvar`, `sort`, `const`, `lit`: 10
* wsca — `end`, `step`: 2
* lplow (the arms of `allLevelParamsDefined`, `Level.lean:254–265`) — `bvar`, `fvar`
  (annotation), `sort` (`NpLvIn`), `const` (`NpLvInA`), `app`, `lam`, `pi`, `let`, `lit`,
  `proj`: 10
* lvlow — `zero`, `param` (`lo ≤ i < hi`), `succ`, `max`, `imax`: 5
* lvlowa — `nil`, `cons` (core `List.all`; `us = LConcat(snoc(nil, a), as)`): 2
* lbb (`looseBVarsBounded`) — `bvar` (`i < k`), `fvar`, `sort`, `const`, `lit`, `app`, `lam`, `pi`
  (body at `k+1`), `let`, `proj`: 10
* nofv (`hasFvar = false`) — `bvar`, `sort`, `const`, `lit`, `app`, `lam`, `pi`, `let`, `proj` (the
  `fvar` arm is `true`, no rule): 9
* scopea — `nil` (`j = |xs|`), `cons` (`Get(xs, j)` with `lbr = 0`, `fvb ≤ d`; then `j+1`): 2
* neq — `kind` (not two literals), `lit-kind` (nat vs string, `Literal.decEq`,
  `Expr.lean:144`), `bvar`, `fvar-level`, `fvar-type`, `sort` (`ClNeq`), `const-slot`,
  `const-levels` (`NpLvNeqA`), `app-f`, `app-a`, `lam-d`, `lam-b`, `pi-d`, `pi-b`, `let-t`, `let-v`,
  `let-b`, `proj-slot`, `proj-idx`, `proj-e`, `nat`, `str` (payloads differ: the
  validated `ExprHash` digests differ in some limb, never `LiteralCommit`, which is a free witness
  in `expression-1`, `store.rs:220–227`)

### 1.4 `tele`

| bus | holds iff | ref |
| --- | --- | --- |
| `NpTake(xs:EA, m:N, p:EA)` | `p = xs.take m` (total) | `List.take` |
| `NpDropL(xs:EA, m:N, ys:EA)` | `ys = xs.drop m` (total) | `List.drop` |
| `NpStrip(e:E, n:N, ds:EA, body:E)` | `stripPis n e = some (ds, body)` | K10 `ExprOps.lean:881` |
| `NpStripL(e:E, n:N, ds:EA, body:E)` | `stripLams` | `:873` |
| `NpPiAll(e:E, n:N, ds:EA, res:E)` | `piBinders e = (ds, res)`, `n = \|ds\|` | K11 |
| `NpOpen(e:E, n:N, i:N, fvs:EA, body:E)` | `openPisAtFvars n e i = some (fvs, body)` | K9 `CoreDefs.lean:849` |
| `NpInstPis(as:EA, e:E, out:E)` | `instPisWith as e = some out` | K27 |
| `NpPiDomsWith(xs:EA, e:E, ds:EA, rest:E)` | `targetPiDomsWith xs e = some ds` and `instPisWith xs e = some rest` | K28 `RecCheck.lean:412`, K27 |
| `NpBvarSeq(xs:EA, top:N)` | `xs = [bvar(top-1), …, bvar(top-\|xs\|)]` | leadingParams, structPsAt, iotaParams |
| `NpFvarSeq(xs:EA, base:N)` | `xs = [fvar(base, sort zero), …, fvar(base+\|xs\|-1, sort zero)]`, each entry checked by record (kind `FVAR`, index, annotation record `SORT` of a level record `zero`) | `nestPhs`, canonical holes, `cfvs` |

Rules (22):
* take (core `List.take`) — `zero` (↦ nil), `nil`, `cons` (`a :: take m as`): 3
* dropl (core `List.drop`) — `zero` (↦ `xs`), `nil`, `cons` (`drop m as`): 3
* strip — `zero`, `step`: 2
* stripl — `zero`, `step`: 2
* piall — `stop`, `step`: 2
* open — `zero`, `step` (`NpInst1`): 2
* instpis — `nil`, `step`: 2
* pdw — `nil` (`ds` empty, `rest = e`), `step` (`pi d b`; `NpInst1(b, x)`; `ds = d :: ds'`): 2
* bvarseq — `nil`, `snoc`: 2
* fvarseq — `nil`, `snoc`: 2

### 1.5 `level`

| bus | holds iff | ref |
| --- | --- | --- |
| `NpLSubst(l:L, us:LA, out:L)` / `NpLSubstA(vs:LA, us:LA, out:LA)` | positional `Level.subst` | K30 `Level.lean:33` |
| `NpLSubst1(l:L, p:N, v:L, out:L)` | `Level.subst [param p] [v] l` | `byCases` `:128` |
| `ClComb(a:L, b:L, out:L)` | `combining` | K31 `:63` |
| `ClSimp(l:L, out:L)` | `simplify` | K31 `:70` |
| `ClLeq(f:N, l:L, r:L, diff:N, res:N)` | `leqCore f l r diff = res` | K32 `:87–140` |
| `ClByCases(f:N, p:N, l:L, r:L, diff:N, res:N)` | `byCases f p l r diff = res` (coded as `ClLeq`) | `:128–135` |
| `ClLeqTop(l:L, r:L, res:N)` | `leq l r = res` | K33 `:145` |
| `ClEq(l:L, r:L, res:N)` | `isEquiv l r = res` | K34 `:164` |
| `ClEqL(us:LA, vs:LA, j:N, res:N)` | `isEquivList (us.drop j) (vs.drop j) = res` | K35 `:171` |
| `ClNever(l:L, bit:N)` | `isNeverZero` (= store `positive`) | K36 |
| `ClNeq(l:L, r:L)` / `NpLvNeqA(us:LA, vs:LA)` | structural level / level-list disequality | decision 1 |
| `LConcat(a:LA, b:LA, out:LA)` | `out = a ++ b` | as `Concat` |
| `NpLvlEq(a:E, b:E)` | `Expr.lvlEq a b = true` | K25 `IotaRead.lean:102` |

Rules (85):
* subst — `zero`, `succ`, `max`, `imax`, `hit`, `keep`: 6
* substa — `nil`, `cons` (core `List.map`; `vs = LConcat(snoc(nil, a), as)`, `out` likewise): 2
* lconcat — `nil`, `snoc` (as `Concat`): 2
* subst1 — `zero`, `succ`, `max`, `imax`, `hit` (`i = p`), `keep`: 6
* comb — `zl`, `zr`, `succ`, `max`: 4
* simp (9) — `zero`, `param`, `succ`, `max` (`ClComb`); `imax-z` (`ls` record zero), `imax-one` (`ls` is
  `succ` with a zero child; both by record), `imax-rz`, `imax-rsucc`, `imax-keep`
* leq. Each rule negates the earlier guards; then:
  * `fuel0` ↦ 0; `ztrue` (`l` zero ∧ `diff ≥ 0`) ↦ 2; `zfalse` (`r` zero ∧ `diff < 0`) ↦ 1;
  * `pp` ↦ `[a = x ∧ diff ≥ 0]`; `pz` ↦ 1; `zp` ↦ `[diff ≥ 0]`;
  * `succl`, `succr`;
  * `maxl-t` (first 2 ↦ second), `maxl-f` (first 1 ↦ 1), `maxl-n` (first 0 ↦ 0);
  * `pmax-t` (first 2 ↦ 2), `pmax-f` (first 1 ↦ second), `pmax-n` (first 0 ↦ 0); `zmax-t`,
    `zmax-f`, `zmax-n` likewise;
  * `imaxeq` (both `imax`, `a == x`, `b == y` by id, `diff ≥ 0`) ↦ 2;
  * `imaxRules` cases, each requiring that no earlier `rest` case applies and, when both sides
    are `imax`, `ClNeq(a,x) ∨ ClNeq(b,y) ∨ diff < 0`:
    * `ir-pl` (`l` is `imax _ (param p)`), `ir-pr` (`r` is `imax _ (param p)`):
      ↦ `ClByCases(f-1, p, l, r, diff, res)`;
    * `ir-ii`; `ir-im` (`ClSimp` of the max); `ir-rii`; `ir-rim`; `ir-none` ↦ 0.

  All recursive calls are at fuel `f-1` (`leqCore (f'+1)` → `rest f'` → `imaxRules f'` →
  `byCases f'`).
* bc (2), providing `ClByCases(f, p, l, r, diff, res)`; both read `ClLeq` at the same fuel
  `f` (measure `2f` for `ClLeq`, `2f+1` for `ClByCases`):
  * `bc-first-stop`: the call on the `NpLSubst1(·,p,zero)` + `ClSimp` forms gives 0 or 1, which
    is `res`;
  * `bc-second`: it gives 2, and `res` is the call on the `NpLSubst1(·,p,succ(param p))` +
    `ClSimp` forms.
* leqtop — `ClSimp` ×2, `ClLeq(10000, ·, ·, 2^20)`: 1
* eq — `id` (`l == r`) ↦ 2; `simp` (`ClSimp` ids equal) ↦ 2; `leq-t` (`ClNeq(ClSimp l, ClSimp
  r)`, `ClLeqTop(l,r) = 2` ↦ `ClLeqTop(r,l)`); `leq-f` (`ClNeq`, `ClLeqTop(l,r) ∈ {0,1}` ↦ that):
  4
* eql — `both-end` ↦ 2, `one-end` ↦ 1, `step-t` (`ClEq(us[j],vs[j]) = 2` ↦ `ClEqL(j+1)`),
  `step-stop` (`ClEq ∈ {0,1}` ↦ that): 4
* never — reads level `positive`: 1
* neq (`Level.decEq`, `Expr.lean:54–78`) — `kind` (the `noConfusion` arm), `param` (index ≠),
  `succ`, `max-l`, `max-r` (left id-equal), `imax-l`, `imax-r` (left id-equal): 7
* lvneqa (`List.hasDecEq`'s false arms; also `List.beq`'s, with its wildcard split) — `nil-cons`,
  `cons-nil`, `head` (`ClNeq`), `tail` (heads id-equal, `NpLvNeqA(as, bs)`), via `LConcat`: 4
* lvleq — `id`, `sort` (`ClEq = 2`), `const` (same slot, `ClEqL(…,0) = 2`), `app`, `lam`, `pi`,
  `let`, `proj`: 8

### 1.6 `header`: anchor, header and witness tables

| bus | fields | meaning |
| --- | --- | --- |
| `NpHdr` | `K, q:N, nu:N, nP:N, L:N, k:N, nRecs:N, nAux:N, nSlots:N, nCls:N, nMinors:N, nRulesTot:N, nTbls:N, recPrefix:N, sort:L, isProp:N, recursive:N` | scalar header |
| `NpHdrA` | `K, params:EA, holes:EA, tHoles:EA, phs:EA, chs:EA, idLv:LA, shLv:LA, recLv:LA, elim:L, names:EA, recs:EA, memberApps:EA` | arrays |
| `NpGenHdr` | `K, pre:EA, pvars:EA` | `w.gen.pre`; `pvars` = params ++ `[fvar(nP+s, sort zero)]` for `s < nSlots`. **Provided by `np-header-hdr` only** (anchored) |
| `NpChain` | `K, tab:N, p1:N, p2:N, i:N, a1:N, a2:N` | provide-once chain token with running sums; `p1`, `p2` = parent indices (`0` when unused; `tab = 9` uses `(c, j)`) |
| `NpMem` | `K, t:N, slot:C, nIdx:N, nCtors:N, type:E, typeR:E` | member `t` |
| `NpCtorE` | `K, t:N, j:N, slot:C, nF:N, type:E, typeR:E` | constructor |
| `NpRecE` | `K, r:N, slot:C, nIdx:N, tgt:N, nRules:N, type:E, cls:N, gty:E` | recursor |
| `NpRuleE` | `K, r:N, j:N, ctor:C, nf:N, rhs:E, gen:E` | rule |
| `NpSlot` | `K, s:N, motive:N, ind:C, lvls:LA, ds:EA, cls:N, ctor:C, nIhs:N` | `rd.slots[s]`. A motive's `cls` = its class ordinal; a minor's = its class |
| `NpIh` | `K, s:N, l:N, field:N, cls:N` | `ihs[l]` |
| `NpCls` | `K, c:N, ind:C, lvls:LA, ds:EA, nPc:N, nIdx:N, member:N, nCtors:N, formerTy:E` | class (`member` 0 none, else `t+1`) |
| `NpClsCtor` | `K, c:N, j:N, slot:C, nF:N` | `M.ctors[j]` |
| `NpGenCtor` | `K, c:N, j:N, slot:C, nF:N, tyD:E, tyN:E, s:N` | `gen.ctors[c][j]` with its minor slot `s` |
| `NpKind` | `K, c:N, j:N, i:N, code:N, t:N, tele:N` | `kinds[i]` |
| `NpTbl` | `K, t:N, member:N, ctor:C, nFields:N` | table |
| `NpTblBody` | `K, t:N, i:N, body:E` | body |
| `NpAux` | `K, a:N, m:C, gNP:N, gNctors:N` | C12 container member |
| `NpAuxRule` | `K, a:N, j:N` | aux rule chain progress |

`tab` codes: 0 mem, 1 ctor, 2 rec, 3 rule, 4 slot, 5 ih, 6 cls, 7 clsCtor, 8 genCtor, 9 kind,
10 aux, 11 tbl, 12 tblBody, 13 auxRule.

Accumulators:
* rec chain: `a1 = Σ nRules`, closed to `nRulesTot`.
* slot chain: `a1` motives (closed to `nCls`), `a2` minors (closed to `nMinors`). A motive
  entry's `cls = a1`.
* cls chain: `a1 = Σ` genCtor counts, closed to `nMinors` (C34).

Rules (19):
* `np-header-hdr` — consumes `NpAnchor(K, q)`; gives `NpHdr`, `NpHdrA`, `NpGenHdr`. Checks:
  * `recPrefix = nP + nRecs + nRulesTot`, `nRecs = k + nAux`, `k ≥ 1`, `nAux ≥ 1`;
  * `NpFvarSeq(phs, 0)` with `\|phs\| = nP`; `NpFvarSeq(chs, nP)` with `\|chs\| = k`;
    `\|params\| = nP`; `\|holes\| = \|tHoles\| = \|memberApps\| = k`; `\|recs\| = nRecs`;
    `names = block` (id); `|block| = k`;
  * `LevelParams(idLv, 0)` (`nu`), `LevelParams(shLv, L)` (`nu`), `LevelParams(recLv, 0)` (`nu+L`);
    `elim` is `param 0` (`L = 1`) or `zero` (K80, by record);
  * `isProp = [ClEq(sort, zero) = 2]`; `L = 0 ∨ ClNever(sort) = 1` (C30);
  * `NpGenHdr`: `\|pre\| = \|pvars\| = nP + nSlots`, `NpTake(pvars, nP) = params`;
  * C29 (`recs[k].tgt = k`) is checked in `-rec`.

  It starts the chains with `provide_once`. The `pre` entries are checked by `np-generator-pre-*`
  and `NpPreAll`.
* entry rules `-mem`, `-ctor`, `-rec`, `-rule`, `-slot`, `-ih`, `-cls`, `-clsctor`, `-genctor`,
  `-kind`, `-tbl`, `-tblbody`. Each consumes its token, gives the entry and the next token,
  starts its child chain, and closes it at its own count (`nCtors`, `nRules`, `nIhs`, `nFields`,
  the kind chain at `nF`, both class tables at the class's `nCtors`). Split by source case:
  `rec-orig` (`r < k`), `rec-aux` (`r ≥ k`, `tgt = k`); `rule-orig`, `rule-aux`; `slot-motive`,
  `slot-minor` (different accumulators). Checks:
  * `mem`: `Get(block,t) = const(slot,lnil)`, slot `kind = IND`, `ty = type`, `u = nu`,
    `typeR = NpLInst(type, shLv)`; `Get(tHoles,t) = fvar(nP+t, typeR)` (record);
    `Get(memberApps,t) = Apps(const(slot, shLv), params)`.
  * `ctor`: `CtorOf(slot, mem.slot, j)` with `rank(slot) = q`; `u = nu`; `ty = type`;
    `typeR = NpLInst(type, shLv)` (as `-mem`).
  * `rec`: `Get(recs,r) = const(slot,lnil)`; `tgt = (r < k ? r : k)`; `u = nu+L`; for `r < k`:
    `nIdx = NpMem(r).nIdx` and `nRules = NpMem(r).nCtors`; `cls < nCls`.
  * `rule`: C7c on `rhs` (`lbr = fvb = 0`, `lpb ≤ nu+L`); for `r < k`: `ctor = NpCtorE(r,j).slot`,
    `nf = NpCtorE(r,j).nF`.
  * `slot`: the accumulators; `slot-motive` pins `ctor = ind`, `nIhs = 0`; `slot-minor` pins
    `ind = ctor`, `|lvls| = 0`, `|ds| = 0`; `Get(pvars, nP+s)` record is `fvar(nP+s, ·)` with annotation record
    `SORT` of level record `zero`.
  * `cls`: `member < k+1`.
  * `genctor`: `slot = NpClsCtor(c,j).slot`, `nF` equal.
* `np-header-close` — closes the top-level tables (mem, rec, slot, cls, tbl, aux) at the `NpHdr`
  counts and sums.
* `np-header-aux` **R@first** — C12. Entry row of the tab-10 chain (consumes `(10,0,0,a)`, gives
  `a+1`); starts and closes its tab-13 child at `nRules`:
  * `PiTail(type, recPrefix+nIdx, pi dom body)` (`NestedPublicRelaxedCertificate.lean:201`),
    `Spine(dom)` head `const(m, us)`;
  * `rank(m) < first`; ranked `IndData(m, gNP, ·, gNctors, ·)`;
  * `IndMember(m, names) = 0`;
  * `nRules = gNctors`.
* `np-header-auxrule` **R@first** — per `j`: `CtorOf(rule.ctor, m, j)`, ranked
  `CtorData(rule.ctor, gNP, nf)`; closed at `nRules`.

### 1.7 `view`

| bus | fields | holds iff |
| --- | --- | --- |
| `NpViewAny` | `K, lvl:N, c:C, arity:N, type:E` | `c` resolves (any record) in views `≥ lvl` |
| `NpViewInd` | `K, lvl:N, c:C, arity:N, type:E, nparams:N, nIdx:N, all:EA, ctors:EA` | `indInfo` |
| `NpViewCtor` | `K, lvl:N, c:C, arity:N, type:E, np:N, nf:N, parent:C` | `ctorInfo` |
| `NpViewDefn` | `K, lvl:N, c:C, arity:N, type:E, value:E` | `defnInfo` |
| `NpViewNot` | `K, c:C, tag:N` | `c` has no source record of kind `tag` (0 ind, 2 ctor, 3 defn) |
| `NpFCtor` | `K, k:C, arity:N, type:E, np:N, nf:N` | `F k = ctorInfo …` (pushDelta view: block or source constructor) |
| `NpStage` | `K, s:N, c:C, fam:N` | family (`constType` ∧ `isInd`) or stuck head at stage `s` |
| `NpAnnRole` | `K, c:C, arity:N` | `annotations c = some arity`: `rank(c) < first` and `Address(c)` is the pinned `outParam`/`semiOutParam` (1) or `optParam`/`autoParam` (2) address |
| `NpLit` | `K, str:N, slot:C` | `str` 0 nat, 1 string: `slot`'s address column is that type's address, ranked `ConstType(slot, 0, ·)` at `< first`, and `NatSlots`/`StringSlots` with empty axiom sets on all implicit slots |
| `BlockType` (restored) | `root:D, u:N, np:N, count:N, i:N, c:C` | `root = bound_root(structure,interfaces)`, `Address(c) = ADDR_MEMBER [0,i,0]; root`, `BlockSpecPrefix(u,np,count,count,structure)`, `i < count`, `kind(c) = IND` |
| `NpAll` | `root:D, count:N, first:N, j:N, all:EA` | `all` = the first `j` member consts of that block, each with `rank < first` |
| `NpCtorList` | `c:C, j:N, cs:EA` | `cs` = the first `j` constructors of `c` (`CtorOf`) |

**Reads.** A premise on `view(b)` reads `NpViewAny`/`-Ind`/`-Ctor`/`-Defn` at any
`lvl ≤ view(b)`; views only grow (`extendView`, `NestedPublicWalk.lean:24–25`).

**Representation.** `type`/`value` are `raw` with `cv = ⟨c, ps, encode ps raw⟩` (§0):
the stored terms for sources, `NpMem.type`/`NpCtorE.type` (not `typeR`) for `blk-former`/`blk-ctor`,
and `NpRecE.gty` for `gen-rec`. `arity = |ps|`.

Rules, **R@first** unless marked unranked:
* `src-ind`: ranked `ConstType`/`IndData`, `BlockType(root,…,i,c)`,
  `NpAll(root,count,first,count,all)`, `NpCtorList(c,nctors,ctors)`.
* `src-ctor`: ranked `ConstType` at arity `u`, `CtorOf(c, ind, j)`, ranked `CtorData(c, np, nf)`,
  the parent's `BlockType(root, u, np, count, i, ind)` with `rank(ind) < first`
  (`NestedSources.lean:42,63,73–74`). Gives `NpViewCtor`, `NpViewAny`, `NpFCtor`.
* `src-alias`: kind `DEF`, `natOpClass = 0`, not eliminator; ranked `ConstType(c, 0, type)` with
  type record `sort s`; ranked `ConstValue` with value record `const target []`
  (`NestedSources.lean:75–77`).
* `src-defn`: ranked `ConstType`, `ConstValue`, kind/`natOpClass`/eliminator columns
  (`NestedSources.lean:78–81`).
* `src-thm`: any prior slot with a ranked `ConstType` (gives `NpViewAny` only; this covers
  `typeOnly` entries such as `DEF` slots with `natOpClass ≠ 0`, `NestedSources.lean:70`).
* not (6), one per failing premise: `not-ind` (`tag` 0, kind ≠ `IND`), `not-ctor` (`tag` 2,
  kind ≠ `CTOR`), `not-defn-kind` (`tag` 3, kind ≠ `DEF`), `not-defn-natop` (`tag` 3,
  `natOpClass ≠ 0`), `not-defn-elim` (`tag` 3, eliminator), `not-late` (any tag,
  `rank(c) ≥ first`).
* `blk-former`, `blk-ctor` (also gives `NpFCtor`), `gen-rec` — unranked.
* **Levels:** each provider fixes `lvl` to the first view containing its entry: `src-*`,
  `lit-*` at 0; `blk-former` at 1; `blk-ctor` at 2; `gen-rec` at 3. Readers check
  `lvl ≤ view(b)`.
* `stage-src-family` (R@first: ranked `ConstType`, `isInd`; `fam = 1`), `stage-src-stuck` (R@first:
  kind axiom or opaque, not eliminator, `natOpClass = 0`; `fam = 0`), `NestedLiteral.lean:37–46`;
  `stage-blk` (unranked; block formers, `fam = 1` at `s ≥ 1`).
* annrole (2), one per `some` branch of `annotations` (`fv/Spec/TermAdmission/Reserved.lean:38–43`): `annrole-two`
  (optParam ∨ autoParam), `annrole-one` (outParam ∨ semiOutParam); each disjunction is a sum of
  two pinned-address equalities equal to 1.
* `blocktype` (unranked) reads the structural digest in its `root` field and the
  interface digest in `interfaces`. It publishes their tag-58 bound root. The
  `root` field of `all-*`, `src-ind`, and `src-ctor` carries this bound root, so
  the prefix and every source lookup agree on the same interface.
* `all-nil`, `all-step` (unranked; `all-step` checks `rank(c_j) < first` from the slot record).
* `ctorlist-nil`, `ctorlist-step` (unranked).
* `lit-nat` and `lit-str` check the empty axiom-set digest at the type slot and
  both Nat constructor slots. Strings also check `String.ofList`, `List.nil`,
  `List.cons` and `Char.ofNat`.

### 1.8 `infer`

| bus | fields | holds iff |
| --- | --- | --- |
| `NpInfer` | `K, b:N, h:N, d:N, e:E, T:E` | `InferAt … d e T` |
| `NpInferLams` | `K, b:N, h:N, d:N, vs:EA, e:E, ds:EA, j:N, ty:E` | `InferLams … d vs e (ds.drop j) ty` |
| `NpSpine` | `K, b:N, h:N, d:N, T:E, args:EA, j:N` | `SpineAt … d T (args.drop j)` |
| `NpHR` | `h:N, e:E, e2:E` | `HeadReduction e e2` |
| `NpInert` | `K, s:N, ps:N, e:E` | `RawInert stage ps e` |
| `NpHN` | `K, s:N, ps:N, h:N, e:E, nf:E` | `HeadNormalAt` |
| `NpRigid` | `K, s:N, ps:N, e:E` | `EncodedRigid` |
| `NpDef` | `K, b:N, h:N, n:N, e:E, nf:E` | `DefinitionPath … n e nf` |
| `NpNorm` | `K, b:N, h:N, e:E, nf:E` | `NormalAt` |
| `NpNonProof` | `K, b:N, e:E, res:N` | `nonProofHead view(b) e = res`, for `e` whose head constant resolves |
| `NpEndsSort` | `e:E, res:N` | `endsInSort e = res` |

Rules, `fv/Spec/Rules/Families/NestedPublic*.lean`:
* infer:
  * `sort`; `fvar` (`i < d`);
  * `const` (`NpViewAny` at `lvl ≤ view(b)`, `\|us\| = arity`, `NpLInst`);
  * `app` (`NpInfer` f; `NpHN(K, stage(b), ps(b), tf, pi dom body)`; `NpInfer` a; `NpCmpAt`;
    `NpInst1`);
  * `pi` (`NpInfer dom`, `NpHN(td, sort u)`, `NpInst1(body, fvar(d,dom))`, `NpInfer` at `d+1`,
    `NpHN(tr, sort v)` ↦ `sort(imax u v)`);
  * `lam` (`NpInfer dom`, `NpHN`, `NpInst1`, `NpInfer` at `d+1`, `NpAbs1(ty,d,0)`);
  * `let`; `nat` (`NpLit`, `NatBounded`); `string` (`NpLit`).
* `lams` reads `NpInferLams` at empty `vs` and `j = 0`, then `NpCloseT(ds,0,d,leaf,ty)`.
  In `lams-cons`, instantiate the lambda domain with `NpInstL` at depth zero, check it
  against `Get(ds,j)`, infer its type and check that the head normal form is a sort.
  Prepend the fresh fvar to `vs` and recurse on the unopened body at `d+1,j+1`.
  In `lams-nil`, require `len(ds) ≤ j` and infer the instantiated leaf. All recursive
  inference and normalization premises have smaller height, including the entry and
  exit. See `inferLams` in `fv/Proof/Families/NestedTelescope.lean`.
* spine — `nil`, `cons` (`Get`, `NpInfer`, `NpCmpAt`, `NpInst1`).
* hr — `refl`, `beta` (`NpInst1`), `zeta` (`NpInst1`), `app`, `trans`.
* inert — `sort`, `pi`, `lam`, `fvar`, `family` (`NpStage fam=1`), `const` (`NpStage fam=0`). Each
  checks the preimage guard `NpLpIn(e, ps = 0 ? L : 0, nu+L)`, with `nu`, `L` from a full
  `NpHdr(K, …)` read (also in `rigid`).
* `hn` (`NpHR` + `NpInert`).
* rigid — `pi`, `fvar`, `family` (`NpLBB(e, 0)`, `NestedPublicNormalization.lean:40`, and the guard).
* def — `stop`, `delta` (`NpHR`, `Spine`, `NpViewDefn` at `lvl ≤ view(b)`, arity, `NpLInst`, `Apps`,
  `NpDef(n-1)`).
* norm — `hn`, `def` (`n ≤ 4096`).
* nph (`NestedPublicNormalization.lean:81–89`) — `sort`, `pi`, `lit` (↦ 1), `fvar` (↦
  `NpEndsSort(ty)`), `const` (`NpViewAny` at `lvl ≤ view(b)`; ↦ `[|us| = arity]·NpEndsSort(type)`),
  `app` (↦ `f`'s), `lam`, `let` (↦ the body's), `bvar`, `proj` (↦ 0): 10
* ends — `sort` (↦ 1), `pi` (↦ the body's), `other` (↦ 0): 3

### 1.9 `compare`

| bus | fields | holds iff |
| --- | --- | --- |
| `NpCmp` | `K, b:N, h:N, fuel:N, d:N, x:E, y:E` | `CompareDerivation` |
| `NpTele` | `K, b:N, h:N, fuel:N, d:N, fvs:EA, a:E, x:E, a2:E, y:E` | `TelescopeComparison` |
| `NpScalar` | `K, b:N, h:N, x:E, y:E` | `ScalarCompare` |
| `NpLS` | `x:E, y:E` | `LevelShape` |
| `NpCmpAt` | `K, b:N, d:N, x:E, y:E` | `CompareAt` |
| `NpStream` | `K, b:N, h:N, d:N, x:E, y:E` | `StreamCompareAt` |
| `NpLamTele` | `K, b:N, h:N, n:N, d:N, fvs:EA, t1:E, x:E, t2:E, y:E` | `LambdaTeleAt` |

Rules (21):
* cmp — `scalar` (`NpScalar`), `pi` (`NpTele`).
* tele — `next`, `last`. Both `NpInstL` the domains with `fvs`; `next` conses `fvar(d, ·)` by
  `Concat`; `last` reads the terminal shapes from records.
* scalar:
  * `levels` (`NpLS`);
  * `wrapper` / `wrapper-rev` (`NpViewDefn(c)` with `arity = 1`, value record `lam (sort (param
    0)) (lam second (bvar 1))`, `type` record `pi a (pi b (sort v))`; `NpRigid`);
  * `wrapper-alias` / `wrapper-alias-rev` check the same wrapper with argument
    `const alias []`. A second `NpViewDefn` reads the alias at arity zero with a sort type.
    Both lookups are bounded by the stage. `NpRigid` applies to the stored alias body.
  * `alias` / `alias-rev` (`NpViewDefn(c)` with `arity = 0`, `type` record sort, value id =
    compared `type`; `NpRigid`);
  * `head-left` (`NpRigid`, `NpHR` ×2, `NpNonProof(a,1)`), `head-right` (… `NpNonProof(a,0)`,
    `NpNonProof(b,1)`): the two `||` arms (`NestedPublicComparison.lean:65`).
* ls — `refl`, `sort` (`ClEq = 2`), `pi`.
* `at` (`NpCmp`, `fuel ≤ 4096`).
* stream — `cmp` (`NpCmpAt`), `lam` (`NpLamTele`, `n ≤ 4096`).
* lam — `peel`, `stop` (instantiated bodies id-equal, `NpInfer`).

### 1.10 `walk`

`WP = (K, h:N, n:N, act:EA, pK:EA, pH:EA, pB:EA)`; `occ x = NpOcc(x, names, nP, hiAt |pK|)`.

| bus | fields | holds iff |
| --- | --- | --- |
| `NpWalkField` | `WP, dep:N, kb:N, e:E, code:N, nf:E` | `WalkAt n (field …)` |
| `NpWalkTele` | `WP, base:N, nF:N, j:N, cur:E, ks:EA, nds:EA, res:E` | `WalkAt n (tele …)` |
| `NpWalkCtors` | `WP, hi:N, us:LA, ds:EA, names:EA, holes:EA, cs:EA, from:N` | `WalkAt n (ctors … (cs.drop from))` |
| `NpWalkFrame` | `WP, us:LA, ds:EA, gN:EA, gT:EA` | `WalkAt n (frame …)` |
| `NpNotIn` | `K, act:EA, key:E, j:N` | `key ∉ act.drop j` (`NpNeq` per entry) |
| `NpProgScoped` | `K, pK:EA, d:N, j:N` | `ProgScoped` over `pK.drop j` (`NpWscA` of key args) |
| `NpGrpCheck` | `K, hiP:N, us:LA, ds:EA, gN:EA, gT:EA, j:N` | `hinst ∧ hkty` for members `≥ j`, and `hnd`/`hblk` at those members |
| `NpSeedMap` | `K, holes:EA, xs:EA, ys:EA` | `nestSeedOf`'s parameter map |
| `NpFvbAll` | `xs:EA, d:N, j:N, res:N` | `(xs.drop j).all (·.fvarB ≤ d) = res` |
| `NpGrpNews` | `K, hiP:N, us:LA, ds:EA, gN:EA, gT:EA, j:N, keys:EA, holes:EA, bases:EA` | `keys`/`bases` = `grpKeys`/`grpNews` of `grp.drop j` (suffix `map`); `holes` carried unchanged = the reader's `NpMap` op 12 output |
| `NpU4` | `K, hi:N, ks:EA, nds:EA, cur:E, i:N` | for fields `≥ i`: no field with a non-ordinary kind has `structUsedLater (closeTelescope nds hi cur) 0 i` (`NestedPublicPositiveWalk.lean:144`) |
| `NpSite` | `K, fuel:N, depth:N, e:E` | `literalSite = true` |
| `NpSites` | `K, fvs:EA, fuel:N, i:N` | `literalSite ctx fuel (hiAt 0 + i') fvs[i'].fvarTypeD` for all `i' ≥ i` |
| `NpInstLit` | `K, hi:N, c:C, us:LA, ds:EA, nI:N, cty:E` | `InstLit` |
| `NpInstBind` | `K, hi:N, bs:EA, i:N` | no binder `≥ i` has `occ` |
| `NpKeyAt` | `K, d:N, c:C, us:LA, ds:EA` | `KeyAt` |
| `NpCtorEntry` | `K, C:C, k:C, ok:N, nPc:N, nF:N` | `nestCtorEntry C (find k)` |
| `NpContainer` | `K, C:C, i:N, acc:EA, first:N` | `(caps.ctors.drop i).filterMap …` (suffix); `first` = the head's nPc (0 if empty); read at 0 |
| `NpContainerRes` | `K, C:C, nPc:N, cs:EA` | `nestContainer ctx C = some (nPc, cs)` |
| `NpGroupCtors` | `K, nPc:N, names:EA, i:N, acc:EA` | `groupCtors` over `names.drop i` |
| `NpFrameMates` | `K, C:C, all:EA, i:N, acc:EA` | `eraseDupsBy.loop` has reached `(all.drop i, acc)` from `(all, [])` |
| `NpFilterNe` | `xs:EA, C:C, j:N, out:EA` | `(xs.drop j).filter (· != C) = out` |
| `NpCrest` | `K, names:EA, us:LA, ds:EA, holes:EA, cty:E, out:E` | `nestCrest … = some out`, for `ds` with `lbr = 0` (`NpRepF`'s sentinel precondition) |
| `NpImgArr` | `K, pK:EA, pH:EA, pB:EA, i:N, arr:EA` | `nestHoleImg` table below `i` |
| `NpCtorNf` | `K, pK:EA, pH:EA, pB:EA, hi:N, us:LA, ds:EA, cv:C, nds:EA, cur:E, rds:EA, rty:E` | K47 |
| `NpUniform` | `K, cv:C` | `nestUniformOk` |
| `NpFields` | `K, b:N, isProp:N, large:N, s:L, nP:N, fvs:EA, idx:EA, j:N` | `FieldsAt` over `fvs.drop j` |
| `NpAbsCtor` | `K, cv:C, nF:N, nf:E` | `AbsCtorAt` |
| `NpRootTele` | `K, t:N, j:N` | `RootTeleAt` |
| `NpRootFuel` | `K, t:N, j:N, n:N` | `n ≤ whnfWalkFuel crest` for constructors `≥ j` of member `t` |
| `NpRootWalk` | `K, t:N` | `RootCertAt`'s walk for member `t` |
| `NpRootWalkAll` | `K, t:N` | `NpRootWalk` for members `< t` |
| `NpRootLoop` | `K, t:N, j:N` | uniform ∧ fields ∧ sites for all constructors before `(t, j)` |
| `NpHoles` | `K, t:N` | `nestHoles` entries `< t` equal `NpHdrA.holes` |
| `NpRootOk` | `K` | `RootCertAt` |
| `NpSeedFuel` | `K, ds:EA, j:N, acc:N` | the `foldl` of K16 bounds |
| `NpSeedOk` | `K, c:N` | `SeedCertAt` for class `c` |

Rules (88):
* walk (13; `cont` is 4), `NestedPublicPositiveWalk.lean:97–213`:
  * `const` (`n ≥ 1`; `NpNorm(K,1,e,w)`; `occ w = 0`; recorded `nf = e` if `occ e = 0`, else `w`);
  * `pi` (`e` record `pi a b`; `NpHN(K,1,0,e,e)`; `occ e = 1`; `occ a = 0`; `m < n`; `NpInst1`;
    `NpAbs1`);
  * `hole` (`n ≥ 1`; `NpHN`; `occ w = 1`; spine head `fvar i`, `nP ≤ i < hi0`; arg count; args
    `NpOccAny = 0`; code by `kb`);
  * `frame-hole` (`n ≥ 1`; `hi0 ≤ i < hiP`; `Get(pH, i-hi0)` with `NpPiAll.n` = arg count);
  * cont — `cont-{app,let}-{flat,stack}`:
    * the literal guard, one disjunct per rule: `app` (`Spine(e)` head `const(c,us)`) or `let` (`act`
      empty ∧ `e` record `let ty v (bvar 0)` ∧ `Spine(v)` head `const(c,us)`);
    * `NpHN`; `occ w = 1`; `Spine(w)` head `const(c,us)`; `IndMember(c,names) = 0`;
    * `NpContainerRes(c) = (nPc, _)`; arg count `nPc + nI`; `NpTake`/`NpDropL`; index args
      `NpOccAny = 0`;
    * `NpScopeA(ds, hiP, 0)` (`hds`, `NestedPublicPositiveWalk.lean:95`); `NpWscA(ds, hiP)`; `NpProgScoped`;
    * `NpInstLit`; `NpNotIn`; `Get(gN,0) = const(c,lnil)`; `m < n`;
    * `nestWalkStack`'s `if`, one branch per rule: `flat` (`NpFvbAll(ds, hiAt 0, 0, 1)` ↦ empty
      stack), `stack` (`= 0` ↦ `prog`); `NpWalkFrame(m)`.
  * `frame` (`gN ≠ []`; head `IndMember = 0`; `NpContainerRes(head) = (\|ds\|,_)`; names distinct
    by slot; `NpGrpCheck`; `gN = Concat([head], ms)` with `NpFrameMates(K,C,all,|all|,bs)`,
    `ArrayReverse(bs, ed)`, `NpFilterNe(ed, C, 0, ms)`; `NpGroupCtors`; `NpGrpNews`; `Concat` for
    `act`/`prog`; `m ≤ n`; `NpWalkCtors(m)`);
  * `ctors-nil`;
  * `ctors-cons` (`Get(cs,from) = const(k,_)`; `NpFCtor(k)`; `NpLInst(type, us)`; `NpCrest`;
    `NpInfer(K,1,hi,crest,sort sv)`; `NpCtorNf`; `NpRow`; `NpWalkTele(m1)`; `NpU4`; **hres**
    `Spine(cur)` head fvar; **hidx** `NpOccAny(args(cur), names, nP, hi) = 0`;
    `NpWalkCtors(m2, from+1)`). **hnd** (`NestedPublicPositiveWalk.lean:136`) holds by
    construction and reads nothing: every `F k` record has `levelParams = formals arity`, and
    `formals` is distinct `Name.num .anonymous i` (`NestedSources.lean:21–22`);
  * `tele-nil`, `tele-cons` (`NpWalkField` for the head field, `NpInst1(b, fvar(base+j, a))`,
    `NpWalkTele` for the rest).
* notin — `nil` (`j = |act|`), `cons` (`NpNeq` of entry `j`, then `j+1`): 2
* progscoped — `nil`, `cons` (index form): 2
* grpcheck — `nil`, `step-head` (`j = 0`), `step-tail` (`j ≥ 1`). Both read `NpInstLit`, `NpKeyAt`,
  `NpDropL(gN, j+1, tl)` and `IndMember(gN[j], tl) = 0` (`hnd`). `-tail` also reads
  `NpViewInd(K, ≤1, Get(gN,0), …, all, …)` and `IndMember(gN[j], all) = 1` (`hblk`): 3
* seedmap — `nil`, `cons` (`NpRepApps(x, names, shLv, 0, nP)`, `Concat(params, holes)`, `NpRepF`): 2
* fvball — `nil` (↦ 1), `cons` (↦ `[fvb(x) ≤ d]·res'`): 2
* grpnews — `nil` (`j = |gN|`), `cons` (suffix `map`): 2
* u4 — `nil`, `ord` (code 0), `rec` (code ≠ 0 ⇒ `NpBOcc(NpStrip(NpCloseT(nds,0,hi,cur), i+1).body,
  0) = 0`), `rec-short` (code ≠ 0, `NpPiAll(ct).n < i+1`: `structUsedLater`'s `none`,
  `CoreDefs.lean:897–900`): 4
* site, all with `fuel > 0`: `none` (`occ = 0` with range `[nP, hi0)`), `pi` (`occ dom = 0`,
  `NpInst1`, `NpSite(fuel-1, depth+1)`), `let` (record `let _ v b`, `b` record `(BVAR,0)`,
  `Spine(v)` head const with `NpViewInd`), `fvar`, `ind` (`NpViewInd` of the head). `fvar` and `ind`
  are the `_` arm: kind ≠ `pi`, and not `let` with body record `(BVAR,0)`
  (`NestedPublicSites.lean:19–37`): 5
* sites — `nil` (`i = |fvs|`), `step` (`Get(fvs,i)` record `fvar(_, ty)`, no index check;
  `NpSite(K, fuel, hiAt 0 + i, ty)`; `NpSites(i+1)`): 2
* `instlit` (`NpViewInd`, `NpStrip` exists, `NpInstPis`, `NpPiAll` residue `sort s`,
  `NpInstBind`, `ClEq(s, sort) = 2`): 1
* instbind — `nil`, `step`: 2
* `keyat` (`NpViewInd`, arity, `NpPiAll` residue sort, `NpLInst`, `NpSpine(K,1,…)`): 1
* entry — `ok` (`NpViewCtor`, `NpStrip(type, np+nf)`, head `const(C,_)`), `none-kind`
  (`NpViewNot(k, 2)`), `none-short` (`NpPiAll.n < np+nf`), `none-name` (head `const(n,_)`,
  `n ≠ C` by slot), `none-head` (head kind ≠ const), `Positivity.lean:422–430`: 5
* container (suffix `filterMap`) — `nil` (`i = |ctors|`, `NpViewInd(C)`), `keep` (`NpCtorEntry ok=1`), `skip` (`ok=0`); `res-empty` (at 0, none kept ↦
  `(nparams, [])`), `res-some` (↦ `(first, acc)`): 5
* groupctors — `nil`, `cons-eq` (`NpContainerRes`; `nPc' = nPc`; `Concat`), `cons-empty` (`nPc' ≠ nPc`,
  `cs = []`), the `||` arms of `PosDeriv.lean:94`: 3
* mates (`eraseDupsBy.loop`) — `start` (`i = 0`, `acc = []`), `keep` (`IndMember(a, acc) = 0`,
  `acc' = Concat([a], acc)`), `dup` (`= 1`): 3
* filterne — `nil`, `keep` (entry `≠ C`), `drop` (entry `= C`): 3
* `crest` (`NpFvarSeq(ph, 0)` with `\|ph\| = \|ds\|`, `NpInstPis(ph, NpLInst…)`, `NpRepApps`,
  `NpRepF(Concat(ds, holes))`): 1
* img — `nil`, `member`, `frame` (`NpMap repf` with the shorter prog's array), `none`: 4
* `ctornf` (`NpImgArr`, `NpCloseT`, `NpRepF`, `NpMap repf`): 1
* `uniform` (`NpPiDomsOcc = 0`, `NpInstPis(phs)`, `NpRepApps`, `NpOcc(·,names,0,0) = 0`): 1
* fields (`FieldSortOk`, `NestedPublicWalk.lean:47–51`) — `nil`; then `NpInfer` and one of: `step-type`
  (`isProp = 0`, `ClLeqTop(u,s) = 2`), `step-small` (`isProp = 1`, `large = 0`), `step-zero`
  (`isProp = large = 1`, `ClEq(u,zero) = 2`), `step-index` (`isProp = large = 1`, `ClEq(u,zero) ∈
  {0,1}`, `Contains(idx, fv) = 1`): 5
* `absctor` (`NpLpIn(nf, L, nu+L)`, `NestedPublicPositiveWalk.lean:173`; `NpOpen`, `NpFields`), `roottele` (`NpCrest`, `NpWalkTele`,
  `NpCloseT`, `NpAbsCtor`): 2
* rootfuel — `nil`, `step` (`NpCrest`, `NpDepth`, `n ≤ depth + 1024`; the `some` arm only):
  2
* `rootwalk` (`NpWalkCtors` at fuel `n`, `NpRootFuel(K,t,0,n)`): 1
* rootwalkall — `nil`, `step` (`NpRootWalk`): 2
* rootloop — `nil`, `step` (`j < nCtors_t`: `NpUniform`, `NpRootTele`; the RootSites witnesses
  of constructor `(t,j)`: `NpCtorE`, `NpCrest` (at `ctx.lps`, `ctx.params`, `holes`), `NpOpen(crest,
  nF, hiAt 0) = (fvs, _)`, `NpSites(K, fvs, fuel, 0)`, `NestedPublicSites.lean:44–49`), `next`
  (`j = nCtors_t` ↦ `(t+1, 0)`): 3
* `root` (`NpOpen(formers[0]*, nP, 0).fvs` = params; `NpHoles(k)`; `NpRootWalkAll(K, k)`; `NpRootLoop`
  complete): 1
* holes — `nil`, `step`: 2
* seedfuel — `nil`, `step`: 2
* `seed` (`NpSeedMap(K, holes, ds, ds')`, `NpInstLit`, `\|ds\| = nPc`, `NpWalkFrame`, head name,
  `NpSeedFuel`): 1

### 1.11 `select`

| bus | fields | holds iff |
| --- | --- | --- |
| `NpRow` | `K, ctor:C, lvls:LA, ds:EA, ty:E` | `RelaxedRows e` |
| `NpRowCls` | `K, ctor:C, lvls:LA, ds:EA, ty:E, c:N` | (a) ∧ (b) for classes `< c` |
| `NpRowClsCtor` | `K, c:N, ctor:C, j:N, hit:N, at:N` | `(ctors.drop j).any (·.name == ctor)`, `at` the first hit (`NestedPublicSelection.lean:69`); nil at `nCtors ≤ j`, read at 0 |
| `NpKeyMatch` / `NpKeyMatchNo` | `K, c:N, us:LA, ds:EA` | `KeyMatch` / `¬KeyMatch` |
| `NpPairs` / `NpPairsNo` | `K, as:EA, bs:EA, j:N` | `PairsLit` / negation, over `drop j` |
| `NpPairLit` / `NpPairNo` | `K, a:E, b:E` | `ParamPairLit` / negation |
| `NpAlias` / `NpAliasNo` | `K, n:C, c:C` | `AliasPair` / negation |
| `NpRowRef` | `K, c:N, j:N, ty:E` | `RowRefAt … x_j e` (`e.ty = ty`) without the `ctor` conjunct, which `rowcls-match` discharges |
| `NpRowRefLeaf` | `K, c:N, j:N, ty:E, i:N` | the leaf clause, fields `≥ i` |
| `NpTeleRel` | `K, c:N, j:N, i:N, A:E, B:E` | `teleRelB (specs.drop i) A B` |
| `NpFieldRel` | `n:N, k:N, A:E, B:E` | `fieldRelB n k A B` |
| `NpCanonLeaf` | `d:N, nF:N, T:E, i:N, tele:N, bs:EA, l:E` | `canonLeaf … = some (bs, l)` |
| `NpRowMatch` | `K, c:N, j:N, ty:E, i:N` | `RowMatch` over fields `≥ i` |

**Not reached by a recorded block:** `aliasno-*` other than `aliasno-notdefn`, `pairsno-len` and
`pairno-scope` are reached by no block of the repository inputs (one container's keys have one
length; elaborated keys are in scope; the first non-literal parameter pair must be rigidly
apart). They are literal Lean cases, exercised by hand-built accepted and rejected rows.

Rules (41):
* `row` (`NpRowCls(…, nCls)`): 1
* rowcls — `nil`, `absent` (`NpRowClsCtor` with `hit = 0`), `match` (hit; `NpKeyMatch`; `NpRowRef`,
  `NpRowMatch`), `apart` (hit; `NpKeyMatchNo` ∧ `NpKeyApart`): 4
* rowclsctor — `nil`, `hit` (`||` true arm, no tail read), `miss` (slot ≠, then `j+1`): 3
* `keymatch` (`ClEqL(·,·,0) = 2`, `NpPairs`): 1
* keymatchno — `levels` (`ClEqL ∈ {0,1}`), `pairs` (`NpPairsNo`): 2
* pairs — `nil`, `cons`: 2
* pairsno — `len`, `at` (`NpPairNo`): 2
* pairlit — `eq` (scope fields; `NpRepF` canon ×2; `NpRepConst` ×2; ids equal), `alias` (scope;
  canon/abs images `const N []`, `const C []` in either order; `NpAlias`): 2
* pairno — `scope` (a scope field fails; column tests), `neq-form` (`NpNeq` of the abstracted canon
  terms; the images are not both `const _ []`, record tests), `neq-alias` (`NpNeq`; both are;
  `NpAliasNo` in both orientations): 3
* `alias` (`NpViewDefn(N)` arity 0, type record `sort s`, value record `const C []`;
  `NpViewInd(C)` arity 0, type record `sort t`, `s == t` by id; `N ≠ C`): 1
* aliasno — `same`, `notdefn` (`NpViewNot(N,3)`), `badval` (value record kind ≠ `CONST`, or slot
  ≠ `C`, or level array length ≠ 0), `notind` (`NpViewNot(C,0)`), `arity-n` (`NpViewDefn(N)`: arity ≠ 0
  or type record not `SORT`), `arity-c` (`NpViewInd(C)`: likewise), `sort` (`ClNeq(s,t)`): 7
* `rowref` (ctor slot equal; `NpErase(x.tyN) = A`, `NpErase(ty) = B`, `NpTeleRel(c, j, 0, A, B)`;
  kinds via `NpOpen(ty, nF, nP+k)` + `NpFieldsOf`; `NpRowRefLeaf`). There is no equality of `ty`
  with `x.tyN`. The `ctor` conjunct (`NestedPublicSelection.lean:55`) is `rowcls-match`'s
  hit `e.ctor = NpClsCtor(c,at).slot` together with `rowref`'s read
  `NpGenCtor(c,j).slot = NpClsCtor(c,j).slot`: 1
* rowrefleaf — `nil`, `ord`, `rec` (`NpCanonLeaf`, `Spine`, `NpOcc(…,0,0) = 1`): 3
* telerel — `nil`, `none`, `some` (`NpFieldRel`): 3
* fieldrel — `leaf` (heads, lengths, `NpDropL` ids equal), `pi` (domain ids equal): 2
* `canonleaf` (`NpErase`, `NpFvarSeq(cf, d)` with `\|cf\| = nF`, `NpPiDomsWith(cf, ·)`, `Get`,
  `NpStrip`): 1
* rowmatch — `nil`, `ord`, `rec`: 3

### 1.12 `apart`, ctorRow bundle

| bus | fields | holds iff |
| --- | --- | --- |
| `NpKeyApart` | `K, c:N, us:LA, ds:EA` | `KeyApartAt` |
| `NpParamsApart` | `K, h:N, d:N, as:EA, bs:EA, j:N` | `ParamsApartAt` over `drop j` |
| `NpParamApart` | `K, h:N, d:N, a:E, b:E` | `ParamApartAt` |
| `NpApart` | `K, h:N, d:N, x:E, y:E` | `ApartAt` |
| `NpApartArgs` | `K, h:N, d:N, as:EA, bs:EA, j:N` | `ApartArgsAt` |
| `NpApartPair` | `K, d:N, x:E, y:E` | `ApartPairAt` |
| `NpApartHeads` | `K, d:N, x:E, y:E` | `ApartHeadsAt` |
| `NpHeadData` | `K, d:N, x:E` | `ApartHeadData` |
| `NpDirect` | `x:E, y:E` | `DirectApart` |
| `NpApartInert` | `K, x:E` | `ApartInert stage2` |

**Not reached by a recorded block:** `params-shortl`/`-shortr`, `param-open-*`, `pair-right` and
`headsat-right` are reached by no block of the repository inputs (one container's keys have one
length; elaborated keys are in scope; no input has a proof among apart parameters). They are
literal Lean cases, exercised by hand-built accepted and rejected rows.

Rules (33):
* key — `lv` (`ClEqL = 1`), `params` (`ClEqL = 2`, `NpParamsApart` at depth `nP + k`, `absM` from
  `tHoles`): 2
* params — `here` (`NpParamApart`), `skip` (`NpPairLit`), `shortl`, `shortr`: 4
* param — `open-abvar` (`lbr(a) ≠ 0`), `open-bbvar` (`lbr(a) = 0`, `lbr(b) ≠ 0`), `open-afvar`
  (both 0, `fvb(a) > |pfvs|`), `open-bfvar` (…, `fvb(a) ≤ |pfvs| < fvb(b)`), the `&&` arms of
  `NestedPublicSelection.lean:18–19`; `rigid` (`NpRepF`, `NpRepConst`, `NpApart`): 5
* at (`ApartAt` constructors) — `at-direct` (`NpApartPair`, `NpDirect`), `at-spine` (`NpApartPair`,
  heads id-equal, equal arg counts, `NpApartArgs`), `at-heads` (`NpApartPair`, equal arg counts,
  `NpApartHeads`): 3
* args — `here`, `skip` (`NpLS`): 2
* pair — `pair-left` (`NpApartInert` ×2, `NpNeq`, `NpInfer(K,2,d,·,sort)` ×2, `NpNonProof(x,1)`),
  `pair-right` (… `NpNonProof(x,0)`, `NpNonProof(y,1)`), `NestedPublicApartness.lean:51`: 2
* headsat — `headsat-left`, `headsat-right` (provide `NpApartHeads`: `NpApartInert` ×2, `NpNeq`,
  `NpDirect`, `NpHeadData` ×2, and the `||` arm (`NestedPublicApartness.lean:65`) as in `pair`): 2
* `headdata` (`NpInfer`, `NpEndsSort(·, 1)`, `NpInfer` to sort `u`, `ClEq(u, zero) = 1`): 1
* direct — `fvars`, `consts`, `fvar-const`, `const-fvar`, `fvar-app`, `app-fvar`, `const-app`,
  `app-const`, `lengths`: 9
* inert — `fvar`, `family` (`NpStage(K,2,c,1)`), `app`: 3

### 1.13 `classes`

| bus | fields | holds iff |
| --- | --- | --- |
| `NpCRSlots` | `K, n:N, mp:EA, d:N, e:E, s:N` | `classReadSlots` reproduces `NpSlot`s from `s` |
| `NpCRMinor` | `K, mp:EA, d:N, dom:E, s:N` | `classReadMinor … dom = some slots[s]` |
| `NpCRIh` | `K, mp:EA, d:N, fvs:EA, q:N, s:N, l:N` | the `ihs` filterMap over `fvs.drop q` gives `NpIh(s, l..)` |
| `NpMotPos` | `K, s:N, mp:EA` | `mp` = `(List.range s).filter (slots[·]? is .motive)` as bvar codes (`ClassRead.lean:136–137`) |
| `NpFindN` | `xs:EA, v:N, j:N, idx:N` | `findIdx (· == v)` on the bvar-coded list from `j` (`idx = \|xs\|`: none) |
| `NpCRRec` / `NpCRRecAll` | `K, r:N` | recursor `r`'s `recCls` / all of `recs.drop r` (nil at `nRecs`, read at 0) |
| `NpCRead` | `K` | C20 |
| `NpNPc` | `K, i:C, n:N` | `classNPcOf` |
| `NpKeyOk` | `K, c:N` | C21 |
| `NpMajor` | `K, c:N` | `MajorLiteral` ∧ `pubMajor` (C23a) |
| `NpClsCtors` | `K, c:N, j:N` | `M.ctors.drop j` matches (member `NpCtorE`; outside `NpContainerRes`); nil at `nCtors`, read at 0 |
| `NpPins` / `NpPinsDs` | `K, c:N` / `K, c:N, j:N` | `PinsAt` |
| `NpMemScan` | `K, t:N, c:N, hits:N` | classes `≥ c` with `member = t+1` number `hits` (C24); nil at `nCls`, read at 0 |
| `NpMemScanAll` | `K, t:N` | `NpMemScan(K, t', 0, 1)` for every member `t' ≥ t`; nil at `k`, read at 0 |
| `NpClassesStep` / `NpClasses` | `K, c:N` / `K` | C21–C23 and `pubMajors`' step for classes `≥ c` (suffix; nil at `nCls`, read at 0) / C20–C24 |

Rules, `CL:…/ClassRead.lean`. Every `memberNames.findIdx? (· == I) = some t` is read as
`NpMem(t).slot = I`, `NpTake(block, t, pre)`, `IndMember(I, pre) = 0` (first index):
* `read` (`NpOpen(rec0.type, nP, 0)`, `NpCRSlots(…, 0)`, `NpCRRecAll(K, 0)`), `reccls`
  (`NpOpen(type, mI+1)`, head `fvar p`, `NpMotPos(K, nSlots, mp)`, `NpFindN(mp, p-nP)`): 2
* motpos — `nil` (`s = 0`, `mp` empty), `motive` (`NpSlot(K,s,1,…)` ↦ `snoc(mp, bvar s)`),
  `minor` (`NpSlot(K,s,0,…)` ↦ `mp`): 3
* reccls-all — `nil` (`r = nRecs`), `cons` (`NpCRRec(K, r)`, then `r+1`): 2
* slots — `nil`, `motive` (`NpSlot`; residue record sort; last binder head `const I us`; `NpNPc`; `NpTake`;
  `cls` = accumulator), `minor` (residue not sort; `NpCRMinor`): 3
* `minor` (`NpPiAll`, `NpOpen`, `Spine`, `NpFindN`, `NpCRIh`): 1
* ih (`ClassRead.lean:92–104`) — `nil`, `hit`, `skip-head`, `skip-motive-low` (`p' < nP`),
  `skip-motive-miss` (`NpFindN` none; the two `none`s of `classOfMotiveVar`, `:79–80`),
  `skip-noargs`, `skip-lasthead`, `skip-below` (`f < d`): 8
* findn — `miss-end`, `hit` (index field = `v`), `step`: 3
* npc (`GenRec.lean:492–494`) — `member`, `ind` (`NpViewInd`), `other` (the `_` arm: `IndMember =
  0`, `NpViewNot(I,0)`): 3
* `key` (`NpRepF` openers ↦ params; `NpScopeA(ds, nP, 0)`, `RC:227–228`): 1
* major — each rule also reads `pubMajor`'s own arm (`NestedPublicGenerator.lean:37–56`): `member`
  (`lvls == lps.map param`, `ds.take nP == pfvs.take nP`, by id), `outside` (`pubOutsideIdx`, `:27–33`; `IndMember = 0`; `NpContainerRes`; `NpTake` length; `NpScopeA(args.take
  np, nP, 0)`;
  `NpOccAny(…,0,0) = 1`; `NpViewInd`; `NpPiAll` residue sort; `NpLInst`; `NpInstPis`; `ClEq(s,
  sort) = 2`; `nIdx = NpPiAll.n`): 2
* clsctors — `nil`, `member` (`NpCtorE`), `outside` (`NpContainerRes`), `NestedPublicGenerator.lean:79,95`: 3
* pins — `pins-member` (`member ≠ 0`), `pins-outside` (`member = 0`, the five conjuncts of
  `PinsAt`, `RC:134–140`); pinsds — `nil`, `step`: 4
* memscan — `nil`, `hit`, `miss`: 3
* memscanall — `nil` (`t = k`), `cons` (`NpMemScan(K, t, 0, 1)`, then `t+1`): 2
* classes-step — `nil` (`c = nCls`), `step` (`NpKeyOk`, `NpMajor`, `NpPins`, `NpClsCtors(K,c,0)`, then `c+1`); `done` (`NpCRead`, `NpClassesStep(K, 0)`, `NpMemScanAll(K, 0)`,
  C22 count): 3

### 1.14 `generator`

| bus | fields | holds iff |
| --- | --- | --- |
| `NpMinorScan` | `K, c:N, C:C, s:N, hits:N, at:N` | slots `< s` matching `(c, C)` |
| `NpMinorSlot` | `K, c:N, C:C, s:N` | `classMinorSlot = ok (s, ihs_s)` |
| `NpIhScan` | `K, s:N, i:N, l:N, hits:N, t:N` | `(ihs.drop l).filter (·.1 == i)` has `hits` entries, `t` the first's class (0 if none); nil at `nIhs`, read at 0 |
| `NpFieldsOf` | `K, c:N, j:N, s:N, fvs:EA, i:N` | `classFieldsOf … i (fvs.drop i) = ok (kinds.drop i)` |
| `NpCtorGen` | `K, c:N, j:N` | `pubCtorWith` |
| `NpFormerTy` | `K, c:N` | `pubFormerTy` |
| `NpMajorAt` | `K, c:N, d:N, ifs:EA, maj:E` | K70 |
| `NpMotiveTy` | `K, c:N, d:N, out:E` | K71 |
| `NpIhParts` | `K, t:N, tele:N, w:E, d:N, xs:EA, idx:EA` | K72 |
| `NpMinorTy` | `K, c:N, j:N, d:N, out:E` | K73 |
| `NpMinorIhs` | `K, c:N, j:N, d:N, fvs:EA, ws:EA, i:N, acc:EA` | K73's IH list over fields `< i` (`l = \|acc\|`) |
| `NpPreOk` | `K, i:N` | `sb[i]` is `slotBs`' entry `i`, with `sb = NpDropL(pre, nP)` |
| `NpPreFind` | `K, c:N, C:C, j:N, x:N` | first constructor `x ≥ j` of class `c` named `C` |
| `NpGenRecTy` | `K, c:N, t:E` | K75 |
| `NpRecOfScan` / `NpRecOf` | `K, t:N, r:N` / `K, t:N, name:C` | `recCls[r'] ≠ t` for all `r' < r` / K79 (the first `r`, `find?` over `List.range`) |
| `NpGenRule` | `K, c:N, j:N, rlvls:LA, out:E` | K76 |
| `NpRuleIhs` | `K, c:N, j:N, rlvls:LA, fvs:EA, ws:EA, pvars:EA, i:N, acc:EA` | K76's IH list |
| `NpPreAll` | `K, i:N` | `NpPreOk` for every slot `< i` |
| `NpCtorGenAll` | `K, c:N, j:N` | `NpCtorGen(K, c, j')` for `j ≤ j' < nCtors` (`mapM`; nil at `nCtors`, read at 0) |
| `NpGenStep` / `NpGen` | `K, c:N` / `K` | classes `≥ c`: `NpFormerTy` and `NpCtorGenAll(K, c', 0)` (nil at `nCls`, read at 0) / C28, C31–C34 |

Rules, `CL:…/GenRec.lean`:
* scan (`GenRec.lean:222–224`) — `nil`, `hit`, `miss-cls` (`cls ≠ c`), `miss-ctor` (`cls = c`,
  `ctor ≠ C`), `motive` (`NpSlot.motive = 1`): 5
* `minorslot` (`hits = 1`): 1
* ihscan — `nil`, `hit` (`NpIh` with `field = i`), `miss`: 3
* fields — `nil`, `ord` (`NpOcc(w,names,0,0) = 0`, `NpIhScan(K,s,i,nIhs) hits = 0`), `rec` (`NpOcc = 1`, `hits = 1`
  at class `t`, `tele = NpPiAll(w).n`): 3
* ctor — `ctor-member` (`targetCtorAt` = `NpCtorE.typeR`), `ctor-outside` (`NpViewCtor(K,0,·)`,
  `NpLInst(type, M.lvls)`), `RecCheck.lean:377–380`; both read `NpCls`, `NpGenCtor`, `NpKind`
  entries, `NpInstPis(M.ds, ·)`, `NpMinorSlot`,
  `NpOpen(tyN, nF, nP+k)`, `NpFieldsOf`: 2
* formerty — `member`, `outside`: 2
* `major`, `motivety` (`NpMajorAt`, `NpMap fvtype`, `NpCloseT`), `ihparts`, `minorty`
  (`NpMinorIhs`): 4
* minorihs — `nil`, `ord`, `rec` (`NpIhParts`, `NpMap fvtype`, `NpCloseT`): 3
* pre (`slotBs`, `GenRec.lean:162–172`) — `motive` (`NpMotPos(K, s, mp)`, `c = len(mp)`, `NpMotiveTy`),
  `minor` (`NpPreFind`, `NpMinorTy`). Each checks `Get(sb, s)` and gives `NpPreOk`: 2
* prefind — `hit`, `miss`: 2
* `rectype` (`NpMajorAt(c, \|pre\|)`, `NpMap fvtype`, `Concat`, `NpCloseT`): 1
* recofscan — `recofscan-nil` (`r = 0`), `recofscan-miss` (`NpRecE(K,r).cls ≠ t`, `r ↦ r+1`); `recof`
  (the `find?` true arm: `NpRecOfScan(K,t,r)`, `NpRecE(K,r).cls = t`): 3
* `rule` (slot by `NpMinorScan`; `NpOpen(tyD, nF, rP)`; `NpPiDomsWith`; `NpRuleIhs`; `NpCloseL`):
  1
* ruleihs — `nil`, `ord`, `rec` (`NpIhParts`, `NpRecOf`, `NpCloseL`): 3
* preall — `nil`, `step` (`NpPreOk`): 2
* ctorgenall — `nil` (`j = nCtors`), `cons` (`NpCtorGen(K,c,j)`, then `j+1`): 2
* genstep — `nil` (`c = nCls`), `step` (`NpFormerTy(K,c)`, `NpCtorGenAll(K,c,0)`, then `c+1`); `gen`
  (`NpClasses`, `NpGenStep(K, 0)`, `NpPreAll(K, nSlots)`, `NpMap(9, …, params, pmap)`,
  `NpDropL(pre, nP, sb)`, `|sb| = nSlots`, `Concat(pmap, sb, pre)`): 3

### 1.15 `recursor`

| bus | fields | holds iff |
| --- | --- | --- |
| `NpRecOk` | `K, r:N` | C37, C38, C40–C42, C44 |
| `NpRuleOk` | `K, r:N, j:N` | C39, C43, C45 |
| `NpShape` | `K, r:N, j:N` | C41 prefix |
| `NpKeys` | `K, r:N, j:N, j2:N` | C13: rule `j`'s slot differs from rules `< j2` |
| `NpNestedOk` | `K, r:N` | K83 (C42) |
| `NpRecTy` / `NpRecTyDom` | `K, r:N` / `K, r:N, j:N` | `RecTypeAt` |
| `NpRuleAgree` | `K, r:N, j:N` | `RuleAgreeAt` |
| `NpResAll` | `K, r:N, j:N, rbs:EA, i:N` | `ResolvesAt` for `rbs.drop i` |
| `NpRecsStep` / `NpRecsDone` | `K, r:N, j:N` / `K` | recursors `< r` and rules `< j` of `r` done / all done |

**Ordering.** `NpGenRecTy`/`NpGenRule` rest on the header's generator entries, which are
witness data until `NpGen(K)` holds. The `rec-*`/`rule-*` facts are sound only together with
`np-seal-ok-gen`'s required `NpGen(K)` read (§1.18).

Rules (28):
* rec (5: `getD` and `recKExpected` cases, `RecCheck.lean:463–466`, `RC:287`) — `rec-outside`
  (`member = 0`, `tgt = k`), `rec-many` (`member = t+1`, `tgt = t`, `nCtors ≠ 1`), `rec-k` (one ctor,
  `k ≠ 1`), `rec-prop` (`k = 1`, `isProp = 0`), `rec-fields` (`k = 1`, `isProp = 1`,
  `NpClsCtor(c,0).nF ≠ 0`). All read `NpRecE`: C37; C38 (rP/mI/`NpGenRecTy`/`NpLBB(t,0)`, `NpNoFv(t)`,
  `NpLpIn(t,0,nu+L)`/`NpInfer` ×2/`NpCmpAt`); C40; C41
  (`NpShape`); C42 (`NpNestedOk`); C44 per disjunct (`RC:296–298`): each `rec-*` is `-eq` (id `type = gty`) or `-at` (`NpRecTy`;
  the ids may be equal); `cls < nCls`. 10 rules.
* shape — `nil`, `step`.
* keys — `nil`, `step` (slot ≠).
* nested — `plain`, `aux` (`NpStrip(type, mI)`, `Spine(dom) = (const(_, us), args)`, `us` id
  `lvls`, `NpMap abspre`, `NpMap lift`, `NpBvarSeq(bv, mI-rP)`, `args` id
  `Concat(liftedPins, bv)`).
* `recty` (`NpRecTyDom(K,r,n)`, `NpStream`; `.closed`: `NpLBB(s,0)`, `NpNoFv(s)`, `NpNoFv(g)`,
  `NpLpIn(s,0,nu+L)`); rectydom — `nil`, `step` (`NpStream`).
* `rule` (`NpRuleE`; C39 `NpGenRule`, `NpLBB(g,0)`, `NpNoFv(g)`, `NpLpIn(g,0,nu+L)`, `NpStripL`, `NpResAll`, `NpInfer`; C43; C45 per disjunct
  (`RC:299–302`): `rule-eq` (id `rhs = gen`), `rule-at` (`NpRuleAgree`; the ids may be equal); C13
  `NpKeys(K, r, j, j)`). 2 rules.
* resall — `nil`, `step`.
* `agree` (`NpInfer` ×2, `NpStream` ×2; `.closed` as `recty`); the `rule` row reads `NpRuleAgree` for C45.
* recsstep — `nil` (`(0,0)`), `rule` (`NpRuleOk(r,j)` ↦ `(r, j+1)`), `next` (`j = nRules_r`,
  `NpRecOk(r)` ↦ `(r+1, 0)`); `done` (`NpRecsStep(K, nRecs, 0)`).

### 1.16 `iota`

| bus | fields | holds iff |
| --- | --- | --- |
| `NpFire` | `K, r:N, nested:N, lvls:LA, pins:EA` | `recFire` (K85) |
| `NpIotaFrame` | `K, r:N, pre:EA, doms:EA, body:E, u:L` | K91 |
| `NpMinors` | `K, r:N, mot:N, q:N, acc:EA` | K92 below `q` |
| `NpPartsOf` / `NpPartsAt` | `K, r:N, i:N, fd:EA, idx:EA, us:LA, params:EA` | K93 / K95 |
| `NpLvlEqL` | `K, as:EA, bs:EA, j:N` | `listRel lvlEq` |
| `NpAnnEq` | `K, h:N, s:E, c:E` | `AnnotationEqAt` |
| `NpAnnL` | `K, as:EA, bs:EA, j:N` | `AnnotationListAt` |
| `NpIota` / `NpIotaAll` | `K, r:N, i:N` | C48 for one rule / all before `(r, i)` |

Rules (26):
* fire — `plain` (`tgt < k`); `nested` (`NpStrip(type, mI)`, `pi dom`, head const, `NpTake`,
  `NpMap drop`); `fb-short` (`NpPiAll(type).n < mI`); `fb-nopi` (body kind ≠ pi); `fb-nohead`
  (head kind ≠ const).
* `frame` (`NpStrip` ×2, `NpPiAll`, `Spine`): gives `NpIotaFrame`.
* minors (`IotaEq.lean:90–95`) — `nil`, `hit`, `miss-before` (head `bvar`, `mot ≥ q`),
  `miss-index` (head `bvar`, `mot < q`, `m ≠ piTele.1 + (q-1-mot)`), `other`
  (head not `bvar`).
* `partsof` (`NpIotaFrame`, `NpMinors`, `NpStrip`, `NpMap liftj` for field domains, `NpMap droplift`
  for indices).
* partsat — `partsat-plain`, `partsat-nested` (`IotaRead.lean:54–66` match on `rl.fire`). Levels
  and params come from `NpFire`. For `plain`: `ctorLevels` is `lv` with
  `LevelParams(lv, L)` and `\|lv\| = arity(cvj)` (arity from `NpFCtor`; `IotaRead.lean:54–58`);
  params via `NpBvarSeq`. Then `NpLInst`, `NpStrip`, `ArrayReverse`, `NpInstLift`, and the
  guards.
* lvleql — `nil`, `cons`.
* ann — `levels` (`NpLvlEq`), `unary`/`binary` (`NpAnnRole(slot) = 1/2`, head level array of
  length 1, `NpAnnEq` on the first argument).
* annl — `nil`, `cons`.
* rule (one per disjunct of `IotaRelationAt`, `NestedPublicReadings.lean:64–69`; both read
  `NpPartsOf`, `NpFCtor`, `NpPartsAt`, ids equal) — `rule-levels` (`NpLvlEqL`), `rule-ann` (fire
  plain ∧ parameters via `NpStrip` ×2 + `NpLInst` at the `LevelParams(lv, L)` levels, `NpRecE`
  for `cv.type`, `NpHdr` for `L`, + `NpAnnL` ∧ fields `NpAnnL`).
* iotaall — `nil`, `step` (`NpIota(r,i)` ↦ `(r, i+1)`), `next` (`i = nRules_r` ↦ `(r+1, 0)`).

### 1.17 `tables`

| bus | fields | holds iff |
| --- | --- | --- |
| `NpTables` | `K, t:N, i:N` | `blockTables` over members `≥ t` gives tables `≥ i` |
| `NpProjBodies` | `K, T:C, vs:EA, k:N, i:N, rest:E, tb:N` | K90 |
| `NpProj` / `NpProjBody` | `K, tb:N` / `K, tb:N, i:N` | C47 |
| `NpRes` | `K, lvl:N, e:E` | `ResolvesAt` |
| `NpProjAll` | `K, tb:N` | `NpProj` for tables `< tb` |
| `NpTablesDone` | `K` | C46 ∧ C47 |

Rules (22):
* tables — `nil`, `struct` (one constructor ∧ `nIdx = 0`; `NpStrip(typeR, nP)`; the `some` case
  of `structProjBodies`), `skip-index` (one constructor, `nIdx ≠ 0`), `skip-ctors` (`nCtors ≠ 1`)
  (`BlockShape.lean:105–108`).
* pb — `step` (`k > 0`; `NpInstLift`, `Concat`), `nil`. `struct` reads `NpBvarSeq`, `ArrayReverse`,
  `NpProjBodies(…, 0, …)` and `NpTbl`/`NpTblBody`.
* `proj` (`NpProjBody(K,tb,nF)`, former via `NpViewAny`); projbody — `nil`, `step` (`NpNoFv(b)`, `NpLpIn(b, L, nu+L)`, `NpLBB(b, nP+1)`, `NestedPublicReadings.lean:40–41`, `NpRes`).
* res — `sort`, `bvar`, `const` (`NpViewAny`), `app`, `pi`, `lam`, `let`, `proj` (`NpViewAny` of
  the owner), `nat` (`NpLit`), `str` (`NpLit`).
* projall — `nil`, `step` (`NpProj`).
* `done` (`NpTables(K,0,0)` closed at `nTbls`, `NpProjAll(K, nTbls)`).

### 1.18 `seal`

| bus | fields | holds iff |
| --- | --- | --- |
| `NpAnchor` | `K, q:N` | `provide_once` by `np-seal-adm` (decision 3) |
| `NpMemOk` / `NpMemIdx` | `K, t:N` / `K, t:N, k:N` | C8, C11, C14, C15, C17, C18 |
| `NpCtorOk` | `K, t:N, j:N` | C10, C19 |
| `NpRecFlag` | `K, t:N, j:N, acc:N` | C9 `syntacticRecursive` from `(t, j)` on: `(ctors_t.drop j).any p || (members.drop (t+1)).any …` |
| `NpMemOkAll` | `K, t:N` | `NpMemOk` for members `< t` |
| `NpCtorOkAll` | `K, t:N, j:N` | `NpCtorOk` for all constructors before `(t, j)` |
| `NpSeedAll` | `K, c:N` | `NpSeedOk` for every outside class `< c` |
| `NpAuxAll` | `K, a:N` | `NpAux` and its closed `NpAuxRule` chain for aux `< a` |
| `NpOk` | `K, g:N` | group `g` done (0 header … 9 aux) |
| `NpCertified` | `K` | the relaxed certificate holds (`Admits.nested.step`) |
| `NpSpec` | `K, i:N, offset:N, chain:D, ax:AX` | spec fold after `i` members (`NestedBlockSpec` at `1c75dc83`) |
| `NpCtorSpec` | `K, i:N, j:N, chain:D, ax:AX` | constructor spec fold (`NestedCtorSpec` at `1c75dc83`) |
| `NpBlockRoot` | `K, root:D, ax:AX` | block root and axiom set (`NestedRoot` at `1c75dc83`) |
| `NpOuter` | `K, i:N, offset:N, total:N, chain:D` | publication outer chain |
| `NpInner` | `K, i:N, j:N, offset:N, chain:D` | publication inner chain |

Rules (39):
* `member` (C8, C11, C14, C15, C17; `NpMemIdx(K,t,nIdx)`); memidx — `nil`, `step`.
* `ctor` (C10, C19 with `NpFields`; gives `NpCtorOk`).
* recflag (`NestedPublicLayout.lean:76–78`, nested `List.any`) — `nil` (`(k, 0)`, `false`), `hit`
  (`NpPiDomMent(type, names) = 1`, `true`, no tail read), `miss` (`= 0`, the rest at `j+1`), `next`
  (constructors `[]` ↦ the rest at `(t+1, 0)`); `ok-ctors` reads `NpRecFlag(K, 0, 0, recursive)`.
* memokall — `nil`, `step` (`NpMemOk`).
* ctorokall — `nil`, `step` (`NpCtorOk`), `next`.
* seedall — `nil`, `member` (skip a member class), `outside` (`NpSeedOk`).
* auxall — `nil`, `step` (`NpAux`, `NpAuxRule(K,a,nRules)`).
* ok:
  * `header`;
  * `members` (`NpMemOkAll(K,k)`);
  * `ctors` (`NpCtorOkAll(K,k,0)`, `NpRecFlag` closed);
  * `classes` (`NpClasses`);
  * `root` (`NpRootOk`, `NpSeedAll(K,nCls)`);
  * `gen` (`NpGen`; **required**: the recursor family's generated facts rest on it);
  * `recs` (`NpRecsDone`);
  * `tables` (`NpTablesDone`);
  * `iota` (`NpIotaAll(K, nRecs, 0)`);
  * `aux` (`NpAuxAll(K, nAux)`).
* `certified` (`NpOk(K,g)` for `g = 0..9`).
* Restored from `1c75dc83:rule/nested/publish.rs` (10):
  * `spec-nil`, `spec-ctor-nil`, `spec-ctor-step`, `spec-member`, `spec-root`. These read
    `NpMem`/`NpCtorE` in place of `NestedScan`/`NestedCompiled`, chain `NpCtorSpec` into `NpSpec`,
    keep `BlockHash`/`BlockAxioms`
    and `AxiomUnion`, and produce `NpBlockRoot`.
  * `adm` (R@q): `AdmissionSpan(1,block,first,q)`; `interface_admission`; `NpCertified`;
    `NpBlockRoot` (no claimed `ax`: the publication rows read the block's set from it);
    `NpOuter` start/end, the end closed at `i = nRecs` (aux rows sit at `i ≥ k`), the spec
    fold at `|block| = k`; the final offset is the chain's own sum. It `provide_once`s
    `NpAnchor(K,q)`. No `BlockDone` (its only reader is `family_type` staging, which the
    certificate's views replace).
  * `publish-type`, `-aux`, `-ctor`, `-rule` (C49), reading the entry tables and
    `NpOuter`/`NpInner`. Digest columns: `seed` on `publish-type`/`-aux` and `next` on
    `publish-ctor`/`-rule`, each constrained equal to the computed digest (fully determined). `-aux`
    allows at most 99 auxiliaries (known restriction, §0).

**Published slot attributes.**
* Sources:
  * C49 is `after = p.published before roles` (`NestedPublicData.lean:84–90`): `auxTypes` over
    `Families.published` (`fv/Spec/Rules/Families/Block.lean:114–130`, over `withTypes`, `:83–106`), with `recData`/`recItem` replaced by the public
    recursors'.
  * The ordinary admission is `publish_inductive_member` (`rule/inductive.rs`) and
    `family_admission` (`rule/family.rs`).
* Every publication row constrains all of the following for its slot `c`. F = former, C =
  constructor, R = member recursor, A = auxiliary recursor.
  * **kind:** F `IND`, C `CTOR`, R and A `REC` (`Entry.kind`, `fv/Spec/Rules/Families/Block.lean:75–76`; `.recursorSlot`,
    `NestedPublicData.lean:59`).
  * **arity `u`:** F/C `nu`, R/A `nu + large` (`universeCount`, `constType n`).
  * **type:** `ty` = the entry's type, with conclusion `ConstType(c, u, ty)` (`slotType`,
    `constType`).
  * **no value:** `has_value = 0` (`published` adds no `constValue`).
  * **eliminator:** true exactly for R/A (`fv/Spec/Rules/Families/Block.lean:96`, `NestedPublicData.lean:62`).
  * **isInd:** true exactly for F (`fv/Spec/Rules/Families/Block.lean:106`).
  * **address-derived columns:** `natOpClass`, `natAddress`, `natCtorAddress`, `boolCtorAddress`,
    `stringAddress` from the entry's role (`fv/Spec/Rules/Families/Block.lean:97–101`), and `0`/`false`/`none` for A
    (`NestedPublicData.lean:63–67`). `eagerReduce = false`, `quotAddress = none`
    (`fv/Spec/Rules/Families/Block.lean:102–103`). In the circuit, the address fixes all of these.
  * **privacy:** `SlotPrivate(c) = 0` (`slotPrivate := false`, `fv/Spec/Rules/Families/Block.lean:95`,
    `NestedPublicData.lean:61`).
  * **rank:** `rank(c) = q`.
  * **address:** `Address(c) = ADDR_MEMBER[role, i, j]` under the bound root (as
    `publish_inductive_member`).
  * **axiom set:** `ax(c)` = the block's set (`axiom::set` digest equality).
  * **name:** `FamilyName(block, c, name)`. R is `former.name.str "rec"` (`RC:181`); A is
    `first.rec_<a+1>`.
* Data, by slot class:
  * F: `IndData(c, nP, nIdx, nCtors, recursive)`.
  * C: `CtorOf(k, c, j)` and `CtorData(k, nP, nf)`.
  * R/A: `RecData(c, recPrefix, nIdx)` and `RecItem` per rule (`NestedPublicData.lean:86–90`).
    The record (`INFO_REC`, the interface fields) is `[u, nP, nIdx, nCls, nMinors, 0, nRules]`:
    one motive per class and one minor per class constructor, as the kernel counts them. The
    row requires `nP + nCls + nMinors = recPrefix` (forced already by the header and C38b,
    `recPrefix = nP + nSlots`, `nSlots = nCls + nMinors`), so an importer rebuilding `RecData`
    from the record (`boundary.rs`) reads `recPrefix`. `nRecs` and `nRulesTot` need not equal
    `nCls` and `nMinors`: several recursors may share a class.
  * No `RecK` (`isK := false`, `NestedPublicLayout.lean:44`).
* The `block-spec-prefix` AIR (`hash_air.rs`) is restored from `1c75dc83`. It is not an `np-`
  rule.

---

## 2. Closure, totals, groups

**Closure.** Every fact read in §1 is a bus of §1 or an existing relation listed in §0. The bus
declarations (`rule/nested_public/contract.tsv`) are all §1 buses plus `BlockSpecPrefix`.

| family | rules | buses | default group |
| --- | ---: | ---: | --- |
| shift | 109 | 12 | np-shift |
| apps | 58 | 5 | np-replace |
| occur | 117 | 16 | np-occur |
| tele | 22 | 10 | np-shift |
| level | 85 | 15 | np-level |
| header | 19 | 18 | np-seal |
| view | 26 | 12 | np-replace |
| infer | 46 | 11 | np-infer |
| compare | 21 | 7 | np-infer |
| walk | 88 | 37 | np-walk |
| select | 41 | 17 | np-select |
| apart | 33 | 10 | np-level |
| classes | 43 | 18 | np-class |
| generator | 42 | 22 | np-class |
| recursor | 28 | 11 | np-recursor |
| iota | 26 | 10 | np-iota |
| tables | 22 | 7 | np-iota |
| seal | 39 | 16 | np-seal |
| **total** | **865** | **254** (`BlockType` restored among them) + `BlockSpecPrefix` restored | **17 groups** |

**Closure.** For every rule line, every `Np*`/`Cl*` name read is a bus in
§1; every other relation it reads is in §0's existing list. Every bus has at least one providing
rule, and every bus except the terminal `NpCertified` has at least one reader. Every "for all"
has its chain or scan: `NpRootWalkAll`, `NpRootLoop` (with `next`), `NpMemScanAll`, `NpPreAll`,
`NpCtorGenAll`, `NpGenStep`, `NpProjAll`, `NpIotaAll` (with `next`), `NpRecsStep`,
`NpMemOkAll`, `NpCtorOkAll`, `NpRecFlag` (with `next`), `NpSeedAll`, `NpAuxAll`,
`NpClassesStep`, `NpCRRecAll`, and the field and index chains. `ClByCases` (given by `bc-*`, read by `ir-pl`/`ir-pr`)
and `NpMotPos` (given by `motpos-*`, read by `reccls`) close; every count above is the sum of its
section's list.

**AIRs.** 238 + 17 groups + 1 restored standalone (`block-spec-prefix`) = **256**.
The table gives the eleven default groups. `NESTED_FREQUENT` in
`crates/vlean-circuit/src/groups.rs` moves frequently used rules into six additional
groups by observed rows per interaction. Every rule belongs to exactly one group.
This changes padded cost without changing any messages.

## Labels

| Label | con-leche function | Source |
| --- | --- | --- |
| K1 | `instantiate1 e v d` | `ExprOps:28` |
| K2 | `instantiateList e vs d` | `ExprOps:552` |
| K3 | `liftLooseBVars amount c e` | `ExprOps:678` |
| K4 | `instantiateLift e vs d` | `ExprOps:943` |
| K5 | `dropVars n e` | `ExprOps:1161` |
| K6 | `abstract1 e d k` | `ExprOps:740` |
| K7 | `closeTelescope ds i body` | `CL:Kernel/Inductives/Positivity.lean:56` |
| K8 | `closeLams` | `CL:Kernel/Inductives/GenRec.lean:87` |
| K9 | `openPisAtFvars n e i` | `CoreDefs:849` |
| K10 | `stripPis n e` / `stripLams n e` | `ExprOps:881/873` |
| K11 | `piResult`, `Expr.piBinders` | `ExprOps:889, CL:Kernel/Inductives/FieldTele.lean:47` |
| K16 | `Expr.depth` | `Positivity:319` |
| K17 | `Expr.replaceFVars f` | `Positivity:482` |
| K18 | `Expr.eraseFVarTys` | `CL:Kernel/Inductives/RecCheck.lean:134` |
| K19 | `Expr.nestOcc names lo hi` | `Positivity:259` |
| K20 | `structUsedLater cty nP j` | `CoreDefs:897` |
| K22 | `instantiateLevelParams ks us e` | `Level:234` |
| K23 | `allLevelParamsDefined ps e` | `Level:254` |
| K25 | `Expr.lvlEq a b` | `CL:Kernel/Inductives/IotaRead.lean:102` |
| K27 | `instPisWith as e` | `Positivity:274` |
| K28 | `targetPiDomsWith xs e` | `RecCheck:412` |
| K29 | `Expr.abstractPrefix k c e` | `RecCheck:431` |
| K30 | `Level.subst` | `Level:33` |
| K31 | `combining`, `simplify` | `Level:63, :70` |
| K32 | `leqCore fuel l r diff` / `rest` / `imaxRules` / `byCases` | `Level:87, :96, :117, :128` |
| K33 | `leq l r` | `Level:145` |
| K34 | `isEquiv l r` | `Level:164` |
| K35 | `isEquivList` | `Level:171` |
| K36 | `isNeverZero` | `Level:55` |
| K47 | `nestCtorNf ctx prog hi us ds cv nds cur` | `Positivity:667` |
| K48 | `Expr.phApp? b e n`, `appHole?` | `Positivity:530, :536` |
| K49 | `Expr.replaceApps f b n` | `Positivity:545` |
| K50 | `nestPhs n`, `nestCanonSub`, `nestCanonCrest` | `Positivity:560, :565, :574` |
| K54 | `nestRootCanon`, `Expr.piDomsOcc`, `nestUniformOk` | `Positivity:969, :1000, :1010` |
| K56 | `WScoped d e` | `CL:Verify/Shift.lean:93` |
| K57 | `ProgScoped ctx prog` | `PosDeriv:166` |
| K67 | `targetAbs names lvls holes`, `targetHoles formerTys base` | `RecCheck:68,90` |
| K70 | `ClassGen.major g c d` | `GenRec:120` |
| K71 | `ClassGen.motiveTy g c d` | `GenRec:127` |
| K72 | `ClassGen.ihParts g t tele w d` | `GenRec:134` |
| K73 | `ClassGen.minorTy g c x d` | `GenRec:143` |
| K75 | `classGenRecTy g c` | `GenRec:177` |
| K76 | `classGenRule g recOf rlvls c x` | `GenRec:189` |
| K79 | `classRecOf recCls cvGs t` | `GenRec:539` |
| K80 | `structElimLevel elim large` | `StructParts:45` |
| K83 | `streamNestedOk ty mI rP fire` | `StreamRecs:119` |
| K85 | `recFire p rc` | `Install:39` |
| K86 | `blockFormers`, `blockCapsAt`, `blockIsRec`, `piDomsMentionAny` | `Install:27; BlockInstall:71,102,87` |
| K90 | `structProjBodies`, `structProjBodiesGo`, `structProjPs`, `structProjArgP` | `StructParts:112,105,78,86` |
| K91 | `motiveLevel?`, `iotaFrame` | `IotaEq:35,48` |
| K92 | `Expr.piTele`, `minorsOf pre mot` | `IotaEq:84,90` |
| K93 | `iotaPartsOf cv mI rP i rl` | `IotaEq:103` |
| K95 | `iotaPartsAt cvj cnP mI rP rl` | `IotaRead:74` |

| Label | Field of `RelaxedCertificate` | Source |
| --- | --- | --- |
| C2 | `nested` | `RC:176` |
| C7 | `bounds` | `RC:185–188` |
| C8 | `formerTelescopes` | `RC:190–191` |
| C9 | `recursiveFlag` | `RC:192` |
| C10 | `ctorHeads` | `RC:193–195` |
| C11 | `originalMajors` | `RC:196–199` |
| C12 | `auxRules` | `RC:200–206` |
| C13 | `ruleKeys` | `RC:207` |
| C14 | `formersTyped` | `RC:209–210` |
| C15 | `formersSort` | `RC:211–212` |
| C17 | `opened` | `RC:214–215` |
| C18 | `indices` | `RC:216–219` |
| C19 | `ctors` | `RC:221–222` |
| C20 | `classRead` | `RC:224–226` |
| C21 | `classScopes` | `RC:227–228` |
| C22 | `classCount` | `RC:229` |
| C23 | `classes` | `RC:230–234` |
| C24 | `memberClasses` | `RC:235–236` |
| C28 | `generated` | `RC:247–248` |
| C29 | `nestedClass` | `RC:249` |
| C30 | `largeAllowed` | `RC:250–251` |
| C31 | `agree` | `RC:252` |
| C34 | `minors` | `RC:256` |
| C37 | `streamTyped` | `RC:261–262` |
| C38 | `generatedTypes` | `RC:263–271` |
| C39 | `generatedRules` | `RC:273–284` |
| C40 | `recursorK` | `RC:286–287` |
| C41 | `ruleShapes` | `RC:288–290` |
| C42 | `majorsFire` | `RC:291–293` |
| C43 | `ruleBinders` | `RC:294–295` |
| C44 | `streamTypes` | `RC:296–298` |
| C45 | `streamRules` | `RC:299–302` |
| C46 | `tables` | `RC:304` |
| C47 | `projections` | `RC:305` |
| C48 | `iota` | `RC:306–309` |
| C49 | `publication` | `RC:311` |
