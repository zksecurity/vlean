//! The facts of the nested public certificate (N2), one variant per bus of
//! `vlean_circuit::rule::nested_public::contract`, fields in contract order. Ids and naturals are
//! `u64`, digests eight words. Generated from the contract table; do not edit by hand.

use vlean_cert::Id;

/// An eight-word digest field.
pub(crate) type Words = [u32; 8];

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum NpFact {
    /// `BlockType(root:D, u:N, np:N, count:N, i:N, ind:C)`: restored `1c75dc83` signature: block address root, universes, parameters, type count, position and member slot (unkeyed, as before).
    BlockType(Words, u64, u64, u64, u64, Id),
    /// `NestedCtorSpec(block:EA, first:N, i:N, offset:N, nctors:N, j:N, chain:D, ax:N)`: restored, re-keyed to `K`: constructor specification fold of member `i` after `j` constructors.
    NestedCtorSpec(Id, u64, u64, u64, u64, u64, Words, u64),
    /// `NestedBlockSpec(block:EA, first:N, i:N, offset:N, chain:D, ax:N)`: restored, re-keyed to `K`: block specification fold after `i` members.
    NestedBlockSpec(Id, u64, u64, u64, Words, u64),
    /// `NestedRoot(block:EA, first:N, chain:D, ax:N)`: restored, re-keyed to `K`: the completed specification chain and block axiom set.
    NestedRoot(Id, u64, Words, u64),
    /// `NestedOuter(block:EA, first:N, ax:N, root:D, q:N, i:N, offset:N, total:N, spec:D)`: restored, re-keyed to `K` plus the seal context (axiom set, address root, seal rank `q`): publication chain over members.
    NestedOuter(Id, u64, u64, Words, u64, u64, u64, u64, Words),
    /// `NestedInner(block:EA, first:N, ax:N, root:D, q:N, i:N, j:N, offset:N, rules:D)`: restored, re-keyed like `NestedOuter`: publication chain over the rules of member `i`.
    NestedInner(Id, u64, u64, Words, u64, u64, u64, u64, Words),
    /// `NpInst1(e:E, v:E, d:N, out:E)`: `out = e.instantiate1 v d` (K1, Kernel/ExprOps.lean:28).
    NpInst1(Id, Id, u64, Id),
    /// `NpInstL(e:E, vs:EA, d:N, out:E)`: `out = e.instantiateList vs d` (K2, Kernel/ExprOps.lean:552).
    NpInstL(Id, Id, u64, Id),
    /// `NpLift(e:E, n:N, c:N, out:E)`: `out = liftLooseBVars n c e` (K3, Kernel/ExprOps.lean:678).
    NpLift(Id, u64, u64, Id),
    /// `NpInstLift(e:E, vs:EA, d:N, out:E)`: `out = instantiateLift e vs d` (K4, Kernel/ExprOps.lean:943).
    NpInstLift(Id, Id, u64, Id),
    /// `NpDrop(e:E, n:N, out:E)`: `out = dropVars n e` (K5, Kernel/ExprOps.lean:1161).
    NpDrop(Id, u64, Id),
    /// `NpAbs1(e:E, i:N, k:N, out:E)`: `out = e.abstract1 i k` (K6, Kernel/ExprOps.lean:740).
    NpAbs1(Id, u64, u64, Id),
    /// `NpAbsPre(n:N, c:N, e:E, out:E)`: `out = Expr.abstractPrefix n c e` (K29, RecCheck.lean:431).
    NpAbsPre(u64, u64, Id, Id),
    /// `NpCloseT(ds:EA, j:N, i:N, body:E, out:E)`: `out = closeTelescope (ds.drop j) (i+j) body` (K7, Positivity.lean:56).
    NpCloseT(Id, u64, u64, Id, Id),
    /// `NpCloseL(ds:EA, j:N, i:N, body:E, out:E)`: `out = closeLams (ds.drop j) (i+j) body` (K8, GenRec.lean:87).
    NpCloseL(Id, u64, u64, Id, Id),
    /// `NpLInst(e:E, us:LA, out:E)`: `out = e.instantiateLevelParams (positional) us` (K22, Kernel/Level.lean:234).
    NpLInst(Id, Id, Id),
    /// `NpRepF(e:E, f:EA, out:E)`: `out = e.replaceFVars f'`, sentinel `bvar 0` for no image (K17, Positivity.lean:482).
    NpRepF(Id, Id, Id),
    /// `NpErase(e:E, out:E)`: `out = e.eraseFVarTys` (K18, RecCheck.lean:134).
    NpErase(Id, Id),
    /// `NpPhApp(e:E, b:N, n:N, ok:N, c:C, us:LA)`: `phApp? b e n = (ok ? some (c, us) : none)`; `c = us = 0` when `ok = 0` (K48).
    NpPhApp(Id, u64, u64, u64, Id, Id),
    /// `NpRepApps(e:E, names:EA, us:LA, b:N, n:N, out:E)`: `out = e.replaceApps (nestCanonSub names us n) b n` (K49, K50).
    NpRepApps(Id, Id, Id, u64, u64, Id),
    /// `NpRepConst(e:E, names:EA, us:LA, holes:EA, out:E)`: `out = targetAbs names us holes e` (K67, RecCheck.lean:68).
    NpRepConst(Id, Id, Id, Id, Id),
    /// `NpOcc(e:E, names:EA, lo:N, hi:N, bit:N)`: `bit = e.nestOcc names lo hi` (K19, Positivity.lean:259).
    NpOcc(Id, Id, u64, u64, u64),
    /// `NpMent(e:E, slots:EA, bit:N)`: `bit = mentionsAny slots e` (NestedPublicLayout.lean:113, K86).
    NpMent(Id, Id, u64),
    /// `NpPiDomMent(e:E, slots:EA, bit:N)`: `bit = piDomainsMention slots e` (NestedPublicLayout.lean:121).
    NpPiDomMent(Id, Id, u64),
    /// `NpPiDomsOcc(e:E, names:EA, lo:N, hi:N, n:N, bit:N)`: `bit = Expr.piDomsOcc names lo hi n e` (K54).
    NpPiDomsOcc(Id, Id, u64, u64, u64, u64),
    /// `NpBOcc(e:E, i:N, bit:N)`: `bit = hasLooseBVar i e` (Kernel/CoreDefs.lean:860).
    NpBOcc(Id, u64, u64),
    /// `NpDepth(e:E, n:N)`: `n = Expr.depth e` (K16).
    NpDepth(Id, u64),
    /// `NpWsc(e:E, d:N)`: `WScoped d e` (K56, Verify/Shift.lean:93).
    NpWsc(Id, u64),
    /// `NpLpLow(x:E, lo:N)`: every level parameter of `x`, annotations included, has raw index `>= lo` (K23 under A2).
    NpLpLow(Id, u64),
    /// `NpLvLow(l:L, lo:N)`: every level parameter of `l` has raw index `>= lo`.
    NpLvLow(Id, u64),
    /// `NpLvLowA(us:LA, lo:N)`: every level parameter of `us` has raw index `>= lo`.
    NpLvLowA(Id, u64),
    /// `NpTake(xs:EA, m:N, p:EA)`: `p = xs.take m`.
    NpTake(Id, u64, Id),
    /// `NpStrip(e:E, n:N, ds:EA, body:E)`: `stripPis n e = some (ds, body)` (K10, Kernel/ExprOps.lean:881).
    NpStrip(Id, u64, Id, Id),
    /// `NpStripL(e:E, n:N, ds:EA, body:E)`: `stripLams n e = some (ds, body)` (Kernel/ExprOps.lean:873).
    NpStripL(Id, u64, Id, Id),
    /// `NpPiAll(e:E, n:N, ds:EA, res:E)`: `e.piBinders = (ds, res)`, `n = |ds|` (K11).
    NpPiAll(Id, u64, Id, Id),
    /// `NpOpen(e:E, n:N, i:N, fvs:EA, body:E)`: `openPisAtFvars n e i = some (fvs, body)` (K9, Kernel/CoreDefs.lean:849).
    NpOpen(Id, u64, u64, Id, Id),
    /// `NpInstPis(as_:EA, e:E, out:E)`: `instPisWith as e = some out` (K27, Positivity.lean:274).
    NpInstPis(Id, Id, Id),
    /// `NpPiDomsWith(xs:EA, e:E, ds:EA, rest:E)`: `targetPiDomsWith xs e = some ds`, `rest` the remainder (K28, RecCheck.lean:412).
    NpPiDomsWith(Id, Id, Id, Id),
    /// `NpBvarSeq(xs:EA, top:N)`: `xs = [bvar (top-1), …, bvar (top-|xs|)]`.
    NpBvarSeq(Id, u64),
    /// `NpLSubst(l:L, us:LA, out:L)`: positional `Level.subst` (K30, Kernel/Level.lean:33).
    NpLSubst(Id, Id, Id),
    /// `NpLSubstA(vs:LA, us:LA, out:LA)`: `NpLSubst` over a level list.
    NpLSubstA(Id, Id, Id),
    /// `ClComb(a:L, b:L, out:L)`: `combining a b = out` (K31, Kernel/Level.lean:63).
    ClComb(Id, Id, Id),
    /// `ClSimp(l:L, out:L)`: `simplify l = out` (Kernel/Level.lean:70).
    ClSimp(Id, Id),
    /// `ClLeq(f:N, l:L, r:L, diff:N, res:N)`: `leqCore f l r diff = res`; `diff` offset by 2^20, `res` an Option Bool code (K32).
    ClLeq(u64, Id, Id, u64, u64),
    /// `ClLeqTop(l:L, r:L, res:N)`: `leq l r = res` (K33).
    ClLeqTop(Id, Id, u64),
    /// `ClEq(l:L, r:L, res:N)`: `isEquiv l r = res` (K34).
    ClEq(Id, Id, u64),
    /// `ClEqL(us:LA, vs:LA, res:N)`: `isEquivList us vs = res` (K35).
    ClEqL(Id, Id, u64),
    /// `ClNever(l:L, bit:N)`: `isNeverZero l = bit` (K36).
    ClNever(Id, u64),
    /// `NpLvlEq(a:E, b:E)`: `Expr.lvlEq a b = true` (K25, IotaRead.lean:102).
    NpLvlEq(Id, Id),
    /// `NpHdr(block:EA, first:N, q:N, nu:N, n_p:N, large:N, k:N, n_recs:N, n_aux:N, n_slots:N, rec_prefix:N, sort:L, is_prop:N, recursive:N)`: the scalar header (N1 A3, D1, D2).
    NpHdr(
        Id,
        u64,
        u64,
        u64,
        u64,
        u64,
        u64,
        u64,
        u64,
        u64,
        u64,
        Id,
        u64,
        u64,
    ),
    /// `NpHdrA(block:EA, first:N, params:EA, holes:EA, phs:EA, chs:EA, id_lv:LA, sh_lv:LA, rec_lv:LA, elim:L, names:EA, recs:EA)`: the header arrays (N1 A3).
    NpHdrA(Id, u64, Id, Id, Id, Id, Id, Id, Id, Id, Id, Id),
    /// `NpChain(block:EA, first:N, tab:N, parent:N, i:N)`: counted-chain position of witness table `tab` (N1 A3).
    NpChain(Id, u64, u64, u64, u64),
    /// `NpMem(block:EA, first:N, t:N, slot:C, n_idx:N, n_ctors:N, ty:E, ty_r:E)`: member `t`; `ty_r = T*`.
    NpMem(Id, u64, u64, Id, u64, u64, Id, Id),
    /// `NpCtorE(block:EA, first:N, t:N, j:N, slot:C, n_f:N, ty:E, ty_r:E)`: constructor `j` of member `t`.
    NpCtorE(Id, u64, u64, u64, Id, u64, Id, Id),
    /// `NpRecE(block:EA, first:N, r:N, slot:C, n_idx:N, tgt:N, n_rules:N, ty:E, cls:N, gty:E)`: recursor `r`; `cls = w.read.recCls[r]`, `gty = w.gtys[r]`.
    NpRecE(Id, u64, u64, Id, u64, u64, u64, Id, u64, Id),
    /// `NpRuleE(block:EA, first:N, r:N, j:N, ctor:C, nf:N, rhs:E, gen:E)`: rule `j` of recursor `r`; `gen = w.gens[r][j]`.
    NpRuleE(Id, u64, u64, u64, Id, u64, Id, Id),
    /// `NpSlot(block:EA, first:N, s:N, motive:N, ind:C, lvls:LA, ds:EA, cls:N, ctor:C, n_ihs:N)`: `w.read.slots[s]` (unused fields 0).
    NpSlot(Id, u64, u64, u64, Id, Id, Id, u64, Id, u64),
    /// `NpIh(block:EA, first:N, s:N, l:N, field:N, cls:N)`: `ihs[l]` of minor slot `s`.
    NpIh(Id, u64, u64, u64, u64, u64),
    /// `NpCls(block:EA, first:N, c:N, ind:C, lvls:LA, ds:EA, n_pc:N, n_idx:N, member:N, n_ctors:N, former_ty:E)`: `w.classes[c]`; `member` 0 for none, else `t+1`.
    NpCls(Id, u64, u64, Id, Id, Id, u64, u64, u64, u64, Id),
    /// `NpClsCtor(block:EA, first:N, c:N, j:N, slot:C, n_f:N)`: `M.ctors[j]` of class `c`.
    NpClsCtor(Id, u64, u64, u64, Id, u64),
    /// `NpGenCtor(block:EA, first:N, c:N, j:N, slot:C, n_f:N, ty_d:E, ty_n:E, n_kinds:N)`: `w.gen.ctors[c][j]`; `ty_n = w.data[c][j]`.
    NpGenCtor(Id, u64, u64, u64, Id, u64, Id, Id, u64),
    /// `NpKind(block:EA, first:N, c:N, j:N, i:N, code:N, t:N, tele:N)`: `kinds[i]` of generated constructor `j` of class `c`.
    NpKind(Id, u64, u64, u64, u64, u64, u64, u64),
    /// `NpPre(block:EA, first:N, i:N, binder:E)`: `w.gen.pre[i]`.
    NpPre(Id, u64, u64, Id),
    /// `NpTbl(block:EA, first:N, t:N, member:N, struct_c:C, ctor:C, n_fields:N)`: `w.tables[t]`.
    NpTbl(Id, u64, u64, u64, Id, Id, u64),
    /// `NpTblBody(block:EA, first:N, t:N, i:N, body:E)`: `bodies[i]` of table `t`.
    NpTblBody(Id, u64, u64, u64, Id),
    /// `NpAux(block:EA, first:N, a:N, m:C, g_np:N, g_block:EA)`: container member and group of auxiliary `a` (C12).
    NpAux(Id, u64, u64, Id, u64, Id),
    /// `NpViewAny(block:EA, first:N, lvl:N, c:C, arity:N, ty:E)`: `c` resolves in views of level `>= lvl` with that arity and type.
    NpViewAny(Id, u64, u64, Id, u64, Id),
    /// `NpViewInd(block:EA, first:N, lvl:N, c:C, arity:N, ty:E, nparams:N, n_idx:N, all:EA, ctors:EA)`: `indInfo` record (S4).
    NpViewInd(Id, u64, u64, Id, u64, Id, u64, u64, Id, Id),
    /// `NpViewCtor(block:EA, first:N, lvl:N, c:C, arity:N, ty:E, np:N, nf:N, parent:C)`: `ctorInfo` record (S4).
    NpViewCtor(Id, u64, u64, Id, u64, Id, u64, u64, Id),
    /// `NpViewDefn(block:EA, first:N, lvl:N, c:C, arity:N, ty:E, value:E)`: `defnInfo` record (S4).
    NpViewDefn(Id, u64, u64, Id, u64, Id, Id),
    /// `NpFCtor(block:EA, first:N, k:C, arity:N, ty:E, np:N, nf:N)`: `F k = ctorInfo …` in C48's view.
    NpFCtor(Id, u64, Id, u64, Id, u64, u64),
    /// `NpStage(block:EA, first:N, s:N, c:C, fam:N)`: stage fact: `fam = 1` family, `fam = 0` stuck (N1 A4).
    NpStage(Id, u64, u64, Id, u64),
    /// `NpLit(block:EA, first:N, str_:N, slot:C)`: literal slot facts, `str_ = 0` Nat, `1` String (Tier 2).
    NpLit(Id, u64, u64, Id),
    /// `NpKindOf(block:EA, first:N, c:C, code:N)`: slot `c`'s kind column below `first`.
    NpKindOf(Id, u64, Id, u64),
    /// `NpInfer(block:EA, first:N, b:N, h:N, d:N, e:E, ty:E)`: `InferAt source stage(b) ps(b) view(b) d e ty` (J-INF).
    NpInfer(Id, u64, u64, u64, u64, Id, Id),
    /// `NpSpine(block:EA, first:N, b:N, h:N, d:N, ty:E, args:EA, j:N)`: `SpineAt … d ty (args.drop j)` (J-SPINE).
    NpSpine(Id, u64, u64, u64, u64, Id, Id, u64),
    /// `NpHR(h:N, e:E, e2:E)`: `HeadReduction e e2`.
    NpHR(u64, Id, Id),
    /// `NpInert(block:EA, first:N, s:N, ps:N, e:E)`: `RawInert stage(s) ps e`.
    NpInert(Id, u64, u64, u64, Id),
    /// `NpHN(block:EA, first:N, s:N, ps:N, h:N, e:E, nf:E)`: `HeadNormalAt stage ps e nf`.
    NpHN(Id, u64, u64, u64, u64, Id, Id),
    /// `NpRigid(block:EA, first:N, s:N, ps:N, e:E)`: `EncodedRigid stage ps e`.
    NpRigid(Id, u64, u64, u64, Id),
    /// `NpDef(block:EA, first:N, b:N, h:N, n:N, e:E, nf:E)`: `DefinitionPath stage(b) ps(b) view(b) n e nf`.
    NpDef(Id, u64, u64, u64, u64, Id, Id),
    /// `NpNorm(block:EA, first:N, b:N, h:N, e:E, nf:E)`: `NormalAt stage(b) ps(b) view(b) e nf`.
    NpNorm(Id, u64, u64, u64, Id, Id),
    /// `NpNonProof(block:EA, first:N, b:N, e:E)`: `nonProofHead view(b) e = true`.
    NpNonProof(Id, u64, u64, Id),
    /// `NpEndsSort(e:E)`: `endsInSort e = true`.
    NpEndsSort(Id),
    /// `NpCmp(block:EA, first:N, b:N, h:N, fuel:N, d:N, x:E, y:E)`: `CompareDerivation stage ps view fuel d x y` (J-CMP).
    NpCmp(Id, u64, u64, u64, u64, u64, Id, Id),
    /// `NpTele(block:EA, first:N, b:N, h:N, fuel:N, d:N, fvs:EA, a:E, x:E, a2:E, y:E)`: `TelescopeComparison … fuel d fvs a x a2 y`.
    NpTele(Id, u64, u64, u64, u64, u64, Id, Id, Id, Id, Id),
    /// `NpScalar(block:EA, first:N, b:N, h:N, x:E, y:E)`: `ScalarCompare stage ps view x y`.
    NpScalar(Id, u64, u64, u64, Id, Id),
    /// `NpLS(x:E, y:E)`: `LevelShape x y`.
    NpLS(Id, Id),
    /// `NpCmpAt(block:EA, first:N, b:N, d:N, x:E, y:E)`: `CompareAt … d x y`.
    NpCmpAt(Id, u64, u64, u64, Id, Id),
    /// `NpStream(block:EA, first:N, b:N, h:N, d:N, x:E, y:E)`: `StreamCompareAt source … d x y` (J-STREAM).
    NpStream(Id, u64, u64, u64, u64, Id, Id),
    /// `NpLamTele(block:EA, first:N, b:N, h:N, n:N, d:N, fvs:EA, t1:E, x:E, t2:E, y:E)`: `LambdaTeleAt … n d fvs t1 x t2 y`.
    NpLamTele(Id, u64, u64, u64, u64, u64, Id, Id, Id, Id, Id),
    /// `NpWalkField(block:EA, first:N, h:N, n:N, act:EA, p_k:EA, p_h:EA, p_b:EA, dep:N, kb:N, e:E, code:N, nf:E)`: `WalkAt … n (field act prog dep kb e k nf)`.
    NpWalkField(Id, u64, u64, u64, Id, Id, Id, Id, u64, u64, Id, u64, Id),
    /// `NpWalkTele(block:EA, first:N, h:N, n:N, act:EA, p_k:EA, p_h:EA, p_b:EA, base:N, n_f:N, j:N, cur:E, ks:EA, nds:EA, res:E)`: `WalkAt … n (tele act prog base nF j cur ks nds res)`.
    NpWalkTele(
        Id,
        u64,
        u64,
        u64,
        Id,
        Id,
        Id,
        Id,
        u64,
        u64,
        u64,
        Id,
        Id,
        Id,
        Id,
    ),
    /// `NpWalkCtors(block:EA, first:N, h:N, n:N, act:EA, p_k:EA, p_h:EA, p_b:EA, hi:N, us:LA, ds:EA, names:EA, holes:EA, cs:EA, from:N)`: `WalkAt … n (ctors act prog hi us ds names holes (cs.drop from))`.
    NpWalkCtors(
        Id,
        u64,
        u64,
        u64,
        Id,
        Id,
        Id,
        Id,
        u64,
        Id,
        Id,
        Id,
        Id,
        Id,
        u64,
    ),
    /// `NpWalkFrame(block:EA, first:N, h:N, n:N, act:EA, p_k:EA, p_h:EA, p_b:EA, us:LA, ds:EA, g_n:EA, g_t:EA)`: `WalkAt … n (frame act prog us ds grp)`.
    NpWalkFrame(Id, u64, u64, u64, Id, Id, Id, Id, Id, Id, Id, Id),
    /// `NpNotIn(key:E, act:EA)`: `key` is not an entry of `act` (the walk's `act` non-membership).
    NpNotIn(Id, Id),
    /// `NpSite(block:EA, first:N, fuel:N, depth:N, e:E)`: `literalSite relaxedCtx fuel depth e = true`.
    NpSite(Id, u64, u64, u64, Id),
    /// `NpSitesOk(block:EA, first:N, t:N, j:N)`: the RootSites clause for constructor `j` of member `t`.
    NpSitesOk(Id, u64, u64, u64),
    /// `NpInstLit(block:EA, first:N, hi:N, c:C, us:LA, ds:EA, n_i:N, cty:E)`: `InstLit relaxedCtx hi ⟨c, us, ds⟩ nI cty`.
    NpInstLit(Id, u64, u64, Id, Id, Id, u64, Id),
    /// `NpKeyAt(block:EA, first:N, d:N, c:C, us:LA, ds:EA)`: `KeyAt … d c us ds` (former bundle).
    NpKeyAt(Id, u64, u64, Id, Id, Id),
    /// `NpCtorEntry(block:EA, first:N, container:C, k:C, ok:N, n_pc:N, n_f:N)`: `nestCtorEntry C (find k)` (K39).
    NpCtorEntry(Id, u64, Id, Id, u64, u64, u64),
    /// `NpContainer(block:EA, first:N, container:C, i:N, acc:EA, n_pc:N)`: prefix `i` of K40's `filterMap`.
    NpContainer(Id, u64, Id, u64, Id, u64),
    /// `NpGroupCtors(block:EA, first:N, n_pc:N, names:EA, i:N, acc:EA)`: K43 over `names.drop i`.
    NpGroupCtors(Id, u64, u64, Id, u64, Id),
    /// `NpFrameMates(block:EA, first:N, container:C, i:N, acc:EA)`: K42 over `all.take i`.
    NpFrameMates(Id, u64, Id, u64, Id),
    /// `NpCrest(block:EA, first:N, names:EA, us:LA, ds:EA, holes:EA, cty:E, out:E)`: `nestCrest names us ds holes cty = some out` (K51).
    NpCrest(Id, u64, Id, Id, Id, Id, Id, Id),
    /// `NpImgArr(block:EA, first:N, p_k:EA, p_h:EA, p_b:EA, i:N, arr:EA)`: `arr[j] = nestHoleImg ctx prog j` for `j < i`, sentinel `bvar 0` (K46).
    NpImgArr(Id, u64, Id, Id, Id, u64, Id),
    /// `NpCtorNf(block:EA, first:N, p_k:EA, p_h:EA, p_b:EA, hi:N, us:LA, ds:EA, cv:C, nds:EA, cur:E, rds:EA, rty:E)`: K47.
    NpCtorNf(Id, u64, Id, Id, Id, u64, Id, Id, Id, Id, Id, Id, Id),
    /// `NpUniform(block:EA, first:N, cv:C)`: `nestUniformOk relaxedCtx cv = true` (K54).
    NpUniform(Id, u64, Id),
    /// `NpFields(block:EA, first:N, b:N, is_prop:N, large:N, s:L, n_p:N, fvs:EA, idx:EA, j:N)`: `FieldsAt` over `fvs.drop j`.
    NpFields(Id, u64, u64, u64, u64, Id, u64, Id, Id, u64),
    /// `NpAbsCtor(block:EA, first:N, cv:C, n_f:N, nf:E)`: J-ABS.
    NpAbsCtor(Id, u64, Id, u64, Id),
    /// `NpRootTele(block:EA, first:N, t:N, j:N)`: J-RTELE for constructor `j` of member `t`.
    NpRootTele(Id, u64, u64, u64),
    /// `NpRootWalk(block:EA, first:N, t:N)`: J-ROOT.walk for member `t`.
    NpRootWalk(Id, u64, u64),
    /// `NpRootOk(block:EA, first:N)`: `RootCertAt` (C26).
    NpRootOk(Id, u64),
    /// `NpSeedOk(block:EA, first:N, c:N)`: `SeedCertAt` for class `c`'s seed (C27).
    NpSeedOk(Id, u64, u64),
    /// `NpRow(block:EA, first:N, ctor:C, lvls:LA, ds:EA, ty:E)`: `RelaxedRows e` (RowSelectAt).
    NpRow(Id, u64, Id, Id, Id, Id),
    /// `NpRowCls(block:EA, first:N, ctor:C, lvls:LA, ds:EA, ty:E, c:N)`: conjuncts (a)+(b) of row selection for classes `< c`.
    NpRowCls(Id, u64, Id, Id, Id, Id, u64),
    /// `NpKeyMatch(block:EA, first:N, c:N, us:LA, ds:EA)`: `KeyMatch view p formerTys Ms[c] us ds`.
    NpKeyMatch(Id, u64, u64, Id, Id),
    /// `NpPairs(block:EA, first:N, as_:EA, bs:EA, j:N)`: `PairsLit` over `drop j`.
    NpPairs(Id, u64, Id, Id, u64),
    /// `NpPairLit(block:EA, first:N, a:E, b:E)`: `ParamPairLit`.
    NpPairLit(Id, u64, Id, Id),
    /// `NpAlias(block:EA, first:N, n:C, c:C)`: `AliasPair view N C`.
    NpAlias(Id, u64, Id, Id),
    /// `NpRowRef(block:EA, first:N, c:N, j:N, ty:E)`: `RowRefAt p g rd c x x.tyN e`, `x = gen.ctors[c][j]`.
    NpRowRef(Id, u64, u64, u64, Id),
    /// `NpTeleRel(block:EA, first:N, c:N, j:N, i:N, a:E, b:E)`: `teleRelB (specsOf g x).drop i A B`.
    NpTeleRel(Id, u64, u64, u64, u64, Id, Id),
    /// `NpFieldRel(n:N, k:N, a:E, b:E)`: `fieldRelB n k A B = true`.
    NpFieldRel(u64, u64, Id, Id),
    /// `NpCanonLeaf(d:N, n_f:N, ty:E, i:N, tele:N, bs:EA, l:E)`: `canonLeaf d nF T i tele = some (bs, l)`.
    NpCanonLeaf(u64, u64, Id, u64, u64, Id, Id),
    /// `NpRowMatch(block:EA, first:N, c:N, j:N, ty:E, i:N)`: `RowMatch` over fields `>= i`.
    NpRowMatch(Id, u64, u64, u64, Id, u64),
    /// `NpKeyApart(block:EA, first:N, c:N, us:LA, ds:EA)`: `KeyApartAt … Ms[c] us ds`.
    NpKeyApart(Id, u64, u64, Id, Id),
    /// `NpParamsApart(block:EA, first:N, h:N, d:N, as_:EA, bs:EA, j:N)`: `ParamsApartAt` over `drop j`.
    NpParamsApart(Id, u64, u64, u64, Id, Id, u64),
    /// `NpParamApart(block:EA, first:N, h:N, d:N, a:E, b:E)`: `ParamApartAt`.
    NpParamApart(Id, u64, u64, u64, Id, Id),
    /// `NpApart(block:EA, first:N, h:N, d:N, x:E, y:E)`: `ApartAt` (J-APART).
    NpApart(Id, u64, u64, u64, Id, Id),
    /// `NpApartArgs(block:EA, first:N, h:N, d:N, as_:EA, bs:EA, j:N)`: `ApartArgsAt` over `drop j`.
    NpApartArgs(Id, u64, u64, u64, Id, Id, u64),
    /// `NpApartPair(block:EA, first:N, d:N, x:E, y:E)`: `ApartPairAt`.
    NpApartPair(Id, u64, u64, Id, Id),
    /// `NpApartHeads(block:EA, first:N, d:N, x:E, y:E)`: `ApartHeadsAt`.
    NpApartHeads(Id, u64, u64, Id, Id),
    /// `NpHeadData(block:EA, first:N, d:N, x:E)`: `ApartHeadData`.
    NpHeadData(Id, u64, u64, Id),
    /// `NpDirect(x:E, y:E)`: `DirectApart x y`.
    NpDirect(Id, Id),
    /// `NpApartInert(block:EA, first:N, x:E)`: `ApartInert stage2 x`.
    NpApartInert(Id, u64, Id),
    /// `NpCRSlots(block:EA, first:N, n:N, mp:EA, d:N, e:E, s:N)`: `classReadSlots` returns `slots.drop s` (K61).
    NpCRSlots(Id, u64, u64, Id, u64, Id, u64),
    /// `NpCRMinor(block:EA, first:N, mp:EA, d:N, dom:E, s:N)`: `classReadMinor np mp d dom = some slots[s]`.
    NpCRMinor(Id, u64, Id, u64, Id, u64),
    /// `NpCRIh(block:EA, first:N, mp:EA, d:N, fvs:EA, q:N, s:N, l:N)`: the `ihs` filterMap over `fvs.drop q` gives `NpIh(s, l..)`.
    NpCRIh(Id, u64, Id, u64, Id, u64, u64, u64),
    /// `NpCRead(block:EA, first:N)`: `classRead … = some w.read` (C20).
    NpCRead(Id, u64),
    /// `NpNPc(block:EA, first:N, i:C, n:N)`: `classNPcOf sh fe i = n` (K64).
    NpNPc(Id, u64, Id, u64),
    /// `NpKeyOk(block:EA, first:N, c:N)`: `classKeyOf … = ok (classKeyCanon …)` (C21, K65).
    NpKeyOk(Id, u64, u64),
    /// `NpMajor(block:EA, first:N, c:N)`: `MajorLiteral …` and `pubMajor … = some Ms[c]` (C23a, J-MAJ).
    NpMajor(Id, u64, u64),
    /// `NpPins(block:EA, first:N, c:N)`: `PinsAt … nP Ms[c]` (C23b).
    NpPins(Id, u64, u64),
    /// `NpMemCls(block:EA, first:N, t:N)`: class with `member = t+1` exists, consumed once (C24).
    NpMemCls(Id, u64, u64),
    /// `NpClasses(block:EA, first:N)`: C20–C24 hold.
    NpClasses(Id, u64),
    /// `NpMinorScan(block:EA, first:N, c:N, ctor:C, s:N, hits:N, at:N)`: scan of `rd.slots.take s` has `hits` matches for `(c, ctor)`, the last at `at`.
    NpMinorScan(Id, u64, u64, Id, u64, u64, u64),
    /// `NpMinorSlot(block:EA, first:N, c:N, ctor:C, s:N)`: `classMinorSlot rd c C = ok (s, ihs_s)` (K77).
    NpMinorSlot(Id, u64, u64, Id, u64),
    /// `NpFieldsOf(block:EA, first:N, c:N, j:N, i:N, fvs:EA)`: `classFieldsOf p C ihs i (fvs.drop i) = ok (kinds.drop i)` (K78).
    NpFieldsOf(Id, u64, u64, u64, u64, Id),
    /// `NpCtorGen(block:EA, first:N, c:N, j:N)`: `pubCtorWith … = some gen.ctors[c][j]`.
    NpCtorGen(Id, u64, u64, u64),
    /// `NpFormerTy(block:EA, first:N, c:N)`: `pubFormerTy fe p Ms[c] = some formerTy_c`.
    NpFormerTy(Id, u64, u64),
    /// `NpMajorAt(block:EA, first:N, c:N, d:N, ifs:EA, maj:E)`: `ClassGen.major g c d = some (ifs, maj)` (K70).
    NpMajorAt(Id, u64, u64, u64, Id, Id),
    /// `NpMotiveTy(block:EA, first:N, c:N, d:N, out:E)`: K71.
    NpMotiveTy(Id, u64, u64, u64, Id),
    /// `NpIhParts(block:EA, first:N, t:N, tele:N, w:E, d:N, xs:EA, idx:EA)`: K72.
    NpIhParts(Id, u64, u64, u64, Id, u64, Id, Id),
    /// `NpMinorTy(block:EA, first:N, c:N, j:N, d:N, out:E)`: K73.
    NpMinorTy(Id, u64, u64, u64, u64, Id),
    /// `NpMinorIhs(block:EA, first:N, c:N, j:N, d:N, l:N, acc:EA)`: the IH list of K73 over the first `l` recursive fields.
    NpMinorIhs(Id, u64, u64, u64, u64, u64, Id),
    /// `NpPreOk(block:EA, first:N, s:N)`: `prefixBinders` entry `nP+s` = `NpPre(nP+s)` (K74).
    NpPreOk(Id, u64, u64),
    /// `NpGenRecTy(block:EA, first:N, c:N, t:E)`: `classGenRecTy g c = some t` (K75).
    NpGenRecTy(Id, u64, u64, Id),
    /// `NpRecOf(block:EA, first:N, t:N, name:C)`: `classRecOf recCls cvGs t = some name` (K79).
    NpRecOf(Id, u64, u64, Id),
    /// `NpGenRule(block:EA, first:N, c:N, j:N, rlvls:LA, out:E)`: `classGenRule g recOf rlvls c x_j = some out` (K76).
    NpGenRule(Id, u64, u64, u64, Id, Id),
    /// `NpRuleIhs(block:EA, first:N, c:N, j:N, i:N, acc:EA)`: the IH call list of K76 over fields `< i`.
    NpRuleIhs(Id, u64, u64, u64, u64, Id),
    /// `NpGen(block:EA, first:N)`: `pubGenWithData … = some w.gen` (C28) and C31–C34.
    NpGen(Id, u64),
    /// `NpRecOk(block:EA, first:N, r:N)`: C37, C38, C40, C41, C42, C44 for recursor `r`.
    NpRecOk(Id, u64, u64),
    /// `NpRuleOk(block:EA, first:N, r:N, j:N)`: C39, C43, C45 for rule `j` of recursor `r`.
    NpRuleOk(Id, u64, u64, u64),
    /// `NpRecTy(block:EA, first:N, r:N)`: `RecTypeAt …` (J-RECTY).
    NpRecTy(Id, u64, u64),
    /// `NpRecTyDom(block:EA, first:N, r:N, j:N)`: J-RECTY.6 domains `< j`.
    NpRecTyDom(Id, u64, u64, u64),
    /// `NpRuleAgree(block:EA, first:N, r:N, j:N)`: J-RULE.
    NpRuleAgree(Id, u64, u64, u64),
    /// `NpNestedOk(block:EA, first:N, r:N)`: `streamNestedOk … = true` (K83, C42).
    NpNestedOk(Id, u64, u64),
    /// `NpRecsDone(block:EA, first:N)`: every `NpRecOk` and every `NpRuleOk`.
    NpRecsDone(Id, u64),
    /// `NpFire(block:EA, first:N, r:N, nested:N, lvls:LA, pins:EA)`: `recFire sh rc_r` is `plain` (`nested = 0`) or `nested lvls pins` (K85).
    NpFire(Id, u64, u64, u64, Id, Id),
    /// `NpIotaFrame(block:EA, first:N, r:N, pre:EA, doms:EA, body:E, u:L)`: `iotaFrame cv mI rP = some (pre, doms, body, u)` (K91).
    NpIotaFrame(Id, u64, u64, Id, Id, Id, Id),
    /// `NpMinors(block:EA, first:N, r:N, mot:N, q:N, acc:EA)`: `minorsOf pre mot` below position `q` (K92).
    NpMinors(Id, u64, u64, u64, u64, Id),
    /// `NpPartsOf(block:EA, first:N, r:N, i:N, fd:EA, idx:EA, us:LA, params:EA)`: `iotaPartsOf … = some ⟨fd, idx, us, params⟩` (K93).
    NpPartsOf(Id, u64, u64, u64, Id, Id, Id, Id),
    /// `NpPartsAt(block:EA, first:N, r:N, i:N, fd:EA, idx:EA, us:LA, params:EA)`: `iotaPartsAt … = some …` (K95).
    NpPartsAt(Id, u64, u64, u64, Id, Id, Id, Id),
    /// `NpLvlEqL(block:EA, first:N, as_:EA, bs:EA, j:N)`: `listRel lvlEq` over `drop j`.
    NpLvlEqL(Id, u64, Id, Id, u64),
    /// `NpAnnEq(block:EA, first:N, h:N, s:E, c:E)`: `AnnotationEqAt annotations s c`.
    NpAnnEq(Id, u64, u64, Id, Id),
    /// `NpAnnL(block:EA, first:N, as_:EA, bs:EA, j:N)`: `AnnotationListAt` over `drop j`.
    NpAnnL(Id, u64, Id, Id, u64),
    /// `NpIota(block:EA, first:N, r:N, i:N)`: `RulePartsAt …` for rule `i` of recursor `r` (C48).
    NpIota(Id, u64, u64, u64),
    /// `NpTables(block:EA, first:N, t:N, i:N)`: `blockTables sh (members.drop t)` gives `w.tables.drop i` (K89).
    NpTables(Id, u64, u64, u64),
    /// `NpProjBodies(block:EA, first:N, struct_c:C, vs:EA, k:N, i:N, rest:E, tb:N)`: `structProjBodiesGo T vs k i rest` gives the bodies of table `tb` from `i` (K90).
    NpProjBodies(Id, u64, Id, Id, u64, u64, Id, u64),
    /// `NpProj(block:EA, first:N, tb:N)`: `ProjectionAt before.1 ctorView w.tables[tb]` (C47).
    NpProj(Id, u64, u64),
    /// `NpProjBody(block:EA, first:N, tb:N, i:N)`: the body conjuncts for bodies `< i`.
    NpProjBody(Id, u64, u64, u64),
    /// `NpRes(block:EA, first:N, lvl:N, e:E)`: `ResolvesAt before.1 (view at lvl) e` (J-RES).
    NpRes(Id, u64, u64, Id),
    /// `NpTablesDone(block:EA, first:N)`: C46 and every C47.
    NpTablesDone(Id, u64),
    /// `NpMemOk(block:EA, first:N, t:N)`: C8, C11, C14, C15, C17, C18 for member `t`.
    NpMemOk(Id, u64, u64),
    /// `NpCtorOk(block:EA, first:N, t:N, j:N)`: C10, C19 and the C9 contribution for constructor `j` of member `t`.
    NpCtorOk(Id, u64, u64, u64),
    /// `NpCtorFields(block:EA, first:N, t:N, j:N, k:N)`: J-CTOR.3's `FieldsAt` over fields `< k`.
    NpCtorFields(Id, u64, u64, u64, u64),
    /// `NpRecFlag(block:EA, first:N, t:N, j:N, acc:N)`: OR of `syntacticRecursive` over constructors before `(t, j)` (C9).
    NpRecFlag(Id, u64, u64, u64, u64),
    /// `NpOk(block:EA, first:N, g:N)`: premise group `g` done.
    NpOk(Id, u64, u64),
    /// `NpCertified(block:EA, first:N)`: the RelaxedCertificate holds (P6).
    NpCertified(Id, u64),
    /// `NpStep(block:EA, first:N, tab:N, p0:N, p1:N, i:N, s0:N, s1:N, s2:N)`: generic counted-chain position; `tab = 16 * family + code`, the family's file defines `p*` and `s*`.
    NpStep(Id, u64, u64, u64, u64, u64, u64, u64, u64),
}

impl NpFact {
    /// The fact named `bus` with these field values (digests as eight consecutive words), or
    /// `None` for an unknown bus or a wrong arity. Used to state facts by hand in tests.
    pub(crate) fn from_parts(bus: &str, v: &[u64]) -> Option<Self> {
        let w = |i: usize| -> Option<Words> {
            let words = v.get(i..i + 8)?;
            let mut out = [0; 8];
            for (o, x) in out.iter_mut().zip(words) {
                *o = u32::try_from(*x).ok()?;
            }
            Some(out)
        };
        let _ = &w;
        Some(match bus {
            "BlockType" if v.len() == 13 => Self::BlockType(w(0)?, v[8], v[9], v[10], v[11], v[12]),
            "NestedCtorSpec" if v.len() == 15 => {
                Self::NestedCtorSpec(v[0], v[1], v[2], v[3], v[4], v[5], w(6)?, v[14])
            }
            "NestedBlockSpec" if v.len() == 13 => {
                Self::NestedBlockSpec(v[0], v[1], v[2], v[3], w(4)?, v[12])
            }
            "NestedRoot" if v.len() == 11 => Self::NestedRoot(v[0], v[1], w(2)?, v[10]),
            "NestedOuter" if v.len() == 23 => {
                Self::NestedOuter(v[0], v[1], v[2], w(3)?, v[11], v[12], v[13], v[14], w(15)?)
            }
            "NestedInner" if v.len() == 23 => {
                Self::NestedInner(v[0], v[1], v[2], w(3)?, v[11], v[12], v[13], v[14], w(15)?)
            }
            "NpInst1" if v.len() == 4 => Self::NpInst1(v[0], v[1], v[2], v[3]),
            "NpInstL" if v.len() == 4 => Self::NpInstL(v[0], v[1], v[2], v[3]),
            "NpLift" if v.len() == 4 => Self::NpLift(v[0], v[1], v[2], v[3]),
            "NpInstLift" if v.len() == 4 => Self::NpInstLift(v[0], v[1], v[2], v[3]),
            "NpDrop" if v.len() == 3 => Self::NpDrop(v[0], v[1], v[2]),
            "NpAbs1" if v.len() == 4 => Self::NpAbs1(v[0], v[1], v[2], v[3]),
            "NpAbsPre" if v.len() == 4 => Self::NpAbsPre(v[0], v[1], v[2], v[3]),
            "NpCloseT" if v.len() == 5 => Self::NpCloseT(v[0], v[1], v[2], v[3], v[4]),
            "NpCloseL" if v.len() == 5 => Self::NpCloseL(v[0], v[1], v[2], v[3], v[4]),
            "NpLInst" if v.len() == 3 => Self::NpLInst(v[0], v[1], v[2]),
            "NpRepF" if v.len() == 3 => Self::NpRepF(v[0], v[1], v[2]),
            "NpErase" if v.len() == 2 => Self::NpErase(v[0], v[1]),
            "NpPhApp" if v.len() == 6 => Self::NpPhApp(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpRepApps" if v.len() == 6 => Self::NpRepApps(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpRepConst" if v.len() == 5 => Self::NpRepConst(v[0], v[1], v[2], v[3], v[4]),
            "NpOcc" if v.len() == 5 => Self::NpOcc(v[0], v[1], v[2], v[3], v[4]),
            "NpMent" if v.len() == 3 => Self::NpMent(v[0], v[1], v[2]),
            "NpPiDomMent" if v.len() == 3 => Self::NpPiDomMent(v[0], v[1], v[2]),
            "NpPiDomsOcc" if v.len() == 6 => Self::NpPiDomsOcc(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpBOcc" if v.len() == 3 => Self::NpBOcc(v[0], v[1], v[2]),
            "NpDepth" if v.len() == 2 => Self::NpDepth(v[0], v[1]),
            "NpWsc" if v.len() == 2 => Self::NpWsc(v[0], v[1]),
            "NpLpLow" if v.len() == 2 => Self::NpLpLow(v[0], v[1]),
            "NpLvLow" if v.len() == 2 => Self::NpLvLow(v[0], v[1]),
            "NpLvLowA" if v.len() == 2 => Self::NpLvLowA(v[0], v[1]),
            "NpTake" if v.len() == 3 => Self::NpTake(v[0], v[1], v[2]),
            "NpStrip" if v.len() == 4 => Self::NpStrip(v[0], v[1], v[2], v[3]),
            "NpStripL" if v.len() == 4 => Self::NpStripL(v[0], v[1], v[2], v[3]),
            "NpPiAll" if v.len() == 4 => Self::NpPiAll(v[0], v[1], v[2], v[3]),
            "NpOpen" if v.len() == 5 => Self::NpOpen(v[0], v[1], v[2], v[3], v[4]),
            "NpInstPis" if v.len() == 3 => Self::NpInstPis(v[0], v[1], v[2]),
            "NpPiDomsWith" if v.len() == 4 => Self::NpPiDomsWith(v[0], v[1], v[2], v[3]),
            "NpBvarSeq" if v.len() == 2 => Self::NpBvarSeq(v[0], v[1]),
            "NpLSubst" if v.len() == 3 => Self::NpLSubst(v[0], v[1], v[2]),
            "NpLSubstA" if v.len() == 3 => Self::NpLSubstA(v[0], v[1], v[2]),
            "ClComb" if v.len() == 3 => Self::ClComb(v[0], v[1], v[2]),
            "ClSimp" if v.len() == 2 => Self::ClSimp(v[0], v[1]),
            "ClLeq" if v.len() == 5 => Self::ClLeq(v[0], v[1], v[2], v[3], v[4]),
            "ClLeqTop" if v.len() == 3 => Self::ClLeqTop(v[0], v[1], v[2]),
            "ClEq" if v.len() == 3 => Self::ClEq(v[0], v[1], v[2]),
            "ClEqL" if v.len() == 3 => Self::ClEqL(v[0], v[1], v[2]),
            "ClNever" if v.len() == 2 => Self::ClNever(v[0], v[1]),
            "NpLvlEq" if v.len() == 2 => Self::NpLvlEq(v[0], v[1]),
            "NpHdr" if v.len() == 14 => Self::NpHdr(
                v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11], v[12],
                v[13],
            ),
            "NpHdrA" if v.len() == 12 => Self::NpHdrA(
                v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11],
            ),
            "NpChain" if v.len() == 5 => Self::NpChain(v[0], v[1], v[2], v[3], v[4]),
            "NpMem" if v.len() == 8 => Self::NpMem(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]),
            "NpCtorE" if v.len() == 8 => {
                Self::NpCtorE(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7])
            }
            "NpRecE" if v.len() == 10 => {
                Self::NpRecE(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9])
            }
            "NpRuleE" if v.len() == 8 => {
                Self::NpRuleE(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7])
            }
            "NpSlot" if v.len() == 10 => {
                Self::NpSlot(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9])
            }
            "NpIh" if v.len() == 6 => Self::NpIh(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpCls" if v.len() == 11 => Self::NpCls(
                v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10],
            ),
            "NpClsCtor" if v.len() == 6 => Self::NpClsCtor(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpGenCtor" if v.len() == 9 => {
                Self::NpGenCtor(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8])
            }
            "NpKind" if v.len() == 8 => {
                Self::NpKind(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7])
            }
            "NpPre" if v.len() == 4 => Self::NpPre(v[0], v[1], v[2], v[3]),
            "NpTbl" if v.len() == 7 => Self::NpTbl(v[0], v[1], v[2], v[3], v[4], v[5], v[6]),
            "NpTblBody" if v.len() == 5 => Self::NpTblBody(v[0], v[1], v[2], v[3], v[4]),
            "NpAux" if v.len() == 6 => Self::NpAux(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpViewAny" if v.len() == 6 => Self::NpViewAny(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpViewInd" if v.len() == 10 => {
                Self::NpViewInd(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9])
            }
            "NpViewCtor" if v.len() == 9 => {
                Self::NpViewCtor(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8])
            }
            "NpViewDefn" if v.len() == 7 => {
                Self::NpViewDefn(v[0], v[1], v[2], v[3], v[4], v[5], v[6])
            }
            "NpFCtor" if v.len() == 7 => Self::NpFCtor(v[0], v[1], v[2], v[3], v[4], v[5], v[6]),
            "NpStage" if v.len() == 5 => Self::NpStage(v[0], v[1], v[2], v[3], v[4]),
            "NpLit" if v.len() == 4 => Self::NpLit(v[0], v[1], v[2], v[3]),
            "NpKindOf" if v.len() == 4 => Self::NpKindOf(v[0], v[1], v[2], v[3]),
            "NpInfer" if v.len() == 7 => Self::NpInfer(v[0], v[1], v[2], v[3], v[4], v[5], v[6]),
            "NpSpine" if v.len() == 8 => {
                Self::NpSpine(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7])
            }
            "NpHR" if v.len() == 3 => Self::NpHR(v[0], v[1], v[2]),
            "NpInert" if v.len() == 5 => Self::NpInert(v[0], v[1], v[2], v[3], v[4]),
            "NpHN" if v.len() == 7 => Self::NpHN(v[0], v[1], v[2], v[3], v[4], v[5], v[6]),
            "NpRigid" if v.len() == 5 => Self::NpRigid(v[0], v[1], v[2], v[3], v[4]),
            "NpDef" if v.len() == 7 => Self::NpDef(v[0], v[1], v[2], v[3], v[4], v[5], v[6]),
            "NpNorm" if v.len() == 6 => Self::NpNorm(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpNonProof" if v.len() == 4 => Self::NpNonProof(v[0], v[1], v[2], v[3]),
            "NpEndsSort" if v.len() == 1 => Self::NpEndsSort(v[0]),
            "NpCmp" if v.len() == 8 => Self::NpCmp(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]),
            "NpTele" if v.len() == 11 => Self::NpTele(
                v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10],
            ),
            "NpScalar" if v.len() == 6 => Self::NpScalar(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpLS" if v.len() == 2 => Self::NpLS(v[0], v[1]),
            "NpCmpAt" if v.len() == 6 => Self::NpCmpAt(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpStream" if v.len() == 7 => Self::NpStream(v[0], v[1], v[2], v[3], v[4], v[5], v[6]),
            "NpLamTele" if v.len() == 11 => Self::NpLamTele(
                v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10],
            ),
            "NpWalkField" if v.len() == 13 => Self::NpWalkField(
                v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11], v[12],
            ),
            "NpWalkTele" if v.len() == 15 => Self::NpWalkTele(
                v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11], v[12],
                v[13], v[14],
            ),
            "NpWalkCtors" if v.len() == 15 => Self::NpWalkCtors(
                v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11], v[12],
                v[13], v[14],
            ),
            "NpWalkFrame" if v.len() == 12 => Self::NpWalkFrame(
                v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11],
            ),
            "NpNotIn" if v.len() == 2 => Self::NpNotIn(v[0], v[1]),
            "NpSite" if v.len() == 5 => Self::NpSite(v[0], v[1], v[2], v[3], v[4]),
            "NpSitesOk" if v.len() == 4 => Self::NpSitesOk(v[0], v[1], v[2], v[3]),
            "NpInstLit" if v.len() == 8 => {
                Self::NpInstLit(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7])
            }
            "NpKeyAt" if v.len() == 6 => Self::NpKeyAt(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpCtorEntry" if v.len() == 7 => {
                Self::NpCtorEntry(v[0], v[1], v[2], v[3], v[4], v[5], v[6])
            }
            "NpContainer" if v.len() == 6 => Self::NpContainer(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpGroupCtors" if v.len() == 6 => {
                Self::NpGroupCtors(v[0], v[1], v[2], v[3], v[4], v[5])
            }
            "NpFrameMates" if v.len() == 5 => Self::NpFrameMates(v[0], v[1], v[2], v[3], v[4]),
            "NpCrest" if v.len() == 8 => {
                Self::NpCrest(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7])
            }
            "NpImgArr" if v.len() == 7 => Self::NpImgArr(v[0], v[1], v[2], v[3], v[4], v[5], v[6]),
            "NpCtorNf" if v.len() == 13 => Self::NpCtorNf(
                v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11], v[12],
            ),
            "NpUniform" if v.len() == 3 => Self::NpUniform(v[0], v[1], v[2]),
            "NpFields" if v.len() == 10 => {
                Self::NpFields(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9])
            }
            "NpAbsCtor" if v.len() == 5 => Self::NpAbsCtor(v[0], v[1], v[2], v[3], v[4]),
            "NpRootTele" if v.len() == 4 => Self::NpRootTele(v[0], v[1], v[2], v[3]),
            "NpRootWalk" if v.len() == 3 => Self::NpRootWalk(v[0], v[1], v[2]),
            "NpRootOk" if v.len() == 2 => Self::NpRootOk(v[0], v[1]),
            "NpSeedOk" if v.len() == 3 => Self::NpSeedOk(v[0], v[1], v[2]),
            "NpRow" if v.len() == 6 => Self::NpRow(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpRowCls" if v.len() == 7 => Self::NpRowCls(v[0], v[1], v[2], v[3], v[4], v[5], v[6]),
            "NpKeyMatch" if v.len() == 5 => Self::NpKeyMatch(v[0], v[1], v[2], v[3], v[4]),
            "NpPairs" if v.len() == 5 => Self::NpPairs(v[0], v[1], v[2], v[3], v[4]),
            "NpPairLit" if v.len() == 4 => Self::NpPairLit(v[0], v[1], v[2], v[3]),
            "NpAlias" if v.len() == 4 => Self::NpAlias(v[0], v[1], v[2], v[3]),
            "NpRowRef" if v.len() == 5 => Self::NpRowRef(v[0], v[1], v[2], v[3], v[4]),
            "NpTeleRel" if v.len() == 7 => {
                Self::NpTeleRel(v[0], v[1], v[2], v[3], v[4], v[5], v[6])
            }
            "NpFieldRel" if v.len() == 4 => Self::NpFieldRel(v[0], v[1], v[2], v[3]),
            "NpCanonLeaf" if v.len() == 7 => {
                Self::NpCanonLeaf(v[0], v[1], v[2], v[3], v[4], v[5], v[6])
            }
            "NpRowMatch" if v.len() == 6 => Self::NpRowMatch(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpKeyApart" if v.len() == 5 => Self::NpKeyApart(v[0], v[1], v[2], v[3], v[4]),
            "NpParamsApart" if v.len() == 7 => {
                Self::NpParamsApart(v[0], v[1], v[2], v[3], v[4], v[5], v[6])
            }
            "NpParamApart" if v.len() == 6 => {
                Self::NpParamApart(v[0], v[1], v[2], v[3], v[4], v[5])
            }
            "NpApart" if v.len() == 6 => Self::NpApart(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpApartArgs" if v.len() == 7 => {
                Self::NpApartArgs(v[0], v[1], v[2], v[3], v[4], v[5], v[6])
            }
            "NpApartPair" if v.len() == 5 => Self::NpApartPair(v[0], v[1], v[2], v[3], v[4]),
            "NpApartHeads" if v.len() == 5 => Self::NpApartHeads(v[0], v[1], v[2], v[3], v[4]),
            "NpHeadData" if v.len() == 4 => Self::NpHeadData(v[0], v[1], v[2], v[3]),
            "NpDirect" if v.len() == 2 => Self::NpDirect(v[0], v[1]),
            "NpApartInert" if v.len() == 3 => Self::NpApartInert(v[0], v[1], v[2]),
            "NpCRSlots" if v.len() == 7 => {
                Self::NpCRSlots(v[0], v[1], v[2], v[3], v[4], v[5], v[6])
            }
            "NpCRMinor" if v.len() == 6 => Self::NpCRMinor(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpCRIh" if v.len() == 8 => {
                Self::NpCRIh(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7])
            }
            "NpCRead" if v.len() == 2 => Self::NpCRead(v[0], v[1]),
            "NpNPc" if v.len() == 4 => Self::NpNPc(v[0], v[1], v[2], v[3]),
            "NpKeyOk" if v.len() == 3 => Self::NpKeyOk(v[0], v[1], v[2]),
            "NpMajor" if v.len() == 3 => Self::NpMajor(v[0], v[1], v[2]),
            "NpPins" if v.len() == 3 => Self::NpPins(v[0], v[1], v[2]),
            "NpMemCls" if v.len() == 3 => Self::NpMemCls(v[0], v[1], v[2]),
            "NpClasses" if v.len() == 2 => Self::NpClasses(v[0], v[1]),
            "NpMinorScan" if v.len() == 7 => {
                Self::NpMinorScan(v[0], v[1], v[2], v[3], v[4], v[5], v[6])
            }
            "NpMinorSlot" if v.len() == 5 => Self::NpMinorSlot(v[0], v[1], v[2], v[3], v[4]),
            "NpFieldsOf" if v.len() == 6 => Self::NpFieldsOf(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpCtorGen" if v.len() == 4 => Self::NpCtorGen(v[0], v[1], v[2], v[3]),
            "NpFormerTy" if v.len() == 3 => Self::NpFormerTy(v[0], v[1], v[2]),
            "NpMajorAt" if v.len() == 6 => Self::NpMajorAt(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpMotiveTy" if v.len() == 5 => Self::NpMotiveTy(v[0], v[1], v[2], v[3], v[4]),
            "NpIhParts" if v.len() == 8 => {
                Self::NpIhParts(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7])
            }
            "NpMinorTy" if v.len() == 6 => Self::NpMinorTy(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpMinorIhs" if v.len() == 7 => {
                Self::NpMinorIhs(v[0], v[1], v[2], v[3], v[4], v[5], v[6])
            }
            "NpPreOk" if v.len() == 3 => Self::NpPreOk(v[0], v[1], v[2]),
            "NpGenRecTy" if v.len() == 4 => Self::NpGenRecTy(v[0], v[1], v[2], v[3]),
            "NpRecOf" if v.len() == 4 => Self::NpRecOf(v[0], v[1], v[2], v[3]),
            "NpGenRule" if v.len() == 6 => Self::NpGenRule(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpRuleIhs" if v.len() == 6 => Self::NpRuleIhs(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpGen" if v.len() == 2 => Self::NpGen(v[0], v[1]),
            "NpRecOk" if v.len() == 3 => Self::NpRecOk(v[0], v[1], v[2]),
            "NpRuleOk" if v.len() == 4 => Self::NpRuleOk(v[0], v[1], v[2], v[3]),
            "NpRecTy" if v.len() == 3 => Self::NpRecTy(v[0], v[1], v[2]),
            "NpRecTyDom" if v.len() == 4 => Self::NpRecTyDom(v[0], v[1], v[2], v[3]),
            "NpRuleAgree" if v.len() == 4 => Self::NpRuleAgree(v[0], v[1], v[2], v[3]),
            "NpNestedOk" if v.len() == 3 => Self::NpNestedOk(v[0], v[1], v[2]),
            "NpRecsDone" if v.len() == 2 => Self::NpRecsDone(v[0], v[1]),
            "NpFire" if v.len() == 6 => Self::NpFire(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpIotaFrame" if v.len() == 7 => {
                Self::NpIotaFrame(v[0], v[1], v[2], v[3], v[4], v[5], v[6])
            }
            "NpMinors" if v.len() == 6 => Self::NpMinors(v[0], v[1], v[2], v[3], v[4], v[5]),
            "NpPartsOf" if v.len() == 8 => {
                Self::NpPartsOf(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7])
            }
            "NpPartsAt" if v.len() == 8 => {
                Self::NpPartsAt(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7])
            }
            "NpLvlEqL" if v.len() == 5 => Self::NpLvlEqL(v[0], v[1], v[2], v[3], v[4]),
            "NpAnnEq" if v.len() == 5 => Self::NpAnnEq(v[0], v[1], v[2], v[3], v[4]),
            "NpAnnL" if v.len() == 5 => Self::NpAnnL(v[0], v[1], v[2], v[3], v[4]),
            "NpIota" if v.len() == 4 => Self::NpIota(v[0], v[1], v[2], v[3]),
            "NpTables" if v.len() == 4 => Self::NpTables(v[0], v[1], v[2], v[3]),
            "NpProjBodies" if v.len() == 8 => {
                Self::NpProjBodies(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7])
            }
            "NpProj" if v.len() == 3 => Self::NpProj(v[0], v[1], v[2]),
            "NpProjBody" if v.len() == 4 => Self::NpProjBody(v[0], v[1], v[2], v[3]),
            "NpRes" if v.len() == 4 => Self::NpRes(v[0], v[1], v[2], v[3]),
            "NpTablesDone" if v.len() == 2 => Self::NpTablesDone(v[0], v[1]),
            "NpMemOk" if v.len() == 3 => Self::NpMemOk(v[0], v[1], v[2]),
            "NpCtorOk" if v.len() == 4 => Self::NpCtorOk(v[0], v[1], v[2], v[3]),
            "NpCtorFields" if v.len() == 5 => Self::NpCtorFields(v[0], v[1], v[2], v[3], v[4]),
            "NpRecFlag" if v.len() == 5 => Self::NpRecFlag(v[0], v[1], v[2], v[3], v[4]),
            "NpOk" if v.len() == 3 => Self::NpOk(v[0], v[1], v[2]),
            "NpCertified" if v.len() == 2 => Self::NpCertified(v[0], v[1]),
            "NpStep" if v.len() == 9 => {
                Self::NpStep(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8])
            }
            _ => return None,
        })
    }
}
