use std::{
    collections::BTreeMap,
    ops::{Add, Sub},
    sync::Arc,
};

use openvm_stark_backend::{
    interaction::{BusIndex, InteractionBuilder, LookupBus, PermutationCheckBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, AirBuilderWithPublicValues, BaseAir};
use p3_field::{Field, PrimeCharacteristicRing, PrimeField32};
use p3_matrix::Matrix;
use rustc_hash::FxHashMap;
use vlean_hash::F;

mod group;
pub use group::Group;
#[cfg(feature = "test-utils")]
pub use group::Label;

/// LogUp buses. The indices of the removed nested-pipeline buses stay unused, so every other
/// bus keeps its index and the AIRs that do not change keep their interactions.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
#[repr(u16)]
pub enum Bus {
    Range,
    /// The Poseidon2 table's permutation bus. No kernel AIR looks it up.
    Permute,
    Compress,
    Expr,
    Level,
    ExprArray,
    LevelArray,
    Slot,
    Get,
    LGet,
    Inst,
    Abs,
    LInst,
    LInstL,
    LInstA,
    Spine,
    Zero,
    Pos,
    Check,
    Infer,
    Red,
    DefEq,
    Leq,
    LevelEqArray,
    ConstType,
    ConstValue,
    Admitted,
    Imported,
    Address,
    ExprHash,
    LevelHash,
    LevelsHash,
    LevelChain,
    AbstractionScope,
    AxiomSet,
    AxiomPrefix,
    AxiomMember,
    AxiomSubset,
    AxiomUnion,
    AxiomSingleton,
    RecChain,
    ImportCore,
    VerifiedImport,
    Power,
    ExportTree,
    ExportCore,
    IndMember,
    Occurs,
    LevelParams,
    LamPrefix,
    BvarApp,
    DirectPrefix,
    DirectBlock,
    CtorName,
    CtorField,
    BlockHash,
    BlockIndex,
    IndArgs = 58,
    IndApp,
    AdmissionSpan,
    Concat,
    Apps,
    ClosePi,
    CloseLam,
    LocalsAfter,
    FamilyType,
    FamilyFields,
    BlockDone,
    Contains,
    FamilyHyps,
    FamilyContext,
    FamilyChain,
    FamilyGroup,
    FamilyGroupChain,
    FamilyTarget,
    FamilyName,
    OpenTele,
    Uniform,
    BlockAxioms,
    Annotation,
    ArrayOccurs,
    RecData,
    RecItem,
    RecK,
    IndData,
    CtorData,
    CtorOf,
    ProjCursor,
    ProjResult,
    EtaFields,
    EtaMajor,
    EtaData,
    LiteralCommit,
    LiteralChunks,
    LiteralValid,
    NatDigit,
    NatAdd,
    NatProduct,
    NatLogic,
    NatShift,
    NatPower,
    NatWords,
    NatBounded,
    NatProductPrefix,
    NatProductInner,
    PiTail = 107,
    LamTail,
    FamilySeal = 122,
    ArrayReverse = 124,
    LInstS = 129,
    LInstLS,
    LInstAS,
    LOffset,
    LMaxS,
    LIMaxS,
    StringScalar = 140,
    StringList,
    StringExpansion,
    OpenExprHash,
    JudgmentImport,
    JudgmentExport,
    BatchMode,
    DeclarationImportOccurrence,
    DeclarationExportOccurrence,
    Range12,
    NamePrefix,
    NameChunks,
    SlotPrivate = 156,
    ExprPrivate,
    PrivateRecItem,
    NestedStageSlot,
    InterfaceAdmission,
    InterfaceCoordinate,
    InterfaceFields,
    InterfaceRule,
    InterfaceRecFold,
    InterfaceExpr,
    InterfaceItem,
    InterfaceFold,
    InterfaceRoot,
    LLt,
    LFlat,
    LNorm,
    LArg,
    LNList,
    LDom,
    LDomN,
    NatOp,
    Stuck,
    NatSafe,
    RecursorRuleCheck,
    DirectRuleCheck,
    PublicSlotName,
    PrivateFamilyUse,
    Shape,
    Normal,
    ParameterPairs,
    FormerPositive,
    ProjectionGuard,
    FieldPrefix,
    IotaCertificate,
    PeelArgs,
    LocalAbsent,
    LocalArrayAbsent,
    LocalsArrayAbsent,
    // Restored nested seal buses at their `1c75dc83` indices, re-keyed (N2 §1.18).
    /// `BlockType(root:D, u:N, np:N, count:N, i:N, ind:C)`: restored `1c75dc83` signature: block address root, universes, parameters, type count, position and member slot (unkeyed, as before).
    BlockType = 106,
    /// `NestedCtorSpec(block:EA, first:N, i:N, offset:N, nctors:N, j:N, chain:D, ax:N)`: restored, re-keyed to `K`: constructor specification fold of member `i` after `j` constructors.
    NestedCtorSpec = 135,
    /// `NestedBlockSpec(block:EA, first:N, i:N, offset:N, chain:D, ax:N)`: restored, re-keyed to `K`: block specification fold after `i` members.
    NestedBlockSpec = 136,
    /// `NestedRoot(block:EA, first:N, chain:D, ax:N)`: restored, re-keyed to `K`: the completed specification chain and block axiom set.
    NestedRoot = 137,
    /// `NestedOuter(block:EA, first:N, ax:N, root:D, q:N, i:N, offset:N, total:N, spec:D)`: restored, re-keyed to `K` plus the seal context (axiom set, address root, seal rank `q`): publication chain over members.
    NestedOuter = 138,
    /// `NestedInner(block:EA, first:N, ax:N, root:D, q:N, i:N, j:N, offset:N, rules:D)`: restored, re-keyed like `NestedOuter`: publication chain over the rules of member `i`.
    NestedInner = 139,
    // Nested public certificate buses (N2 §1). Fields in order; `K = (block, first)`.
    /// `NpInst1(e:E, v:E, d:N, out:E)`: `out = e.instantiate1 v d` (K1, Kernel/ExprOps.lean:28).
    NpInst1 = 194,
    /// `NpInstL(e:E, vs:EA, d:N, out:E)`: `out = e.instantiateList vs d` (K2, Kernel/ExprOps.lean:552).
    NpInstL,
    /// `NpLift(e:E, n:N, c:N, out:E)`: `out = liftLooseBVars n c e` (K3, Kernel/ExprOps.lean:678).
    NpLift,
    /// `NpInstLift(e:E, vs:EA, d:N, out:E)`: `out = instantiateLift e vs d` (K4, Kernel/ExprOps.lean:943).
    NpInstLift,
    /// `NpDrop(e:E, n:N, out:E)`: `out = dropVars n e` (K5, Kernel/ExprOps.lean:1161).
    NpDrop,
    /// `NpAbs1(e:E, i:N, k:N, out:E)`: `out = e.abstract1 i k` (K6, Kernel/ExprOps.lean:740).
    NpAbs1,
    /// `NpAbsPre(n:N, c:N, e:E, out:E)`: `out = Expr.abstractPrefix n c e` (K29, RecCheck.lean:431).
    NpAbsPre,
    /// `NpCloseT(ds:EA, j:N, i:N, body:E, out:E)`: `out = closeTelescope (ds.drop j) (i+j) body` (K7, Positivity.lean:56).
    NpCloseT,
    /// `NpCloseL(ds:EA, j:N, i:N, body:E, out:E)`: `out = closeLams (ds.drop j) (i+j) body` (K8, GenRec.lean:87).
    NpCloseL,
    /// `NpLInst(e:E, us:LA, out:E)`: `out = e.instantiateLevelParams (positional) us` (K22, Kernel/Level.lean:234).
    NpLInst,
    /// `NpRepF(e:E, f:EA, out:E)`: `out = e.replaceFVars f'`, sentinel `bvar 0` for no image (K17, Positivity.lean:482).
    NpRepF,
    /// `NpErase(e:E, out:E)`: `out = e.eraseFVarTys` (K18, RecCheck.lean:134).
    NpErase,
    /// `NpPhApp(e:E, b:N, n:N, ok:N, c:C, us:LA)`: `phApp? b e n = (ok ? some (c, us) : none)`; `c = us = 0` when `ok = 0` (K48).
    NpPhApp,
    /// `NpRepApps(e:E, names:EA, us:LA, b:N, n:N, out:E)`: `out = e.replaceApps (nestCanonSub names us n) b n` (K49, K50).
    NpRepApps,
    /// `NpRepConst(e:E, names:EA, us:LA, holes:EA, out:E)`: `out = targetAbs names us holes e` (K67, RecCheck.lean:68).
    NpRepConst,
    /// `NpOcc(e:E, names:EA, lo:N, hi:N, bit:N)`: `bit = e.nestOcc names lo hi` (K19, Positivity.lean:259).
    NpOcc,
    /// `NpMent(e:E, slots:EA, bit:N)`: `bit = mentionsAny slots e` (NestedPublicLayout.lean:113, K86).
    NpMent,
    /// `NpPiDomMent(e:E, slots:EA, bit:N)`: `bit = piDomainsMention slots e` (NestedPublicLayout.lean:121).
    NpPiDomMent,
    /// `NpPiDomsOcc(e:E, names:EA, lo:N, hi:N, n:N, bit:N)`: `bit = Expr.piDomsOcc names lo hi n e` (K54).
    NpPiDomsOcc,
    /// `NpBOcc(e:E, i:N, bit:N)`: `bit = hasLooseBVar i e` (Kernel/CoreDefs.lean:860).
    NpBOcc,
    /// `NpDepth(e:E, n:N)`: `n = Expr.depth e` (K16).
    NpDepth,
    /// `NpWsc(e:E, d:N)`: `WScoped d e` (K56, Verify/Shift.lean:93).
    NpWsc,
    /// `NpLpLow(x:E, lo:N)`: every level parameter of `x`, annotations included, has raw index `>= lo` (K23 under A2).
    NpLpLow,
    /// `NpLvLow(l:L, lo:N)`: every level parameter of `l` has raw index `>= lo`.
    NpLvLow,
    /// `NpLvLowA(us:LA, lo:N)`: every level parameter of `us` has raw index `>= lo`.
    NpLvLowA,
    /// `NpTake(xs:EA, m:N, p:EA)`: `p = xs.take m`.
    NpTake,
    /// `NpStrip(e:E, n:N, ds:EA, body:E)`: `stripPis n e = some (ds, body)` (K10, Kernel/ExprOps.lean:881).
    NpStrip,
    /// `NpStripL(e:E, n:N, ds:EA, body:E)`: `stripLams n e = some (ds, body)` (Kernel/ExprOps.lean:873).
    NpStripL,
    /// `NpPiAll(e:E, n:N, ds:EA, res:E)`: `e.piBinders = (ds, res)`, `n = |ds|` (K11).
    NpPiAll,
    /// `NpOpen(e:E, n:N, i:N, fvs:EA, body:E)`: `openPisAtFvars n e i = some (fvs, body)` (K9, Kernel/CoreDefs.lean:849).
    NpOpen,
    /// `NpInstPis(as_:EA, e:E, out:E)`: `instPisWith as e = some out` (K27, Positivity.lean:274).
    NpInstPis,
    /// `NpPiDomsWith(xs:EA, e:E, ds:EA, rest:E)`: `targetPiDomsWith xs e = some ds`, `rest` the remainder (K28, RecCheck.lean:412).
    NpPiDomsWith,
    /// `NpBvarSeq(xs:EA, top:N)`: `xs = [bvar (top-1), …, bvar (top-|xs|)]`.
    NpBvarSeq,
    /// `NpLSubst(l:L, us:LA, out:L)`: positional `Level.subst` (K30, Kernel/Level.lean:33).
    NpLSubst,
    /// `NpLSubstA(vs:LA, us:LA, out:LA)`: `NpLSubst` over a level list.
    NpLSubstA,
    /// `ClComb(a:L, b:L, out:L)`: `combining a b = out` (K31, Kernel/Level.lean:63).
    ClComb,
    /// `ClSimp(l:L, out:L)`: `simplify l = out` (Kernel/Level.lean:70).
    ClSimp,
    /// `ClLeq(f:N, l:L, r:L, diff:N, res:N)`: `leqCore f l r diff = res`; `diff` offset by 2^20, `res` an Option Bool code (K32).
    ClLeq,
    /// `ClLeqTop(l:L, r:L, res:N)`: `leq l r = res` (K33).
    ClLeqTop,
    /// `ClEq(l:L, r:L, res:N)`: `isEquiv l r = res` (K34).
    ClEq,
    /// `ClEqL(us:LA, vs:LA, res:N)`: `isEquivList us vs = res` (K35).
    ClEqL,
    /// `ClNever(l:L, bit:N)`: `isNeverZero l = bit` (K36).
    ClNever,
    /// `NpLvlEq(a:E, b:E)`: `Expr.lvlEq a b = true` (K25, IotaRead.lean:102).
    NpLvlEq,
    /// `NpHdr(block:EA, first:N, q:N, nu:N, n_p:N, large:N, k:N, n_recs:N, n_aux:N, n_slots:N, rec_prefix:N, sort:L, is_prop:N, recursive:N)`: the scalar header (N1 A3, D1, D2).
    NpHdr,
    /// `NpHdrA(block:EA, first:N, params:EA, holes:EA, phs:EA, chs:EA, id_lv:LA, sh_lv:LA, rec_lv:LA, elim:L, names:EA, recs:EA)`: the header arrays (N1 A3).
    NpHdrA,
    /// `NpChain(block:EA, first:N, tab:N, parent:N, i:N)`: counted-chain position of witness table `tab` (N1 A3).
    NpChain,
    /// `NpMem(block:EA, first:N, t:N, slot:C, n_idx:N, n_ctors:N, ty:E, ty_r:E)`: member `t`; `ty_r = T*`.
    NpMem,
    /// `NpCtorE(block:EA, first:N, t:N, j:N, slot:C, n_f:N, ty:E, ty_r:E)`: constructor `j` of member `t`.
    NpCtorE,
    /// `NpRecE(block:EA, first:N, r:N, slot:C, n_idx:N, tgt:N, n_rules:N, ty:E, cls:N, gty:E)`: recursor `r`; `cls = w.read.recCls[r]`, `gty = w.gtys[r]`.
    NpRecE,
    /// `NpRuleE(block:EA, first:N, r:N, j:N, ctor:C, nf:N, rhs:E, gen:E)`: rule `j` of recursor `r`; `gen = w.gens[r][j]`.
    NpRuleE,
    /// `NpSlot(block:EA, first:N, s:N, motive:N, ind:C, lvls:LA, ds:EA, cls:N, ctor:C, n_ihs:N)`: `w.read.slots[s]` (unused fields 0).
    NpSlot,
    /// `NpIh(block:EA, first:N, s:N, l:N, field:N, cls:N)`: `ihs[l]` of minor slot `s`.
    NpIh,
    /// `NpCls(block:EA, first:N, c:N, ind:C, lvls:LA, ds:EA, n_pc:N, n_idx:N, member:N, n_ctors:N, former_ty:E)`: `w.classes[c]`; `member` 0 for none, else `t+1`.
    NpCls,
    /// `NpClsCtor(block:EA, first:N, c:N, j:N, slot:C, n_f:N)`: `M.ctors[j]` of class `c`.
    NpClsCtor,
    /// `NpGenCtor(block:EA, first:N, c:N, j:N, slot:C, n_f:N, ty_d:E, ty_n:E, n_kinds:N)`: `w.gen.ctors[c][j]`; `ty_n = w.data[c][j]`.
    NpGenCtor,
    /// `NpKind(block:EA, first:N, c:N, j:N, i:N, code:N, t:N, tele:N)`: `kinds[i]` of generated constructor `j` of class `c`.
    NpKind,
    /// `NpPre(block:EA, first:N, i:N, binder:E)`: `w.gen.pre[i]`.
    NpPre,
    /// `NpTbl(block:EA, first:N, t:N, member:N, struct_c:C, ctor:C, n_fields:N)`: `w.tables[t]`.
    NpTbl,
    /// `NpTblBody(block:EA, first:N, t:N, i:N, body:E)`: `bodies[i]` of table `t`.
    NpTblBody,
    /// `NpAux(block:EA, first:N, a:N, m:C, g_np:N, g_block:EA)`: container member and group of auxiliary `a` (C12).
    NpAux,
    /// `NpViewAny(block:EA, first:N, lvl:N, c:C, arity:N, ty:E)`: `c` resolves in views of level `>= lvl` with that arity and type.
    NpViewAny,
    /// `NpViewInd(block:EA, first:N, lvl:N, c:C, arity:N, ty:E, nparams:N, n_idx:N, all:EA, ctors:EA)`: `indInfo` record (S4).
    NpViewInd,
    /// `NpViewCtor(block:EA, first:N, lvl:N, c:C, arity:N, ty:E, np:N, nf:N, parent:C)`: `ctorInfo` record (S4).
    NpViewCtor,
    /// `NpViewDefn(block:EA, first:N, lvl:N, c:C, arity:N, ty:E, value:E)`: `defnInfo` record (S4).
    NpViewDefn,
    /// `NpFCtor(block:EA, first:N, k:C, arity:N, ty:E, np:N, nf:N)`: `F k = ctorInfo …` in C48's view.
    NpFCtor,
    /// `NpStage(block:EA, first:N, s:N, c:C, fam:N)`: stage fact: `fam = 1` family, `fam = 0` stuck (N1 A4).
    NpStage,
    /// `NpLit(block:EA, first:N, str_:N, slot:C)`: literal slot facts, `str_ = 0` Nat, `1` String (Tier 2).
    NpLit,
    /// `NpKindOf(block:EA, first:N, c:C, code:N)`: slot `c`'s kind column below `first`.
    NpKindOf,
    /// `NpInfer(block:EA, first:N, b:N, h:N, d:N, e:E, ty:E)`: `InferAt source stage(b) ps(b) view(b) d e ty` (J-INF).
    NpInfer,
    /// `NpSpine(block:EA, first:N, b:N, h:N, d:N, ty:E, args:EA, j:N)`: `SpineAt … d ty (args.drop j)` (J-SPINE).
    NpSpine,
    /// `NpHR(h:N, e:E, e2:E)`: `HeadReduction e e2`.
    NpHR,
    /// `NpInert(block:EA, first:N, s:N, ps:N, e:E)`: `RawInert stage(s) ps e`.
    NpInert,
    /// `NpHN(block:EA, first:N, s:N, ps:N, h:N, e:E, nf:E)`: `HeadNormalAt stage ps e nf`.
    NpHN,
    /// `NpRigid(block:EA, first:N, s:N, ps:N, e:E)`: `EncodedRigid stage ps e`.
    NpRigid,
    /// `NpDef(block:EA, first:N, b:N, h:N, n:N, e:E, nf:E)`: `DefinitionPath stage(b) ps(b) view(b) n e nf`.
    NpDef,
    /// `NpNorm(block:EA, first:N, b:N, h:N, e:E, nf:E)`: `NormalAt stage(b) ps(b) view(b) e nf`.
    NpNorm,
    /// `NpNonProof(block:EA, first:N, b:N, e:E)`: `nonProofHead view(b) e = true`.
    NpNonProof,
    /// `NpEndsSort(e:E)`: `endsInSort e = true`.
    NpEndsSort,
    /// `NpCmp(block:EA, first:N, b:N, h:N, fuel:N, d:N, x:E, y:E)`: `CompareDerivation stage ps view fuel d x y` (J-CMP).
    NpCmp,
    /// `NpTele(block:EA, first:N, b:N, h:N, fuel:N, d:N, fvs:EA, a:E, x:E, a2:E, y:E)`: `TelescopeComparison … fuel d fvs a x a2 y`.
    NpTele,
    /// `NpScalar(block:EA, first:N, b:N, h:N, x:E, y:E)`: `ScalarCompare stage ps view x y`.
    NpScalar,
    /// `NpLS(x:E, y:E)`: `LevelShape x y`.
    NpLS,
    /// `NpCmpAt(block:EA, first:N, b:N, d:N, x:E, y:E)`: `CompareAt … d x y`.
    NpCmpAt,
    /// `NpStream(block:EA, first:N, b:N, h:N, d:N, x:E, y:E)`: `StreamCompareAt source … d x y` (J-STREAM).
    NpStream,
    /// `NpLamTele(block:EA, first:N, b:N, h:N, n:N, d:N, fvs:EA, t1:E, x:E, t2:E, y:E)`: `LambdaTeleAt … n d fvs t1 x t2 y`.
    NpLamTele,
    /// `NpWalkField(block:EA, first:N, h:N, n:N, act:EA, p_k:EA, p_h:EA, p_b:EA, dep:N, kb:N, e:E, code:N, nf:E)`: `WalkAt … n (field act prog dep kb e k nf)`.
    NpWalkField,
    /// `NpWalkTele(block:EA, first:N, h:N, n:N, act:EA, p_k:EA, p_h:EA, p_b:EA, base:N, n_f:N, j:N, cur:E, ks:EA, nds:EA, res:E)`: `WalkAt … n (tele act prog base nF j cur ks nds res)`.
    NpWalkTele,
    /// `NpWalkCtors(block:EA, first:N, h:N, n:N, act:EA, p_k:EA, p_h:EA, p_b:EA, hi:N, us:LA, ds:EA, names:EA, holes:EA, cs:EA, from:N)`: `WalkAt … n (ctors act prog hi us ds names holes (cs.drop from))`.
    NpWalkCtors,
    /// `NpWalkFrame(block:EA, first:N, h:N, n:N, act:EA, p_k:EA, p_h:EA, p_b:EA, us:LA, ds:EA, g_n:EA, g_t:EA)`: `WalkAt … n (frame act prog us ds grp)`.
    NpWalkFrame,
    /// `NpNotIn(key:E, act:EA)`: `key` is not an entry of `act` (the walk's `act` non-membership).
    NpNotIn,
    /// `NpSite(block:EA, first:N, fuel:N, depth:N, e:E)`: `literalSite relaxedCtx fuel depth e = true`.
    NpSite,
    /// `NpSitesOk(block:EA, first:N, t:N, j:N)`: the RootSites clause for constructor `j` of member `t`.
    NpSitesOk,
    /// `NpInstLit(block:EA, first:N, hi:N, c:C, us:LA, ds:EA, n_i:N, cty:E)`: `InstLit relaxedCtx hi ⟨c, us, ds⟩ nI cty`.
    NpInstLit,
    /// `NpKeyAt(block:EA, first:N, d:N, c:C, us:LA, ds:EA)`: `KeyAt … d c us ds` (former bundle).
    NpKeyAt,
    /// `NpCtorEntry(block:EA, first:N, container:C, k:C, ok:N, n_pc:N, n_f:N)`: `nestCtorEntry C (find k)` (K39).
    NpCtorEntry,
    /// `NpContainer(block:EA, first:N, container:C, i:N, acc:EA, n_pc:N)`: prefix `i` of K40's `filterMap`.
    NpContainer,
    /// `NpGroupCtors(block:EA, first:N, n_pc:N, names:EA, i:N, acc:EA)`: K43 over `names.drop i`.
    NpGroupCtors,
    /// `NpFrameMates(block:EA, first:N, container:C, i:N, acc:EA)`: K42 over `all.take i`.
    NpFrameMates,
    /// `NpCrest(block:EA, first:N, names:EA, us:LA, ds:EA, holes:EA, cty:E, out:E)`: `nestCrest names us ds holes cty = some out` (K51).
    NpCrest,
    /// `NpImgArr(block:EA, first:N, p_k:EA, p_h:EA, p_b:EA, i:N, arr:EA)`: `arr[j] = nestHoleImg ctx prog j` for `j < i`, sentinel `bvar 0` (K46).
    NpImgArr,
    /// `NpCtorNf(block:EA, first:N, p_k:EA, p_h:EA, p_b:EA, hi:N, us:LA, ds:EA, cv:C, nds:EA, cur:E, rds:EA, rty:E)`: K47.
    NpCtorNf,
    /// `NpUniform(block:EA, first:N, cv:C)`: `nestUniformOk relaxedCtx cv = true` (K54).
    NpUniform,
    /// `NpFields(block:EA, first:N, b:N, is_prop:N, large:N, s:L, n_p:N, fvs:EA, idx:EA, j:N)`: `FieldsAt` over `fvs.drop j`.
    NpFields,
    /// `NpAbsCtor(block:EA, first:N, cv:C, n_f:N, nf:E)`: J-ABS.
    NpAbsCtor,
    /// `NpRootTele(block:EA, first:N, t:N, j:N)`: J-RTELE for constructor `j` of member `t`.
    NpRootTele,
    /// `NpRootWalk(block:EA, first:N, t:N)`: J-ROOT.walk for member `t`.
    NpRootWalk,
    /// `NpRootOk(block:EA, first:N)`: `RootCertAt` (C26).
    NpRootOk,
    /// `NpSeedOk(block:EA, first:N, c:N)`: `SeedCertAt` for class `c`'s seed (C27).
    NpSeedOk,
    /// `NpRow(block:EA, first:N, ctor:C, lvls:LA, ds:EA, ty:E)`: `RelaxedRows e` (RowSelectAt).
    NpRow,
    /// `NpRowCls(block:EA, first:N, ctor:C, lvls:LA, ds:EA, ty:E, c:N)`: conjuncts (a)+(b) of row selection for classes `< c`.
    NpRowCls,
    /// `NpKeyMatch(block:EA, first:N, c:N, us:LA, ds:EA)`: `KeyMatch view p formerTys Ms[c] us ds`.
    NpKeyMatch,
    /// `NpPairs(block:EA, first:N, as_:EA, bs:EA, j:N)`: `PairsLit` over `drop j`.
    NpPairs,
    /// `NpPairLit(block:EA, first:N, a:E, b:E)`: `ParamPairLit`.
    NpPairLit,
    /// `NpAlias(block:EA, first:N, n:C, c:C)`: `AliasPair view N C`.
    NpAlias,
    /// `NpRowRef(block:EA, first:N, c:N, j:N, ty:E)`: `RowRefAt p g rd c x x.tyN e`, `x = gen.ctors[c][j]`.
    NpRowRef,
    /// `NpTeleRel(block:EA, first:N, c:N, j:N, i:N, a:E, b:E)`: `teleRelB (specsOf g x).drop i A B`.
    NpTeleRel,
    /// `NpFieldRel(n:N, k:N, a:E, b:E)`: `fieldRelB n k A B = true`.
    NpFieldRel,
    /// `NpCanonLeaf(d:N, n_f:N, ty:E, i:N, tele:N, bs:EA, l:E)`: `canonLeaf d nF T i tele = some (bs, l)`.
    NpCanonLeaf,
    /// `NpRowMatch(block:EA, first:N, c:N, j:N, ty:E, i:N)`: `RowMatch` over fields `>= i`.
    NpRowMatch,
    /// `NpKeyApart(block:EA, first:N, c:N, us:LA, ds:EA)`: `KeyApartAt … Ms[c] us ds`.
    NpKeyApart,
    /// `NpParamsApart(block:EA, first:N, h:N, d:N, as_:EA, bs:EA, j:N)`: `ParamsApartAt` over `drop j`.
    NpParamsApart,
    /// `NpParamApart(block:EA, first:N, h:N, d:N, a:E, b:E)`: `ParamApartAt`.
    NpParamApart,
    /// `NpApart(block:EA, first:N, h:N, d:N, x:E, y:E)`: `ApartAt` (J-APART).
    NpApart,
    /// `NpApartArgs(block:EA, first:N, h:N, d:N, as_:EA, bs:EA, j:N)`: `ApartArgsAt` over `drop j`.
    NpApartArgs,
    /// `NpApartPair(block:EA, first:N, d:N, x:E, y:E)`: `ApartPairAt`.
    NpApartPair,
    /// `NpApartHeads(block:EA, first:N, d:N, x:E, y:E)`: `ApartHeadsAt`.
    NpApartHeads,
    /// `NpHeadData(block:EA, first:N, d:N, x:E)`: `ApartHeadData`.
    NpHeadData,
    /// `NpDirect(x:E, y:E)`: `DirectApart x y`.
    NpDirect,
    /// `NpApartInert(block:EA, first:N, x:E)`: `ApartInert stage2 x`.
    NpApartInert,
    /// `NpCRSlots(block:EA, first:N, n:N, mp:EA, d:N, e:E, s:N)`: `classReadSlots` returns `slots.drop s` (K61).
    NpCRSlots,
    /// `NpCRMinor(block:EA, first:N, mp:EA, d:N, dom:E, s:N)`: `classReadMinor np mp d dom = some slots[s]`.
    NpCRMinor,
    /// `NpCRIh(block:EA, first:N, mp:EA, d:N, fvs:EA, q:N, s:N, l:N)`: the `ihs` filterMap over `fvs.drop q` gives `NpIh(s, l..)`.
    NpCRIh,
    /// `NpCRead(block:EA, first:N)`: `classRead … = some w.read` (C20).
    NpCRead,
    /// `NpNPc(block:EA, first:N, i:C, n:N)`: `classNPcOf sh fe i = n` (K64).
    NpNPc,
    /// `NpKeyOk(block:EA, first:N, c:N)`: `classKeyOf … = ok (classKeyCanon …)` (C21, K65).
    NpKeyOk,
    /// `NpMajor(block:EA, first:N, c:N)`: `MajorLiteral …` and `pubMajor … = some Ms[c]` (C23a, J-MAJ).
    NpMajor,
    /// `NpPins(block:EA, first:N, c:N)`: `PinsAt … nP Ms[c]` (C23b).
    NpPins,
    /// `NpMemCls(block:EA, first:N, t:N)`: class with `member = t+1` exists, consumed once (C24).
    NpMemCls,
    /// `NpClasses(block:EA, first:N)`: C20–C24 hold.
    NpClasses,
    /// `NpMinorScan(block:EA, first:N, c:N, ctor:C, s:N, hits:N, at:N)`: scan of `rd.slots.take s` has `hits` matches for `(c, ctor)`, the last at `at`.
    NpMinorScan,
    /// `NpMinorSlot(block:EA, first:N, c:N, ctor:C, s:N)`: `classMinorSlot rd c C = ok (s, ihs_s)` (K77).
    NpMinorSlot,
    /// `NpFieldsOf(block:EA, first:N, c:N, j:N, i:N, fvs:EA)`: `classFieldsOf p C ihs i (fvs.drop i) = ok (kinds.drop i)` (K78).
    NpFieldsOf,
    /// `NpCtorGen(block:EA, first:N, c:N, j:N)`: `pubCtorWith … = some gen.ctors[c][j]`.
    NpCtorGen,
    /// `NpFormerTy(block:EA, first:N, c:N)`: `pubFormerTy fe p Ms[c] = some formerTy_c`.
    NpFormerTy,
    /// `NpMajorAt(block:EA, first:N, c:N, d:N, ifs:EA, maj:E)`: `ClassGen.major g c d = some (ifs, maj)` (K70).
    NpMajorAt,
    /// `NpMotiveTy(block:EA, first:N, c:N, d:N, out:E)`: K71.
    NpMotiveTy,
    /// `NpIhParts(block:EA, first:N, t:N, tele:N, w:E, d:N, xs:EA, idx:EA)`: K72.
    NpIhParts,
    /// `NpMinorTy(block:EA, first:N, c:N, j:N, d:N, out:E)`: K73.
    NpMinorTy,
    /// `NpMinorIhs(block:EA, first:N, c:N, j:N, d:N, l:N, acc:EA)`: the IH list of K73 over the first `l` recursive fields.
    NpMinorIhs,
    /// `NpPreOk(block:EA, first:N, s:N)`: `prefixBinders` entry `nP+s` = `NpPre(nP+s)` (K74).
    NpPreOk,
    /// `NpGenRecTy(block:EA, first:N, c:N, t:E)`: `classGenRecTy g c = some t` (K75).
    NpGenRecTy,
    /// `NpRecOf(block:EA, first:N, t:N, name:C)`: `classRecOf recCls cvGs t = some name` (K79).
    NpRecOf,
    /// `NpGenRule(block:EA, first:N, c:N, j:N, rlvls:LA, out:E)`: `classGenRule g recOf rlvls c x_j = some out` (K76).
    NpGenRule,
    /// `NpRuleIhs(block:EA, first:N, c:N, j:N, i:N, acc:EA)`: the IH call list of K76 over fields `< i`.
    NpRuleIhs,
    /// `NpGen(block:EA, first:N)`: `pubGenWithData … = some w.gen` (C28) and C31–C34.
    NpGen,
    /// `NpRecOk(block:EA, first:N, r:N)`: C37, C38, C40, C41, C42, C44 for recursor `r`.
    NpRecOk,
    /// `NpRuleOk(block:EA, first:N, r:N, j:N)`: C39, C43, C45 for rule `j` of recursor `r`.
    NpRuleOk,
    /// `NpRecTy(block:EA, first:N, r:N)`: `RecTypeAt …` (J-RECTY).
    NpRecTy,
    /// `NpRecTyDom(block:EA, first:N, r:N, j:N)`: J-RECTY.6 domains `< j`.
    NpRecTyDom,
    /// `NpRuleAgree(block:EA, first:N, r:N, j:N)`: J-RULE.
    NpRuleAgree,
    /// `NpNestedOk(block:EA, first:N, r:N)`: `streamNestedOk … = true` (K83, C42).
    NpNestedOk,
    /// `NpRecsDone(block:EA, first:N)`: every `NpRecOk` and every `NpRuleOk`.
    NpRecsDone,
    /// `NpFire(block:EA, first:N, r:N, nested:N, lvls:LA, pins:EA)`: `recFire sh rc_r` is `plain` (`nested = 0`) or `nested lvls pins` (K85).
    NpFire,
    /// `NpIotaFrame(block:EA, first:N, r:N, pre:EA, doms:EA, body:E, u:L)`: `iotaFrame cv mI rP = some (pre, doms, body, u)` (K91).
    NpIotaFrame,
    /// `NpMinors(block:EA, first:N, r:N, mot:N, q:N, acc:EA)`: `minorsOf pre mot` below position `q` (K92).
    NpMinors,
    /// `NpPartsOf(block:EA, first:N, r:N, i:N, fd:EA, idx:EA, us:LA, params:EA)`: `iotaPartsOf … = some ⟨fd, idx, us, params⟩` (K93).
    NpPartsOf,
    /// `NpPartsAt(block:EA, first:N, r:N, i:N, fd:EA, idx:EA, us:LA, params:EA)`: `iotaPartsAt … = some …` (K95).
    NpPartsAt,
    /// `NpLvlEqL(block:EA, first:N, as_:EA, bs:EA, j:N)`: `listRel lvlEq` over `drop j`.
    NpLvlEqL,
    /// `NpAnnEq(block:EA, first:N, h:N, s:E, c:E)`: `AnnotationEqAt annotations s c`.
    NpAnnEq,
    /// `NpAnnL(block:EA, first:N, as_:EA, bs:EA, j:N)`: `AnnotationListAt` over `drop j`.
    NpAnnL,
    /// `NpIota(block:EA, first:N, r:N, i:N)`: `RulePartsAt …` for rule `i` of recursor `r` (C48).
    NpIota,
    /// `NpTables(block:EA, first:N, t:N, i:N)`: `blockTables sh (members.drop t)` gives `w.tables.drop i` (K89).
    NpTables,
    /// `NpProjBodies(block:EA, first:N, struct_c:C, vs:EA, k:N, i:N, rest:E, tb:N)`: `structProjBodiesGo T vs k i rest` gives the bodies of table `tb` from `i` (K90).
    NpProjBodies,
    /// `NpProj(block:EA, first:N, tb:N)`: `ProjectionAt before.1 ctorView w.tables[tb]` (C47).
    NpProj,
    /// `NpProjBody(block:EA, first:N, tb:N, i:N)`: the body conjuncts for bodies `< i`.
    NpProjBody,
    /// `NpRes(block:EA, first:N, lvl:N, e:E)`: `ResolvesAt before.1 (view at lvl) e` (J-RES).
    NpRes,
    /// `NpTablesDone(block:EA, first:N)`: C46 and every C47.
    NpTablesDone,
    /// `NpMemOk(block:EA, first:N, t:N)`: C8, C11, C14, C15, C17, C18 for member `t`.
    NpMemOk,
    /// `NpCtorOk(block:EA, first:N, t:N, j:N)`: C10, C19 and the C9 contribution for constructor `j` of member `t`.
    NpCtorOk,
    /// `NpCtorFields(block:EA, first:N, t:N, j:N, k:N)`: J-CTOR.3's `FieldsAt` over fields `< k`.
    NpCtorFields,
    /// `NpRecFlag(block:EA, first:N, t:N, j:N, acc:N)`: OR of `syntacticRecursive` over constructors before `(t, j)` (C9).
    NpRecFlag,
    /// `NpOk(block:EA, first:N, g:N)`: premise group `g` done.
    NpOk,
    /// `NpCertified(block:EA, first:N)`: the RelaxedCertificate holds (P6).
    NpCertified,
    /// `NpStep(block:EA, first:N, tab:N, p0:N, p1:N, i:N, s0:N, s1:N, s2:N)`: generic counted-chain position; `tab = 16 * family + code`, the family's file defines `p*` and `s*`.
    NpStep,
}

impl Bus {
    pub fn index(self) -> BusIndex {
        self as BusIndex
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum Cell {
    Local(usize),
    Next(usize),
    Public(usize),
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct E {
    offset: F,
    terms: Vec<(Cell, F)>,
}

pub fn c(n: u32) -> E {
    E::constant(F::from_u32(n))
}

impl E {
    pub fn constant(offset: F) -> Self {
        Self {
            offset,
            terms: Vec::new(),
        }
    }

    fn normalized(&self) -> Self {
        let mut terms = BTreeMap::<Cell, F>::new();
        for &(cell, coefficient) in &self.terms {
            *terms.entry(cell).or_default() += coefficient;
        }
        Self {
            offset: self.offset,
            terms: terms
                .into_iter()
                .filter(|(_, coefficient)| *coefficient != F::ZERO)
                .collect(),
        }
    }

    fn cell(cell: Cell) -> Self {
        Self {
            offset: F::ZERO,
            terms: vec![(cell, F::ONE)],
        }
    }

    pub fn next(&self) -> Self {
        let mut result = self.clone();
        for (cell, _) in &mut result.terms {
            let Cell::Local(index) = *cell else {
                panic!("expected a local expression")
            };
            *cell = Cell::Next(index);
        }
        result
    }

    pub fn scale(mut self, factor: u32) -> Self {
        let factor = F::from_u32(factor);
        self.offset *= factor;
        for (_, coefficient) in &mut self.terms {
            *coefficient *= factor;
        }
        self
    }

    /// The value of the expression under an assignment of its cells.
    pub fn eval(&self, get_cell: impl Fn(Cell) -> F) -> F {
        self.terms.iter().fold(self.offset, |sum, &(cell, coeff)| {
            sum + coeff * get_cell(cell)
        })
    }

    fn symbolic<AB: AirBuilder<F = F>>(
        &self,
        local: &[AB::Var],
        next: &[AB::Var],
        public: &[AB::Expr],
    ) -> AB::Expr {
        self.terms
            .iter()
            .fold(AB::Expr::from(self.offset), |sum, &(cell, coefficient)| {
                let value = match cell {
                    Cell::Local(i) => local[i].clone().into(),
                    Cell::Next(i) => next[i].clone().into(),
                    Cell::Public(i) => public[i].clone(),
                };
                sum + value * AB::Expr::from(coefficient)
            })
    }
}

impl Add for E {
    type Output = E;
    fn add(mut self, rhs: Self) -> Self {
        self.offset += rhs.offset;
        self.terms.extend(rhs.terms);
        self
    }
}

impl Sub for E {
    type Output = E;
    fn sub(mut self, rhs: Self) -> Self {
        self.offset -= rhs.offset;
        self.terms
            .extend(rhs.terms.into_iter().map(|(atom, coeff)| (atom, -coeff)));
        self
    }
}

pub type D = [E; 8];
pub fn header(tag: u32, scalars: &[E]) -> D {
    let mut out = zeros();
    out[0] = c(tag);
    out[1..1 + scalars.len()].clone_from_slice(scalars);
    out
}

pub fn zeros() -> D {
    std::array::from_fn(|_| c(0))
}

/// How the prover fills a column (`vlean-prove`). The constraints do not read this description.
/// Group construction reads it to tell `valid` and multiplicity columns from the others, to
/// refuse a member with a `NextRow` column, and to build the padding row it checks.
#[derive(Clone, Debug)]
pub enum Column {
    Input(String),
    Record(Bus, E, usize),
    Product(E, E),
    Zero(E),
    Inverse(E),
    Bit(E, u8),
    Low(E),
    High(E),
    Smaller(E, E),
    NextRow(E),
    Compress(Arc<(D, D)>, usize),
    Mult,
}

#[derive(Clone, Copy, Debug)]
pub enum Row {
    Every,
    First,
    Last,
    Transition,
}

#[derive(Clone, Debug)]
struct Constraint {
    row: Row,
    gate: E,
    left: E,
    right: E,
    target: E,
}

#[derive(Clone, Debug)]
struct Interaction {
    bus: Bus,
    message: Vec<E>,
    count: E,
    // Prover metadata. AIR evaluation uses the existing multiplicity constraint.
    provider_gate: Option<E>,
    kind: InteractionKind,
}

#[derive(Clone, Copy, Debug)]
enum InteractionKind {
    Lookup,
    Provider,
    FixedProvider,
}

/// One instance per AIR. Each interaction always occupies its own slot.
#[derive(Clone, Debug)]
pub struct Spec {
    pub name: String,
    pub public: usize,
    columns: Vec<Column>,
    constraints: Vec<Constraint>,
    interactions: Vec<Interaction>,
    pub valid: E,
    // Construction only. The value is the first column of this contiguous payload.
    record_cache: Option<FxHashMap<(Bus, E, E, usize), usize>>,
}

impl Spec {
    pub fn new(name: impl Into<String>, public: usize) -> Self {
        let mut spec = Self {
            name: name.into(),
            public,
            columns: Vec::new(),
            constraints: Vec::new(),
            interactions: Vec::new(),
            valid: c(0),
            record_cache: None,
        };
        spec.valid = spec.input("valid");
        assert_eq!(spec.input_column("valid"), Some(0));
        spec.boolean(c(1), spec.valid.clone());
        spec
    }

    pub fn new_rule(name: &str) -> Self {
        Self {
            record_cache: Some(FxHashMap::default()),
            ..Self::new(name, 0)
        }
    }

    pub fn finish_rule(mut self) -> Self {
        self.record_cache = None;
        self
    }

    fn push(&mut self, column: Column) -> E {
        let cell = E::cell(Cell::Local(self.columns.len()));
        self.columns.push(column);
        cell
    }

    pub fn input_column(&self, name: &str) -> Option<usize> {
        self.columns
            .iter()
            .position(|col| matches!(col, Column::Input(s) if s == name))
    }

    pub fn input(&mut self, name: &str) -> E {
        if let Some(i) = self.input_column(name) {
            return E::cell(Cell::Local(i));
        }
        self.push(Column::Input(name.into()))
    }

    pub fn digest(&mut self, name: &str) -> D {
        std::array::from_fn(|i| self.input(&format!("{name}.{i}")))
    }

    pub fn pv(&self, index: usize) -> E {
        assert!(index < self.public);
        E::cell(Cell::Public(index))
    }

    pub fn polynomial(&mut self, row: Row, gate: E, left: E, right: E, target: E) {
        self.constraints.push(Constraint {
            row,
            gate,
            left,
            right,
            target,
        });
    }

    pub fn eq_at(&mut self, row: Row, gate: E, left: E, right: E) {
        self.polynomial(row, gate, left, c(1), right);
    }

    pub fn eq(&mut self, gate: E, left: E, right: E) {
        self.eq_at(Row::Every, gate, left, right);
    }

    pub fn digest_eq(&mut self, gate: &E, left: &D, right: &D) {
        for (l, r) in left.iter().zip(right) {
            self.eq(gate.clone(), l.clone(), r.clone());
        }
    }

    pub fn boolean(&mut self, gate: E, value: E) {
        self.polynomial(Row::Every, gate, value.clone(), value.clone() - c(1), c(0));
    }

    pub fn flag(&mut self, gate: &E, name: &str) -> E {
        let flag = self.input(name);
        self.boolean(gate.clone(), flag.clone());
        flag
    }

    pub fn and(&mut self, left: E, right: E) -> E {
        let out = self.push(Column::Product(left.clone(), right.clone()));
        self.polynomial(Row::Every, c(1), left, right, out.clone());
        out
    }

    pub fn bit_or(&mut self, left: E, right: E) -> E {
        left.clone() + right.clone() - self.and(left, right)
    }

    pub fn is_zero(&mut self, gate: &E, diff: E) -> E {
        let zero = self.push(Column::Zero(diff.clone()));
        let inverse = self.push(Column::Inverse(diff.clone()));
        self.polynomial(Row::Every, gate.clone(), diff.clone(), zero.clone(), c(0));
        self.polynomial(Row::Every, gate.clone(), diff, inverse, c(1) - zero.clone());
        zero
    }

    pub fn lookup(&mut self, bus: Bus, message: impl IntoIterator<Item = E>, count: E) {
        self.boolean(c(1), count.clone());
        self.interactions.push(Interaction {
            bus,
            message: message.into_iter().collect(),
            count,
            provider_gate: None,
            kind: InteractionKind::Lookup,
        });
    }

    pub fn provide(&mut self, bus: Bus, message: impl IntoIterator<Item = E>, active: E) {
        assert!(
            active
                .terms
                .iter()
                .all(|(cell, _)| matches!(cell, Cell::Local(_))),
            "provider enable flag must be row-local"
        );
        let mult = self.push(Column::Mult);
        self.eq(c(1) - active.clone(), mult.clone(), c(0));
        self.interactions.push(Interaction {
            bus,
            message: message.into_iter().collect(),
            count: mult,
            provider_gate: Some(active),
            kind: InteractionKind::Provider,
        });
    }

    /// Pair each enabled row with exactly one consuming row on a permutation bus.
    pub fn provide_once(&mut self, bus: Bus, message: impl IntoIterator<Item = E>, active: E) {
        self.boolean(c(1), active.clone());
        self.interactions.push(Interaction {
            bus,
            message: message.into_iter().collect(),
            count: active,
            provider_gate: None,
            kind: InteractionKind::FixedProvider,
        });
    }

    pub fn record<const N: usize>(&mut self, bus: Bus, id: E, gate: &E) -> [E; N] {
        if let Some(cache) = &mut self.record_cache {
            // Projection uses store-id uniqueness. Extension adds each restored
            // lookup to the free multiplicity of its existing provider.
            if matches!(
                bus,
                Bus::Expr
                    | Bus::Level
                    | Bus::ExprArray
                    | Bus::LevelArray
                    | Bus::Slot
                    | Bus::AxiomSet
            ) {
                let key = (bus, id.normalized(), gate.clone(), N);
                match cache.entry(key) {
                    std::collections::hash_map::Entry::Occupied(entry) => {
                        return std::array::from_fn(|i| E::cell(Cell::Local(*entry.get() + i)));
                    }
                    std::collections::hash_map::Entry::Vacant(entry) => {
                        entry.insert(self.columns.len());
                    }
                }
            }
        }
        let payload = std::array::from_fn(|i| self.push(Column::Record(bus, id.clone(), i)));
        self.lookup(
            bus,
            std::iter::once(id).chain(payload.iter().cloned()),
            gate.clone(),
        );
        payload
    }

    pub fn bits<const N: usize>(&mut self, gate: &E, value: E) -> [E; N] {
        assert!(N <= 28);
        let bits = std::array::from_fn(|i| {
            let bit = self.push(Column::Bit(value.clone(), i as u8));
            self.boolean(gate.clone(), bit.clone());
            bit
        });
        self.eq(
            gate.clone(),
            value,
            bits.iter()
                .enumerate()
                .fold(c(0), |acc, (i, b)| acc + b.clone().scale(1 << i)),
        );
        bits
    }

    // The two authenticated limbs reconstruct exactly the integers below 2^28.
    pub fn range(&mut self, gate: &E, value: E) {
        let (lo, hi) = self.split(gate, value);
        self.lookup(Bus::Range, [lo], gate.clone());
        self.lookup(Bus::Range12, [hi], gate.clone());
    }

    fn split(&mut self, gate: &E, value: E) -> (E, E) {
        let low = self.push(Column::Low(value.clone()));
        let high = self.push(Column::High(value.clone()));
        self.eq(
            gate.clone(),
            value,
            low.clone() + high.clone().scale(1 << 16),
        );
        (low, high)
    }

    pub fn le(&mut self, gate: &E, left: E, right: E) {
        self.range(gate, right - left);
    }

    pub fn lt(&mut self, gate: &E, left: E, right: E) {
        self.range(gate, right - left - c(1));
    }

    pub fn less_than(&mut self, gate: &E, left: E, right: E) -> E {
        let lt = self.push(Column::Smaller(left.clone(), right.clone()));
        self.boolean(gate.clone(), lt.clone());
        let less = self.and(gate.clone(), lt.clone());
        self.lt(&less, left.clone(), right.clone());
        self.le(&(gate.clone() - less), right, left);
        lt
    }

    pub fn max(&mut self, gate: &E, a: E, b: E, out: E) {
        let largest = self.maximum(gate, a, b);
        self.eq(gate.clone(), out, largest);
    }

    /// For bounded keys select a on ties. The strict branch checks kb - ka - 1.
    pub fn max_by(&mut self, gate: &E, ka: E, kb: E, a: E, b: E, out: E) {
        let choose_a = self.push(Column::Smaller(kb.clone(), ka.clone() + c(1)));
        self.boolean(gate.clone(), choose_a.clone());
        let diff = ka - kb;
        let product = self.and(choose_a.clone(), diff.clone());
        self.range(gate, product.scale(2) - diff - (c(1) - choose_a.clone()));
        self.polynomial(Row::Every, gate.clone(), choose_a, a - b.clone(), out - b);
    }

    /// Integer maximum of two 28-bit operands. Consume the result only under this gate.
    pub fn maximum(&mut self, gate: &E, a: E, b: E) -> E {
        let choose_a = self.push(Column::Smaller(b.clone(), a.clone() + c(1)));
        self.boolean(gate.clone(), choose_a.clone());
        let diff = a - b.clone();
        let product = self.and(choose_a, diff.clone());
        self.range(gate, product.clone().scale(2) - diff);
        b + product
    }

    /// Keep the two-branch encoding for product-step, whose nu + 1 may reach 2^28.
    pub fn product_step_maximum(&mut self, gate: &E, a: E, b: E) -> E {
        let choose_a = self.push(Column::Smaller(b.clone(), a.clone() + c(1)));
        self.boolean(gate.clone(), choose_a.clone());
        let left = self.and(gate.clone(), choose_a);
        self.le(&left, b.clone(), a.clone());
        let right = gate.clone() - left.clone();
        self.le(&right, a.clone(), b.clone());
        a.clone() + self.and(right, b - a)
    }

    pub fn pred(&mut self, gate: &E, value: E) -> E {
        let zero = self.is_zero(gate, value.clone());
        value - (c(1) - zero)
    }

    /// Check ordering of bounded identifiers and restrict valid rows to a prefix.
    pub fn sequence(&mut self, seq: E) {
        let valid = self.valid.clone();
        let has_next = self.next_valid();
        self.range(&valid, seq.clone());
        self.lt(&has_next, seq.clone(), seq.next());
    }

    pub fn next_valid(&mut self) -> E {
        let valid = self.valid.clone();
        let has_next = self.push(Column::NextRow(valid.next()));
        self.eq_at(Row::Transition, c(1), has_next.clone(), valid.next());
        self.eq_at(Row::Last, c(1), has_next.clone(), c(0));
        self.eq(c(1) - valid.clone(), has_next.clone(), c(0));
        has_next
    }

    pub fn pair_sequence(&mut self, id: E, index: E) {
        let valid = self.valid.clone();
        let next = self.push(Column::NextRow(valid.next()));
        self.eq_at(Row::Transition, c(1), next.clone(), valid.next());
        self.eq_at(Row::Last, c(1), next.clone(), c(0));
        self.eq(c(1) - valid.clone(), next.clone(), c(0));
        self.range(&valid, id.clone());
        self.range(&valid, index.clone());
        let equal = self.is_zero(&next, id.clone() - id.next());
        let same = self.and(next.clone(), equal);
        self.lt(&same, index.clone(), index.next());
        self.lt(&(next - same), id.clone(), id.next());
    }

    pub fn digest_key_sequence(&mut self, id: E, name: &D) {
        let valid = self.valid.clone();
        let next = self.push(Column::NextRow(valid.next()));
        self.eq_at(Row::Transition, c(1), next.clone(), valid.next());
        self.eq_at(Row::Last, c(1), next.clone(), c(0));
        self.eq(c(1) - valid.clone(), next.clone(), c(0));
        self.range(&valid, id.clone());
        let equal = self.is_zero(&next, id.clone() - id.next());
        let same = self.and(next.clone(), equal);
        self.lt(&(next - same.clone()), id.clone(), id.next());
        self.digest_lt(&same, name, &name.each_ref().map(E::next));
    }

    pub fn digest_equal(&mut self, gate: &E, left: &D, right: &D) -> E {
        let mut same = gate.clone();
        for (l, r) in left.iter().zip(right) {
            let equal = self.is_zero(&same, l.clone() - r.clone());
            same = self.and(same, equal);
        }
        same
    }

    pub fn compress(&mut self, gate: &E, left: D, right: D) -> D {
        let inputs = Arc::new((left.clone(), right.clone()));
        let out = std::array::from_fn(|i| self.push(Column::Compress(inputs.clone(), i)));
        self.lookup(
            Bus::Compress,
            left.iter().cloned().chain(right).chain(
                out.iter()
                    .zip(&left)
                    .map(|(digest, input)| digest.clone() - input.clone()),
            ),
            gate.clone(),
        );
        out
    }

    pub fn hash_start(&mut self, gate: &E, header: D) -> D {
        if header.iter().all(|limb| limb.terms.is_empty()) {
            return vlean_hash::compress(&vlean_hash::ZERO, &header.map(|limb| limb.offset))
                .map(E::constant);
        }
        self.compress(gate, zeros(), header)
    }

    pub fn tagged(&mut self, gate: &E, tag: u32, scalars: &[E], payload: &[D]) -> D {
        let initial = self.hash_start(gate, header(tag, scalars));
        payload.iter().fold(initial, |state, child| {
            self.compress(gate, state, child.clone())
        })
    }

    /// Canonical 31-bit decomposition of a field element for lexicographic digest order.
    fn canonical_split(&mut self, gate: &E, x: E) -> (E, E) {
        let (lo, hi) = self.split(gate, x);
        self.lookup(Bus::Range, [lo.clone()], gate.clone());
        self.lookup(Bus::Range, [hi.clone()], gate.clone());
        let max_hi = (F::ORDER_U32 - 1) >> 16;
        self.lookup(Bus::Range, [c(max_hi) - hi.clone()], gate.clone());
        let at_top = self.is_zero(gate, hi.clone() - c(max_hi));
        let top = self.and(gate.clone(), at_top);
        self.eq(top, lo.clone(), c(0));
        (lo, hi)
    }

    pub fn digest_lt(&mut self, gate: &E, left: &D, right: &D) {
        let mut searching = gate.clone();
        for (l, r) in left.iter().zip(right) {
            let equal = self.is_zero(&searching, l.clone() - r.clone());
            let different = self.and(searching.clone(), c(1) - equal);
            let (ll, lh) = self.canonical_split(&different, l.clone());
            let (rl, rh) = self.canonical_split(&different, r.clone());
            let eq_hi = self.is_zero(&different, lh.clone() - rh.clone());
            let compare_lo = self.and(different.clone(), eq_hi);
            let compare_hi = different.clone() - compare_lo.clone();
            self.lookup(Bus::Range, [rh - lh - c(1)], compare_hi);
            self.lookup(Bus::Range, [rl - ll - c(1)], compare_lo);
            searching = searching - different;
        }
        self.eq(c(1), searching, c(0));
    }

    pub fn width(&self) -> usize {
        self.columns.len()
    }

    /// The buses this AIR provides on (`true`) or looks up on (`false`), one entry per
    /// interaction. Fixed providers count as providers.
    #[cfg(feature = "test-utils")]
    pub fn bus_roles(&self) -> impl Iterator<Item = (Bus, bool)> + '_ {
        self.interactions
            .iter()
            .map(|i| (i.bus, !matches!(i.kind, InteractionKind::Lookup)))
    }

    /// The column descriptions, in layout order.
    pub fn columns(&self) -> &[Column] {
        &self.columns
    }

    /// The row-local enable flag of provider interaction `k`; `None` for any other interaction.
    pub fn provider_gate(&self, k: usize) -> Option<&E> {
        self.interactions[k].provider_gate.as_ref()
    }
}

#[cfg(feature = "test-utils")]
impl Spec {
    /// A short label for every column, for test reports.
    pub fn column_labels(&self) -> Vec<String> {
        self.columns
            .iter()
            .map(|c| match c {
                Column::Input(n) => format!("in:{n}"),
                Column::Record(bus, _, i) => format!("rec:{bus:?}.{i}"),
                Column::Product(..) => "product".into(),
                Column::Zero(_) => "zero".into(),
                Column::Inverse(_) => "inverse".into(),
                Column::Bit(_, i) => format!("bit{i}"),
                Column::Low(_) => "low".into(),
                Column::High(_) => "high".into(),
                Column::Smaller(..) => "smaller".into(),
                Column::NextRow(_) => "nextrow".into(),
                Column::Compress(_, i) => format!("compress.{i}"),
                Column::Mult => "mult".into(),
            })
            .collect()
    }
}

impl BaseAir<F> for Spec {
    fn width(&self) -> usize {
        self.width()
    }
}

impl BaseAirWithPublicValues<F> for Spec {
    fn num_public_values(&self) -> usize {
        self.public
    }
}

impl PartitionedBaseAir<F> for Spec {}

impl<AB: AirBuilder<F = F> + InteractionBuilder + AirBuilderWithPublicValues> Air<AB> for Spec {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0).unwrap();
        let next = main.row_slice(1).unwrap();
        let public: Vec<_> = builder.public_values().iter().map(|&p| p.into()).collect();
        let eval = |e: &E| e.symbolic::<AB>(&local, &next, &public);
        for constraint in &self.constraints {
            let eq = eval(&constraint.gate)
                * (eval(&constraint.left) * eval(&constraint.right) - eval(&constraint.target));
            match constraint.row {
                Row::Every => builder.assert_zero(eq),
                Row::First => builder.when_first_row().assert_zero(eq),
                Row::Last => builder.when_last_row().assert_zero(eq),
                Row::Transition => builder.when_transition().assert_zero(eq),
            }
        }
        for interaction in &self.interactions {
            let index = interaction.bus.index();
            let bus = LookupBus::new(index);
            let message = interaction.message.iter().map(eval);
            let count = eval(&interaction.count);
            match interaction.kind {
                InteractionKind::Provider => bus.add_key_with_lookups(builder, message, count),
                InteractionKind::Lookup => bus.lookup_key(builder, message, count),
                InteractionKind::FixedProvider => {
                    PermutationCheckBus::new(index).receive(builder, message, count);
                }
            }
        }
    }
}
