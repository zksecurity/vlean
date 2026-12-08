import Proof.Families.NestedConvertedGenRec
import Proof.Families.NestedWalkedTypedBlock

/-!
# The nested block with generated recursors that differ from the stream's

`NestedWalkedTypedBlock` certifies a block whose generated recursor types and right-hand sides EQUAL
the stream's. Here they may differ.

* `GenCertConverted`: the public generator over walked data (`pubGenWithData`), the guards, the classes,
  the slots and counts as before; the stream's constants are positively typed; the generated types
  `gtys` and right-hand sides `gensL` are computed (`classGenRecTy`, `classGenRule`), each generated
  constant with its own guards and a typing, a positive conversion `convB` from the stream's type, and
  the generated rules typed at the rule-less recursors' environment holding the generated constants.
  No equal-output field.
* `StreamCertConverted`: the K flags and `RecConv` for every record against its generated recursor,
  at the actual stream environment `consBlockRecsT` (the generated recursors WITH rules).
* `BlockCertConverted`: the first pass (`PassCertWalkedTyped`), the index sorts, those, the projection
  tables and the iota readings.
* `checkDecl_of_converted_prefixWF`: the actual declaration check accepts, from the finite
  certificate, the read, the recursor records' pins and the well-formedness of the prefix.
`TypingRun`, `NormalizationRun` and the two `CmpSound`s are proof-side parameters.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedConvertedBlock
open ConLeche VLean.FamilySoundness.NestedInferredStages VLean.FamilySoundness.NestedRelaxedInference
  VLean.FamilySoundness.NestedTypedWalk VLean.FamilySoundness.NestedTypedKeys
  VLean.FamilySoundness.NestedTypedPass VLean.FamilySoundness.NestedTypedGenRec
  VLean.FamilySoundness.NestedTypedBlock
  VLean.FamilySoundness.NestedWalkedTypedGenRec VLean.FamilySoundness.NestedWalkedGenerator
  VLean.FamilySoundness.NestedWalkedGenRec VLean.FamilySoundness.NestedWalkedTypedBlock
  VLean.FamilySoundness.NestedConvertedGenRec VLean.FamilySoundness.NestedConvertedStream
  VLean.FamilySoundness.NestedBinderComparison
  VLean.FamilySoundness.NestedLiteralInference VLean.FamilySoundness.NestedLiteralFormers
  VLean.FamilySoundness.NestedLiteralCtors VLean.FamilySoundness.NestedLiteralMajors
  VLean.FamilySoundness.NestedLiteralStream VLean.FamilySoundness.NestedLiteralPass
  VLean.FamilySoundness.NestedLiteralFinish VLean.FamilySoundness.NestedLiteralGenRec
  VLean.FamilySoundness.NestedLiteralMatching VLean.FamilySoundness.NestedPublicRows
  VLean.FamilySoundness.NestedPublicGenerator VLean.FamilySoundness.NestedActualGenerator
  VLean.FamilySoundness.NestedLiteralBlock VLean.FamilySoundness.NestedUnarySelection
  VLean.FamilySoundness.NestedSelectedGenRec VLean.FamilySoundness.NestedSelectedBlock
  VLean.Families.NestedTypedRoot VLean.Families.NestedTypedSeeds VLean.Families.NestedLiteralWalkRows
  VLean.Families.NestedLiteralRoot VLean.Families.NestedLiteralSeeds VLean.FamilySoundness.NestedLiteralOwn
  VLean.FamilySoundness.NestedSelectedOwn VLean.Families.NestedOwnRows ConLeche.Model


variable {data : List (List ConLeche.Expr)}

/-! ## The generated family, as a function of the classes -/

/-- The generated constants over a list of records. -/
def convGsL (L : List RecShape) (gtys : List ConLeche.Expr) : List ConstantVal :=
  (L.zip gtys).map fun q => { q.1.cvR with type := q.2 }

/-- **The generated family** at a class function: the generated constants, their classes, their rules. -/
def convOut (p : BlockShape) (cls : Nat → TargetMajor) (gtys : List ConLeche.Expr) (cs : List Nat)
    (gensL : List (List ConLeche.Expr)) : List (ConstantVal × TargetMajor × List ConLeche.Expr) :=
  (((convGs p gtys).zip cs).zip gensL).map fun q => (q.1.1, cls q.1.2, q.2)

theorem pairs_convOut {R : RecShape → (ConstantVal × TargetMajor × List ConLeche.Expr) → Prop}
    (cls : Nat → TargetMajor) :
    ∀ (L : List RecShape) (T : List ConLeche.Expr) (C : List Nat) (D : List (List ConLeche.Expr)),
      L.length = T.length → L.length = C.length → L.length = D.length →
      (∀ (r : Nat) rc t c gens, L[r]? = some rc → T[r]? = some t → C[r]? = some c → D[r]? = some gens →
        R rc ({ rc.cvR with type := t }, cls c, gens)) →
      Pairs R L ((((convGsL L T).zip C).zip D).map fun q => (q.1.1, cls q.1.2, q.2))
  | [], [], [], [], _, _, _, _ => .nil
  | rc :: L, t :: T, c :: C, gens :: D, h1, h2, h3, h => by
    have tail := pairs_convOut (R := R) cls L T C D (by simpa using h1) (by simpa using h2)
      (by simpa using h3) (fun r rc' t' c' g' a b c'' d => h (r + 1) rc' t' c' g' (by simpa using a)
        (by simpa using b) (by simpa using c'') (by simpa using d))
    exact .cons (h 0 rc t c gens rfl rfl rfl rfl) tail
  | [], [], [], _ :: _, _, _, h3, _ => by simp at h3
  | [], [], _ :: _, _, _, h2, _, _ => by simp at h2
  | [], _ :: _, _, _, h1, _, _, _ => by simp at h1
  | _ :: _, [], _, _, h1, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, h2, _, _ => by simp at h2
  | _ :: _, _ :: _, _ :: _, [], _, _, h3, _ => by simp at h3

/-- The recorded rows of a generated family's classes replaced. -/
def withNfs (X : TargetMajor → List NestCtorNf) (q : ConstantVal × TargetMajor × List ConLeche.Expr) :
    ConstantVal × TargetMajor × List ConLeche.Expr :=
  (q.1, { q.2.1 with nfs := X q.2.1 }, q.2.2)

/-- The rows a class selects, as a function of the class. -/
noncomputable def rowsOf (env : Env) (p : BlockShape) (ft : List ConLeche.Expr) (tbl : List NestCtorNf)
    (M : TargetMajor) : List NestCtorNf := keyRows env p ft M tbl

/-- Replacing the recorded rows of the classes changes neither the installed recursors... -/
theorem consBlockRecsT_nfs (p : BlockShape) (X : TargetMajor → List NestCtorNf) :
    ∀ (m : Nat) (L : List (ConstantVal × TargetMajor × List ConLeche.Expr)) (env : Env),
      consBlockRecsT p m (L.map (withNfs X)) env =
        consBlockRecsT p m L env
  | _, [], _ => rfl
  | m, q :: L, env => by
    simp only [List.map_cons, consBlockRecsT, withNfs]
    exact consBlockRecsT_nfs p X (m + 1) L _

/-- ...nor the stream's comparison with them. -/
theorem recConvPairs_nfs {Ty : Typing} {cmp : Cmp} {fe : FEnv} (X : TargetMajor → List NestCtorNf) :
    ∀ {L : List RecShape} {out : List (ConstantVal × TargetMajor × List ConLeche.Expr)},
      Pairs (RecConv Ty cmp fe) L out →
      Pairs (RecConv Ty cmp fe) L (out.map (withNfs X))
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons ⟨h.type, h.shape, h.major, h.rules⟩ (recConvPairs_nfs X t)

theorem convOut_selected (env : Env) (p : BlockShape) (ft : List ConLeche.Expr) (tbl : List NestCtorNf)
    (Ms : List TargetMajor) (gtys : List ConLeche.Expr) (cs : List Nat) (gensL : List (List ConLeche.Expr)) :
    convOut p (fun c => (selectedByKey env p ft tbl Ms).getD c default) gtys cs gensL =
      (convOut p (fun c => Ms.getD c default) gtys cs gensL).map (withNfs (rowsOf env p ft tbl)) := by
  simp only [convOut, List.map_map, Function.comp_def, getD_selectedByKey, withNfs, rowsOf]

/-! ## The finite certificates -/

/-- **The generated stage's finite readings, with generated types and rules that may differ from the
stream's.** -/
structure GenCertConverted (Ty : Typing) (env : Env) (p : BlockShape) (s : ConLeche.Level)
    (params : List ConLeche.Expr) (rd : ClassRead) (data : List (List ConLeche.Expr))
    (Ms : List TargetMajor) (g : ClassGen) (gtys : List ConLeche.Expr)
    (gensL : List (List ConLeche.Expr)) : Prop where
  gen : pubGenWithData (mkFEnv (ctorEnv env p s)) (p.withSort s) params rd data = some g
  nested : (p.withSort s).recs.any (fun rc => !(rc.tgt < (p.withSort s).k)) = true
  large : (p.withSort s).large = false ∨ blockLargeElimAllowed (p.withSort s) true = true
  classes : Ms.map stripM = g.cls.map stripM
  slot : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] →
    ∃ s' ihs, classMinorSlot (m := CheckM) rd c x.cv.name = .ok (s', ihs)
  kinds : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → x.kinds.length = x.nF
  minors : (rd.slots.filter ClassSlot.isMinor).length = (g.ctors.map List.length).sum
  records : (p.withSort s).recs.length = rd.recCls.length
  gtysLen : (p.withSort s).recs.length = gtys.length
  gensLen : (p.withSort s).recs.length = gensL.length
  fuel : ∃ F : Nat, F ≤ 4611686018427387904 ∧
    ∀ (r : Nat) rc c t, (p.withSort s).recs[r]? = some rc → rd.recCls[r]? = some c → gtys[r]? = some t →
      convB (ctorEnv env p s) F 0 rc.cvR.type t = true
  consts : ∀ rc ∈ (p.withSort s).recs,
    ConstantSyntax (ctorEnv env p s) rc.cvR ∧ ∃ u, Ty (ctorEnv env p s) 0 rc.cvR.type (.sort u)
  types : ∀ (r : Nat) rc c t, (p.withSort s).recs[r]? = some rc → rd.recCls[r]? = some c →
    gtys[r]? = some t →
    (rc.tgt = (g.cls.getD c default).member.getD (p.withSort s).k ∧ rc.rP = g.nP + g.slots.length ∧
      rc.mI = rc.rP + (g.cls.getD c default).nIdx) ∧ classGenRecTy g c = some t ∧
    ConstantSyntax (ctorEnv env p s) { rc.cvR with type := t } ∧
    (∃ u, Ty (ctorEnv env p s) 0 t (.sort u))
  rules : ∀ (r : Nat) cv c gens, (convGs (p.withSort s) gtys)[r]? = some cv → rd.recCls[r]? = some c →
    gensL[r]? = some gens →
    GeneratedRulesTyped Ty (mkFEnv (ctorEnv env p s))
      (classFeR (p.withSort s) g.cls (convGs (p.withSort s) gtys) rd.recCls (mkFEnv (ctorEnv env p s))) g
      (classRecOf rd.recCls (convGs (p.withSort s) gtys)) cv c gens

/-- **The stream comparison's finite readings against the generated family**: the K flags, and every
record's `RecConv` against its generated recursor, at the stream environment holding the generated
recursors with their rules. -/
structure StreamCertConverted (Ty : Typing) (cmp : Cmp) (env : Env) (p : BlockShape)
    (s : ConLeche.Level) (rd : ClassRead) (Ms : List TargetMajor) (gtys : List ConLeche.Expr)
    (gensL : List (List ConLeche.Expr)) : Prop where
  isK : ∀ (r : Nat) rc c, (p.withSort s).recs[r]? = some rc → rd.recCls[r]? = some c →
    rc.isK = recKExpected (p.withSort s) (Ms.getD c default)
  recs : Pairs (RecConv Ty cmp
      (mkFEnv (consBlockRecsT (p.withSort s) 0
        (convOut (p.withSort s) (fun c => Ms.getD c default) gtys rd.recCls gensL) (ctorEnv env p s))))
    (p.withSort s).recs (convOut (p.withSort s) (fun c => Ms.getD c default) gtys rd.recCls gensL)


theorem pairs_nfsK {p : BlockShape} (X : TargetMajor → List NestCtorNf) :
    ∀ {L : List RecShape} {out : List (ConstantVal × TargetMajor × List ConLeche.Expr)},
      Pairs (fun rc g => rc.isK = recKExpected p g.2.1) L out →
      Pairs (fun rc g => rc.isK = recKExpected p g.2.1) L (out.map (withNfs X))
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (by exact h) (pairs_nfsK X t)

/-! ## The tail -/

set_option maxHeartbeats 4000000 in
/-- **The block tail under the selection gate, with generated recursors that differ from the
stream's**: the index sorts, the generated stage at the selected classes (the computed generated
family), the stream comparison of every record against it (`RecConv`, at the stream environment
holding the generated recursors with their rules) and the projections. -/
theorem tail_of_selectConverted {Ty : Typing} {streamCmp : Cmp} (typed : TypingRun Ty)
    (streamSound : CmpSound .verified streamCmp) {env : Env} {block : List ConstantInfo}
    {p : BlockShape} {s : ConLeche.Level} {params : List ConLeche.Expr} {rd : ClassRead}
    {Ms : List TargetMajor} {g : ClassGen} {gtys : List ConLeche.Expr}
    {gensL : List (List ConLeche.Expr)} {Q : List ProjTable}
    (members : p.members ≠ [])
    (indices : ∀ m ∈ p.members, ∃ tfvs trest,
      openPisAtFvars ((p.withSort s).nP + m.nIdx) m.cvT.type 0 = some (tfvs, trest) ∧
        IndicesTyped Ty (formerEnv env p s (blockIsRec p)) (p.withSort s).nP tfvs)
    (generator : GenCertConverted Ty env p s params rd data Ms g gtys gensL)
    (stream : StreamCertConverted Ty streamCmp env p s rd Ms gtys gensL)
    (projections : ∀ t ∈ Q, ProjectionLiteral (ctorEnv env p s) t)
    (pins : targetRecPins (m := CheckM) (p.withSort s) block = .ok ())
    (kinds : List (List (List NestFieldKind))) (tbl : Array NestCtorNf)
    (hsel : SelectsTable (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) Ms tbl.toList)
    (hrows : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] →
      ∀ e ∈ keyRows (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type))
        (Ms.getD c default) tbl.toList,
        e.ctor = x.cv.name → RowRef (p.withSort s) g rd c x x.tyN e ∧
          RowMatchLiteral (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) g x e)
    (hown : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → ∃ e ∈ tbl.toList, e.ctor = x.cv.name ∧
      KeyMatchLiteral (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type))
        (Ms.getD c default) e.lvls e.ds) :
    checkBlockTail (pureOps .verified) block
      ⟨formerEnv env p s (blockIsRec p), p.withSort s, kinds, params, rd, Ms, tbl⟩ Q = .ok () := by
  have idx := checkBlockIdxSorts_of_typed typed (env₁ := formerEnv env p s (blockIsRec p))
    (p := p.withSort s) (p.withSort s).members indices
  have hk : 0 < (p.withSort s).k := by
    have := members
    show 0 < p.members.length
    exact List.length_pos_iff.mpr this
  have hlarge : ((p.withSort s).large && !blockLargeElimAllowed (p.withSort s)
      (blockNestedBit (p.withSort s) kinds || Ms.any (·.member.isNone))) = false := by
    have hn : blockNestedBit (p.withSort s) kinds = true := by
      simp only [blockNestedBit, generator.nested, Bool.or_true]
    rw [hn]
    rcases generator.large with h | h
    · simp only [h, Bool.false_and]
    · simp only [Bool.true_or, h, Bool.not_true, Bool.and_false]
  obtain ⟨F, hF, hconv⟩ := generator.fuel
  have gen := genRecCheck_okConverted typed hF (env := ctorEnv env p s) (p := p.withSort s)
    (nestedBit := blockNestedBit (p.withSort s) kinds) (params := params) (tbl := tbl.toList)
    (rd := rd) (Ms0 := Ms) (block := block) (g := g) (gtys := gtys) (gensL := gensL)
    generator.gen pins hk hlarge generator.classes hsel hrows hown generator.slot generator.kinds
    generator.minors generator.records generator.gtysLen generator.gensLen generator.consts
    (fun r rc c t h1 h2 h3 => by
      obtain ⟨a, b, c', u⟩ := generator.types r rc c t h1 h2 h3
      exact ⟨a, b, c', u, hconv r rc c t h1 h2 h3⟩) generator.rules
  have gen' : genRecCheck (pureOps .verified) (mkFEnv (ctorEnv env p s)) (p.withSort s)
      (blockNestedBit (p.withSort s) kinds) params tbl.toList rd Ms block =
      .ok (convOut (p.withSort s) (fun c => (selectedByKey (ctorEnv env p s) (p.withSort s)
        ((p.withSort s).formers.map (·.type)) tbl.toList Ms).getD c default) gtys rd.recCls gensL) := gen
  rw [convOut_selected] at gen'
  have hlenG := generator.records
  have hlenT := generator.gtysLen
  have hlenL := generator.gensLen
  have hKo : Pairs (fun rc g => rc.isK = recKExpected (p.withSort s) g.2.1) (p.withSort s).recs
      (convOut (p.withSort s) (fun c => Ms.getD c default) gtys rd.recCls gensL) :=
    pairs_convOut (R := fun rc g => rc.isK = recKExpected (p.withSort s) g.2.1)
      (fun c => Ms.getD c default) (p.withSort s).recs gtys rd.recCls gensL hlenT hlenG hlenL
      (fun r rc t c gens hr ht hc hg => stream.isK r rc c hr hc)
  have hK : streamKCheck (m := CheckM) (p.withSort s) (p.withSort s).recs
      ((convOut (p.withSort s) (fun c => Ms.getD c default) gtys rd.recCls gensL).map
        (withNfs (rowsOf (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type))
          tbl.toList))) = .ok () :=
    streamKCheck_of_literal (pairs_nfsK
      (rowsOf (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) tbl.toList) hKo)
  have hcons : consBlockRecsT (p.withSort s) 0
      ((convOut (p.withSort s) (fun c => Ms.getD c default) gtys rd.recCls gensL).map
        (withNfs (rowsOf (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type))
          tbl.toList))) (ctorEnv env p s) =
      consBlockRecsT (p.withSort s) 0
        (convOut (p.withSort s) (fun c => Ms.getD c default) gtys rd.recCls gensL) (ctorEnv env p s) :=
    consBlockRecsT_nfs (p.withSort s)
      (rowsOf (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) tbl.toList) 0 _ _
  have hS := streamRecsCheck_of_conv typed streamSound
    (fe := mkFEnv (consBlockRecsT (p.withSort s) 0
        (convOut (p.withSort s) (fun c => Ms.getD c default) gtys rd.recCls gensL) (ctorEnv env p s)))
    (recConvPairs_nfs
      (rowsOf (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) tbl.toList)
      stream.recs)
  have hT : checkBlockTables (m := CheckM) (ctorEnv env p s) Q = .ok () :=
    tables_of_literal Q projections
  unfold checkBlockTail
  simp only [idx, bind, Except.bind, pure, Except.pure]
  change (do
    let out ← genRecCheck (pureOps .verified) (mkFEnv (ctorEnv env p s)) (p.withSort s)
      (blockNestedBit (p.withSort s) kinds) params tbl.toList rd Ms block
    streamKCheck (m := CheckM) (p.withSort s) (p.withSort s).recs out
    streamRecsCheck (pureOps .verified) (mkFEnv (consBlockRecsT (p.withSort s) 0 out (ctorEnv env p s)))
      (p.withSort s).recs out
    checkBlockTables (ctorEnv env p s) Q) = _
  rw [gen']
  simp only [bind, Except.bind, hK, pure, Except.pure]
  rw [hcons]
  simp only [hS, hT, bind, Except.bind, pure, Except.pure]

/-! ## The block certificate and the declaration check -/

/-- **The whole block with generated recursors that differ from the stream's.** -/
structure BlockCertConverted (Ty : Typing) (NF : Normalization) (keyCmp streamCmp : Cmp) (env : Env)
    (block : List ConstantInfo) (np : Nat) (p : BlockShape) (s : ConLeche.Level)
    (params holes : List ConLeche.Expr) (rd : ClassRead) (data : List (List ConLeche.Expr))
    (Ms : List TargetMajor) (g : ClassGen) (gtys : List ConLeche.Expr)
    (gensL : List (List ConLeche.Expr)) (Q : List ProjTable) : Prop where
  nodup : (p.allCtors.map (·.1.name)).Nodup ∧ p.memberNames.Nodup
  bools : boolTrueName ∉ p.memberNames ∧ boolFalseName ∉ p.memberNames
  pass : PassCertWalkedTyped Ty NF keyCmp env p s params holes rd Ms g
  indices : ∀ m ∈ p.members, ∃ tfvs trest,
    openPisAtFvars ((p.withSort s).nP + m.nIdx) m.cvT.type 0 = some (tfvs, trest) ∧
      IndicesTyped Ty (formerEnv env p s (blockIsRec p)) (p.withSort s).nP tfvs
  generator : GenCertConverted Ty env p s params rd data Ms g gtys gensL
  stream : StreamCertConverted Ty streamCmp env p s rd Ms gtys gensL
  tables : blockTables p p.members = some Q
  projections : ∀ t ∈ Q, ProjectionLiteral (ctorEnv env p s) t
  params : indParamsOk np block = true
  names : basisNamesOk (.indDecl block np) = true
  iota : ∀ rc ∈ p.recs, ∀ i rl, rc.rules[i]? = some rl →
    RulePartsLiteral (env.pushDelta (blockConstants p) Q).find? rc.cvR rc.mI rc.rP i
      {rl with fire := recFire p rc}

section Own
variable {Ty : Typing} {NF : Normalization} {keyCmp streamCmp : Cmp} (typed : TypingRun Ty)
  (normal : NormalizationRun NF) (keySound : CmpSound .verified keyCmp)

include typed normal keySound in
/-- **Own rows**: every public constructor of the generator input has a recorded row in the pass's
table. The finite structural premises are the context's (stored types without free variables, whnf
keeps scopes) and the seeds' (their parameters read the canonical variables and the holes, closed
and below the walk's depth). -/
theorem own_match_of_converted {env : Env} {p : BlockShape} {s : ConLeche.Level}
    {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor} {g : ClassGen}
    (pass : PassCertWalkedTyped Ty NF keyCmp env p s params holes rd Ms g)
    (hgen : pubGenWithData (mkFEnv (ctorEnv env p s)) (p.withSort s) params rd data = some g)
    (hcls : Ms.map stripM = g.cls.map stripM)
    (hwsc : ∀ dep e w, (pureOps .verified).whnf (formerEnv env p s (blockIsRec p)) dep e = .ok w →
      Expr.WScoped dep e → Expr.WScoped dep w)
    (hctx : NestCtxOk ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?))
    (scopes : ∀ sd ∈ classSeeds ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)
        holes Ms, ∀ x ∈ sd.1.ds,
      SeedLeaves ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) x ∧
      Expr.WScoped (((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) x ∧
      x.bvarB = 0 ∧ x.fvarB ≤ ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) :
    ∀ q : BlockPass Env, checkBlockPass (pureOps .verified) env p (blockIsRec p) = .ok q →
      ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → ∃ e ∈ q.tbl.toList, e.ctor = x.cv.name ∧
        KeyMatchLiteral (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type))
          (Ms.getD c default) e.lvls e.ds := by
  intro q hq c x hx
  obtain ⟨outs, st₀, st₁, hroot, hseeds, hqtbl⟩ := pass_runs_walked_typed typed normal keySound pass
  rw [hqtbl q hq]
  obtain ⟨hcM, hxM⟩ := class_ctor_mem_walked hgen hcls hx
  have hh := pass.root.holesRead
  obtain ⟨cv, body, head, opened⟩ := pass.root.head
  have hlenPar : params.length = (p.withSort s).nP := Verify.openPisAtFvars_length _ opened
  have hroot' := nestRootOk_of_open (ctx := (p.withSort s).nestCtx params
    (formerEnv env p s (blockIsRec p)).find?) opened
  have hcl : ∀ cs ∈ (p.withSort s).memberCtors, ∀ y ∈ cs, y.1.type.hasFvar = false := by
    intro cs hcs y hy
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hcs
    exact (pass.ctors m hm y hy).guards.fvars
  have hpar : ∀ y ∈ params, Expr.WScoped
      (((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) y := by
    have hcv : cv ∈ (p.withSort s).formers := List.mem_of_getElem? (List.head?_eq_getElem?.symm.trans head)
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hcv
    have hws := (ConLeche.openPisAtFvars_WScoped (p.withSort s).nP m.cvT.type 0 opened
      (Expr.WScoped.of_not_hasFvar (pass.formers.guards m hm).fvars)).1
    intro y hy
    refine Expr.WScoped.mono ?_ (hws y hy)
    show 0 + (p.withSort s).nP ≤ (p.withSort s).nP + (p.withSort s).memberNames.length
    omega
  have hok : ∀ sd ∈ classSeeds ((p.withSort s).nestCtx params
      (formerEnv env p s (blockIsRec p)).find?) holes Ms, SeedOk ((p.withSort s).nestCtx params
      (formerEnv env p s (blockIsRec p)).find?) sd := fun sd hsd =>
    seedOk_of_typed (pass.seeds sd hsd) (scopes sd hsd)
  obtain ⟨hseedsExt, hseedEntries⟩ := seed_entries hctx hroot' hwsc hh hpar hcl hroot hseeds hok
  obtain ⟨-, hrootEntries⟩ := root_entries hctx hroot' hwsc hh hpar hcl hroot
  have hMget : Ms.getD c default = Ms[c] := by
    simp [List.getD_eq_getElem?_getD, hcM]
  have hMmem : Ms.getD c default ∈ Ms := by rw [hMget]; exact List.getElem_mem hcM
  obtain ⟨key, -, hmaj, -⟩ := pairs_mem_right pass.classes.majors (Ms.getD c default) hMmem
  generalize hMdef : Ms.getD c default = M at hxM hMmem hmaj ⊢
  cases hmaj with
  | member I us args t m hmember hat hlev hparam =>
    have hcs : (p.withSort s).memberCtors[t]? = some m.ctors := by
      have hat' : p.members[t]? = some m := hat
      show (p.members.map (·.ctors))[t]? = _
      rw [List.getElem?_map, hat']
      rfl
    obtain ⟨nds, cur, hmemE⟩ := hrootEntries t m.ctors hcs (x.cv, x.nF) hxM
    obtain ⟨l, hl⟩ := hseedsExt
    refine ⟨_, by rw [hl]; exact List.mem_append_left _ hmemE, rfl, ?_⟩
    rw [rootEntry_form hroot' (x.cv, x.nF) nds cur]
    have hnp : params.take (p.withSort s).nP = params := by
      rw [← hlenPar]; exact List.take_length
    have hs := params_scope opened
    refine keyMatch_of_erased (by exact hlev) (fun a ha => ?_) ?_
    · exact hs a (List.mem_of_mem_take ha)
    · simp only [hnp]; exact erasedEqs_refl _
  | outside I us args np ctors cv caps ty sort notMember notQuot constructors arity scope nested stored
      literal inst sortEq sameLevel =>
    have hsd : nestSeedOf ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes
        I us (args.take np) np ∈ classSeeds ((p.withSort s).nestCtx params
          (formerEnv env p s (blockIsRec p)).find?) holes Ms := by
      unfold classSeeds
      exact List.mem_filterMap.mpr ⟨_, hMmem, by simp⟩
    obtain ⟨grp, ctors', hctors, hcn, hent⟩ := hseedEntries _ hsd
    obtain ⟨-, -, ⟨L, hL⟩, hlen, -, -⟩ := hok _ hsd
    have hfind : ∀ n, ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).find? n =
        (⟨[], [], 0, [], [], .zero, (mkFEnv (formerEnv env p s (blockIsRec p))).find?, []⟩ : NestCtx).find? n :=
      fun n => (mkFEnv_find? _ n).symm
    have hcont : nestContainer ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) I =
        some (np, ctors) := by
      rw [nestContainer_find_congr hfind]
      exact constructors
    have hC : nestContainer ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)
        (nestSeedOf ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes I us
          (args.take np) np).1.cname =
        some ((nestSeedOf ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes I
          us (args.take np) np).1.ds.length, ctors) := by
      show nestContainer _ I = _
      rw [hlen]
      exact hcont
    obtain ⟨nds, cur, hmemE⟩ := hent (x.cv, x.nF) (groupCtors_mem hctors hcn hC _ hxM)
    obtain ⟨hnm, hquot, -, hlen, hleaf, hbound⟩ := hok _ hsd
    have hform := seedEntry_form (ctx := (p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)
      (grpNews (nestSeedOf ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes
        I us (args.take np) np).1.lvls (nestSeedOf ((p.withSort s).nestCtx params
          (formerEnv env p s (blockIsRec p)).find?) holes I us (args.take np) np).1.ds
        (((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) grp).reverse
      (((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0 + grp.length)
      (nestSeedOf ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes I us (args.take np) np).1.lvls (nestSeedOf ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes I us (args.take np) np).1.ds x.1 nds cur (fun y hy => (hbound y hy).2)
    refine ⟨_, hmemE, hform.1, ?_⟩
    rw [hform.2.1, hform.2.2]
    have hsc : ∀ y ∈ args.take np, y.bvarB = 0 ∧ y.fvarB ≤ (p.withSort s).nP := by
      intro y hy
      have := List.all_eq_true.mp scope y hy
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      exact this
    have hdsb : ∀ y ∈ args.take np, y.fvarsBelow
        ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).nP :=
      fun y hy => Expr.fvarB_le (hsc y hy).2
    have hpar' : ∀ i, i < ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).nP →
        ∃ ty, ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).params[i]? =
          some (.fvar i ty) := fun i hi => by
      exact params_index opened i hi
    refine keyMatch_of_erased rfl (fun a ha => ?_) (seed_readback hh hpar' hlenPar hdsb)
    exact ⟨(hsc a ha).1, by simpa [hlenPar] using (hsc a ha).2⟩



include typed normal keySound in
/-- **The actual `checkBlock` accepts the block** from its converted certificate, the recursor
records' pins and the own matching rows of the pass's table. -/
theorem checkBlock_of_converted (streamSound : CmpSound .verified streamCmp)
    {env : Env} {block : List ConstantInfo} {np : Nat} {p : BlockShape}
    {s : ConLeche.Level} {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor}
    {g : ClassGen} {gtys : List ConLeche.Expr} {gensL : List (List ConLeche.Expr)} {Q : List ProjTable}
    (cert : BlockCertConverted Ty NF keyCmp streamCmp env block np p s params holes rd data Ms g gtys
      gensL Q)
    (read : readBlock np block = .ok p)
    (pins : targetRecPins (m := CheckM) (p.withSort s) block = .ok ())
    (own : ∀ q : BlockPass Env, checkBlockPass (pureOps .verified) env p (blockIsRec p) = .ok q →
      ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → ∃ e ∈ q.tbl.toList, e.ctor = x.cv.name ∧
        KeyMatchLiteral (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type))
          (Ms.getD c default) e.lvls e.ds) :
    checkBlock (pureOps .verified) env block p = .ok (env.pushDelta (blockConstants p) Q) := by
  have hdecl := readBlock_declared read
  obtain ⟨hred, -⟩ := reduceMembers_of_literal (env := env) (nP := p.nP) (s := s) p.members hdecl
    cert.pass.formers.telescopes
  obtain ⟨q, hq, e1, e2, e3, e4, e5, hP⟩ := pass_of_typed typed normal keySound (blockIsRec p)
    cert.pass.formers cert.pass.ctors cert.pass.classes cert.pass.root cert.pass.seeds
  obtain ⟨env₁, p₁, kinds, params', rd', cls', tbl'⟩ := q
  simp only at e1 e2 e3 e4 e5 hP
  subst e1 e2 e3 e4 e5
  have tail := tail_of_selectConverted typed streamSound cert.pass.formers.nonempty cert.indices
    cert.generator cert.stream cert.projections pins kinds tbl'
    (fun M hM e he hc => (hP e he).1 M hM hc)
    (fun c x hx e he hc => (hP e (mem_keyRows he).1).2 c x hx hc (keyRows_match he))
    (own _ hq)
  unfold checkBlock
  simp only [cert.nodup, cert.bools, and_self, ite_true, bind, Except.bind, hred, pure, Except.pure]
  change (do
    let q ← checkBlockPass (pureOps .verified) env p (blockIsRec p)
    let Q' ← unwrapOr (blockTables p p.members) (.internal "direct structure: projection bodies")
    checkBlockTail (pureOps .verified) block q Q'
    pure (env.pushDelta (blockConstants p) Q')) = _
  rw [hq]
  simp only [bind, Except.bind, unwrapOr, cert.tables, tail, pure, Except.pure]

include typed normal keySound in
/-- **The actual declaration check accepts the block**, from the converted certificate, the read, the
pins and the well-formedness of the prefix: nothing else. -/
theorem checkDecl_of_converted_prefixWF (streamSound : CmpSound .verified streamCmp)
    {env : Env} {block : List ConstantInfo} {np : Nat} {p : BlockShape} {s : ConLeche.Level}
    {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor} {g : ClassGen}
    {gtys : List ConLeche.Expr} {gensL : List (List ConLeche.Expr)} {Q : List ProjTable}
    (cert : BlockCertConverted Ty NF keyCmp streamCmp env block np p s params holes rd data Ms g gtys
      gensL Q)
    (read : readBlock np block = .ok p)
    (pins : targetRecPins (m := CheckM) (p.withSort s) block = .ok ()) (hwf : EnvWF env) :
    checkDecl .verified (pureOps .verified) [] env (.indDecl block np) =
      .ok (env.pushDelta (blockConstants p) Q) := by
  have declared : ∀ ms ∈ p.members, MemberDeclaredWF env ms := by
    intro ms hms
    exact Or.inl (readBlock_declared read ms hms)
  have formerWF := (direct_block_inds_wf hwf declared (cert.pass.formers.run typed (blockIsRec p))).1
  obtain ⟨hwsc, hctx⟩ := context_of_envWF_walked_typed typed normal keySound cert.pass formerWF
  have scopes := seedScopes_of_pass_walked_typed typed normal keySound cert.pass hctx
  exact declaration_of_block cert.params read
    (checkBlock_of_converted typed normal keySound streamSound cert read pins
      (own_match_of_converted typed normal keySound cert.pass cert.generator.gen cert.generator.classes
        hwsc hctx scopes))
    cert.iota cert.names

end Own

end VLean.FamilySoundness.NestedConvertedBlock
