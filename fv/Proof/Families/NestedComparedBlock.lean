import Proof.Families.NestedConvertedBlock
import Proof.Families.NestedComparedGenRec

/-!
# The nested block with the stream's recursor types compared by a positive comparison

`NestedConvertedBlock` certifies a block whose generated recursor types differ from the stream's by the
finite conversion `convB`. Here the stream's type is related to the generated one by any comparison
`typeCmp : Cmp` sound for `isDefEqCore .verified` (a proof-side interface, like `TypingRun` and the
other two comparisons); `GenCertCompared` drops the fuel and carries `typeCmp env 0 rc.type gty`. The
first pass, the stream certificate (`StreamCertConverted`), the own-rows derivation
(`own_match_of_converted`) and the helper lemmas are those of `NestedConvertedBlock`, unchanged.
`checkDecl_of_compared_prefixWF` is the actual declaration check accepting, from the finite
certificate, the read, the recursor records' pins and the well-formedness of the prefix.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedComparedBlock
open ConLeche VLean.FamilySoundness.NestedInferredStages VLean.FamilySoundness.NestedRelaxedInference
  VLean.FamilySoundness.NestedTypedWalk VLean.FamilySoundness.NestedTypedKeys
  VLean.FamilySoundness.NestedTypedPass VLean.FamilySoundness.NestedTypedGenRec
  VLean.FamilySoundness.NestedTypedBlock
  VLean.FamilySoundness.NestedWalkedTypedGenRec VLean.FamilySoundness.NestedWalkedGenerator
  VLean.FamilySoundness.NestedWalkedGenRec VLean.FamilySoundness.NestedWalkedTypedBlock
  VLean.FamilySoundness.NestedConvertedGenRec VLean.FamilySoundness.NestedConvertedStream
  VLean.FamilySoundness.NestedBinderComparison VLean.FamilySoundness.NestedConvertedBlock
  VLean.FamilySoundness.NestedComparedGenRec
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

/-! ## The finite certificates -/

/-- **The generated stage's finite readings, the stream's type compared with the generated one by a
positive comparison `typeCmp`** (a proof-side interface sound for `isDefEqCore`). -/
structure GenCertCompared (Ty : Typing) (typeCmp : Cmp) (env : Env) (p : BlockShape) (s : ConLeche.Level)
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
  compared : ∀ (r : Nat) rc c t, (p.withSort s).recs[r]? = some rc → rd.recCls[r]? = some c →
    gtys[r]? = some t → typeCmp (ctorEnv env p s) 0 rc.cvR.type t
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


/-! ## The tail -/

set_option maxHeartbeats 4000000 in
/-- **The block tail under the selection gate, with generated recursors that differ from the
stream's**: the index sorts, the generated stage at the selected classes (the computed generated
family), the stream comparison of every record against it (`RecConv`, at the stream environment
holding the generated recursors with their rules) and the projections. -/
theorem tail_of_selectCompared {Ty : Typing} {typeCmp streamCmp : Cmp} (typed : TypingRun Ty)
    (typeSound : CmpSound .verified typeCmp) (streamSound : CmpSound .verified streamCmp) {env : Env} {block : List ConstantInfo}
    {p : BlockShape} {s : ConLeche.Level} {params : List ConLeche.Expr} {rd : ClassRead}
    {Ms : List TargetMajor} {g : ClassGen} {gtys : List ConLeche.Expr}
    {gensL : List (List ConLeche.Expr)} {Q : List ProjTable}
    (members : p.members ≠ [])
    (indices : ∀ m ∈ p.members, ∃ tfvs trest,
      openPisAtFvars ((p.withSort s).nP + m.nIdx) m.cvT.type 0 = some (tfvs, trest) ∧
        IndicesTyped Ty (formerEnv env p s (blockIsRec p)) (p.withSort s).nP tfvs)
    (generator : GenCertCompared Ty typeCmp env p s params rd data Ms g gtys gensL)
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
  have gen := genRecCheck_okCompared typed typeSound (env := ctorEnv env p s) (p := p.withSort s)
    (nestedBit := blockNestedBit (p.withSort s) kinds) (params := params) (tbl := tbl.toList)
    (rd := rd) (Ms0 := Ms) (block := block) (g := g) (gtys := gtys) (gensL := gensL)
    generator.gen pins hk hlarge generator.classes hsel hrows hown generator.slot generator.kinds
    generator.minors generator.records generator.gtysLen generator.gensLen generator.consts
    (fun r rc c t h1 h2 h3 => by
      obtain ⟨a, b, c', u⟩ := generator.types r rc c t h1 h2 h3
      exact ⟨a, b, c', u, generator.compared r rc c t h1 h2 h3⟩) generator.rules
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

/-- **The whole block with the stream's recursor types compared with the generated ones by a positive comparison.** -/
structure BlockCertCompared (Ty : Typing) (NF : Normalization) (keyCmp typeCmp streamCmp : Cmp) (env : Env)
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
  generator : GenCertCompared Ty typeCmp env p s params rd data Ms g gtys gensL
  stream : StreamCertConverted Ty streamCmp env p s rd Ms gtys gensL
  tables : blockTables p p.members = some Q
  projections : ∀ t ∈ Q, ProjectionLiteral (ctorEnv env p s) t
  params : indParamsOk np block = true
  names : basisNamesOk (.indDecl block np) = true
  iota : ∀ rc ∈ p.recs, ∀ i rl, rc.rules[i]? = some rl →
    RulePartsLiteral (env.pushDelta (blockConstants p) Q).find? rc.cvR rc.mI rc.rP i
      {rl with fire := recFire p rc}

section Own
variable {Ty : Typing} {NF : Normalization} {keyCmp typeCmp streamCmp : Cmp} (typed : TypingRun Ty)
  (normal : NormalizationRun NF) (keySound : CmpSound .verified keyCmp)

include typed normal keySound in
/-- **The actual `checkBlock` accepts the block** from its converted certificate, the recursor
records' pins and the own matching rows of the pass's table. -/
theorem checkBlock_of_compared (typeSound : CmpSound .verified typeCmp)
    (streamSound : CmpSound .verified streamCmp)
    {env : Env} {block : List ConstantInfo} {np : Nat} {p : BlockShape}
    {s : ConLeche.Level} {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor}
    {g : ClassGen} {gtys : List ConLeche.Expr} {gensL : List (List ConLeche.Expr)} {Q : List ProjTable}
    (cert : BlockCertCompared Ty NF keyCmp typeCmp streamCmp env block np p s params holes rd data Ms g gtys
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
  have tail := tail_of_selectCompared typed typeSound streamSound cert.pass.formers.nonempty cert.indices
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
theorem checkDecl_of_compared_prefixWF (typeSound : CmpSound .verified typeCmp)
    (streamSound : CmpSound .verified streamCmp)
    {env : Env} {block : List ConstantInfo} {np : Nat} {p : BlockShape} {s : ConLeche.Level}
    {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor} {g : ClassGen}
    {gtys : List ConLeche.Expr} {gensL : List (List ConLeche.Expr)} {Q : List ProjTable}
    (cert : BlockCertCompared Ty NF keyCmp typeCmp streamCmp env block np p s params holes rd data Ms g gtys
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
    (checkBlock_of_compared typed normal keySound typeSound streamSound cert read pins
      (own_match_of_converted typed normal keySound cert.pass cert.generator.gen cert.generator.classes
        hwsc hctx scopes))
    cert.iota cert.names

end Own

end VLean.FamilySoundness.NestedComparedBlock
