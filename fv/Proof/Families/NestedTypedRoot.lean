import Proof.Families.NestedTypedWalkRows
import Proof.Families.NestedLiteralCtors

/-!
# The positivity stage's root from a typed walk

`checkBlockPositivity` is the walk's context, the uniform-occurrence check, the root frame (`nestRoot`)
and the fields' universes at the holes (`checkAbsCtorSortsAll`). `NestedLiteralRoot` derives it from a
literal root walk. Here the walk is a `TypedWalk`: field heads may reduce (`NF`), the constructors'
types and the fields' domains are typed by a positive judgment `Ty`, the family keys by `KT`. The
proof-side run interfaces `TypingRun`, `NormalizationRun`, `KeyTypingRun` are proved once per concrete
judgment; no run of a checker stage is a premise of the certificate.
-/

set_option autoImplicit false
namespace VLean.Families.NestedTypedRoot
open ConLeche VLean.Families.NestedLiteralWhnf VLean.Families.NestedLiteralKeys
  VLean.FamilySoundness.NestedLiteralInference VLean.Families.NestedLiteralWalk
  VLean.Families.NestedLiteralWalkRows VLean.FamilySoundness.NestedLiteralCtors
  VLean.FamilySoundness.NestedInferredStages VLean.FamilySoundness.NestedTypedWalk
  VLean.FamilySoundness.NestedTypedWalkRows

/-- The fields' universes of a constructor's normal form at the holes, literally. -/
def AbsCtorTyped (Ty : Typing) (env : Env) (ctx : NestCtx) (c : ConstantVal × Nat) (nf : ConLeche.Expr) : Prop :=
  nf.allLevelParamsDefined ctx.lps = true ∧ ∃ xs rest,
    openPisAtFvars c.2 nf (ctx.hiAt 0) = some (xs, rest) ∧
    FieldsTyped Ty env (Level.isEquiv ctx.sort .zero == some true) false ctx.sort (ctx.hiAt 0) xs []

theorem checkAbsCtorSorts_of_typed {Ty : Typing} (typed : TypingRun Ty) {env : Env} {ctx : NestCtx} :
    ∀ (cs : List (ConstantVal × Nat)) (os : List (List NestFieldKind × ConLeche.Expr)),
      (∀ (j : Nat) (c : ConstantVal × Nat) (o : List NestFieldKind × ConLeche.Expr), cs[j]? = some c →
        os[j]? = some o → AbsCtorTyped Ty env ctx c o.2) →
      checkAbsCtorSorts (pureOps .verified) env ctx cs os = .ok ()
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | c :: cs, o :: os, h => by
    obtain ⟨hdef, xs, rest, hop, hfields⟩ := h 0 c o rfl rfl
    have hl : xs.length = c.2 := Verify.openPisAtFvars_length _ hop
    have fields := checkStructFieldSortsI_of_typed typed hfields c.2 (by omega)
    have tail := checkAbsCtorSorts_of_typed typed cs os
      (fun j c' o' hc ho => h (j + 1) c' o' (by simpa using hc) (by simpa using ho))
    simp [checkAbsCtorSorts, hdef, unwrapOr, hop, fields, tail, bind, Except.bind, pure, Except.pure]

theorem checkAbsCtorSortsAll_of_typed {Ty : Typing} (typed : TypingRun Ty) {env : Env} {ctx : NestCtx} :
    ∀ (css : List (List (ConstantVal × Nat))) (oss : List (List (List NestFieldKind × ConLeche.Expr))),
      (∀ (c : Nat) (cs : List (ConstantVal × Nat)) (os : List (List NestFieldKind × ConLeche.Expr)),
        css[c]? = some cs → oss[c]? = some os →
        ∀ (j : Nat) (ctor : ConstantVal × Nat) (o : List NestFieldKind × ConLeche.Expr), cs[j]? = some ctor →
          os[j]? = some o → AbsCtorTyped Ty env ctx ctor o.2) →
      checkAbsCtorSortsAll (pureOps .verified) env ctx css oss = .ok ()
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | cs :: css, os :: oss, h => by
    have head := checkAbsCtorSorts_of_typed typed (env := env) (ctx := ctx) cs os
      (h 0 cs os rfl rfl)
    have tail := checkAbsCtorSortsAll_of_typed typed css oss
      (fun c cs' os' hc ho => h (c + 1) cs' os' (by simpa using hc) (by simpa using ho))
    simp [checkAbsCtorSortsAll, head, tail, bind, Except.bind, pure, Except.pure]

section Root

variable {P : NestCtorNf → Prop} {env : Env} {ctx : NestCtx}

/-- **A telescope walk fixes its outputs**: two derivations of one telescope from the same state agree
on the kinds, the field normal forms and the result. -/
theorem tele_det {Ty : Typing} {NF : Normalization} {KT : KeyTyping} (typed : TypingRun Ty) (normal : NormalizationRun NF)
    (keys : KeyTypingRun KT) {act : List NestKey} {prog : List NestHole} {base nF j : Nat} {cur : ConLeche.Expr}
    {ks₁ ks₂ : List NestFieldKind} {nds₁ nds₂ : List ConLeche.Expr} {res₁ res₂ : ConLeche.Expr} {m₁ m₂ : Nat}
    (st : NestState) (hI : RInvP P st act)
    (h₁ : TypedWalk Ty NF KT P env ctx m₁ (.tele act prog base nF j cur ks₁ nds₁ res₁))
    (h₂ : TypedWalk Ty NF KT P env ctx m₂ (.tele act prog base nF j cur ks₂ nds₂ res₂)) :
    ks₁ = ks₂ ∧ nds₁ = nds₂ ∧ res₁ = res₂ := by
  obtain ⟨k₁, s₁, run₁, e₁, -⟩ := typedWalk_run typed normal keys h₁ (max m₁ m₂) (Nat.le_max_left _ _) st hI
  obtain ⟨k₂, s₂, run₂, e₂, -⟩ := typedWalk_run typed normal keys h₂ (max m₁ m₂) (Nat.le_max_right _ _) st hI
  have a := run₁ (.internal "")
  have b := run₂ (.internal "")
  rw [a] at b
  simp only [Except.ok.injEq, Prod.mk.injEq] at b
  obtain ⟨hk, hn, hr, -⟩ := b
  exact ⟨e₁.symm.trans (hk.trans e₂), hn, hr⟩

/-- **A constructor's root certificate**: its telescope walked at the root, and the sorts of the
fields of the normal form the walk fixes. -/
def RootTeleTyped (Ty : Typing) (NF : Normalization) (KT : KeyTyping) (P : NestCtorNf → Prop) (env : Env) (ctx : NestCtx) (holes : List ConLeche.Expr)
    (ctor : ConstantVal × Nat) : Prop :=
  ∃ crest m ks nds cur,
    nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
      (ctor.1.type.instantiateLevelParams ctor.1.levelParams (ctx.lps.map .param)) = some crest ∧
    TypedWalk Ty NF KT P env ctx m (.tele [] [] (ctx.hiAt 0) ctor.2 0 crest ks nds cur) ∧
    AbsCtorTyped Ty env ctx ctor (closeTelescope nds (ctx.hiAt 0) cur)

end Root

/-- **The positivity stage's root, from a finite certificate.** The first former's opened telescope
gives the canonical parameters and the holes; every member constructor passes the uniform-occurrence
check; the root literal walk covers every member's constructors within the walk's fuel; and each
constructor's explicit telescope walk fixes the normal form whose fields' sorts fit the family's.
Then the actual `checkBlockPositivity` succeeds, and every row its table records satisfies `P`. -/
theorem checkBlockPositivity_of_typed {Ty : Typing} {NF : Normalization} {KT : KeyTyping} (typed : TypingRun Ty) (normal : NormalizationRun NF)
    (keys : KeyTypingRun KT) {P : NestCtorNf → Prop} {env₁ : Env}
    {find? : Name → Option ConstantInfo} {p : BlockShape} {cvTa0 : ConstantVal}
    {pq₁ : List ConLeche.Expr} {pq₂ : ConLeche.Expr} {holes : List ConLeche.Expr}
    (hhead : p.formers.head? = some cvTa0) (hopen : openPisAtFvars p.nP cvTa0.type 0 = some (pq₁, pq₂))
    (hholes : nestHoles (p.nestCtx pq₁ find?) = some holes)
    (hunif : ∀ cs ∈ p.memberCtors, ∀ ctor ∈ cs, nestUniformOk (p.nestCtx pq₁ find?) ctor.1 = true)
    (hall : ∀ cs ∈ p.memberCtors, ∃ n, (∀ x ∈ cs, ∀ crest,
        nestCrest (p.nestCtx pq₁ find?).names ((p.nestCtx pq₁ find?).lps.map .param)
          (p.nestCtx pq₁ find?).params holes
          (x.1.type.instantiateLevelParams x.1.levelParams ((p.nestCtx pq₁ find?).lps.map .param))
          = some crest → n ≤ whnfWalkFuel crest) ∧
      TypedWalk Ty NF KT P env₁ (p.nestCtx pq₁ find?) n (.ctors [] [] ((p.nestCtx pq₁ find?).hiAt 0)
        ((p.nestCtx pq₁ find?).lps.map .param) (p.nestCtx pq₁ find?).params
        (p.nestCtx pq₁ find?).names holes cs))
    (htele : ∀ cs ∈ p.memberCtors, ∀ ctor ∈ cs, RootTeleTyped Ty NF KT P env₁ (p.nestCtx pq₁ find?) holes ctor) :
    ∃ outs st, checkBlockPositivity (pureOps .verified) env₁ find? p = .ok (outs, st) ∧
      (∀ e ∈ st.ctorNfs.toList, P e) := by
  have hbn : blockNestCtx (m := CheckM) p find? = .ok (p.nestCtx pq₁ find?, holes) := by
    simp [blockNestCtx, unwrapOr, hhead, hopen, hholes, bind, Except.bind, pure, Except.pure]
  generalize hctx : p.nestCtx pq₁ find? = ctx at hbn hunif hall htele hholes
  obtain ⟨outs, st', hroot, hI, -, -, hpos⟩ := nestRoot_typedRows typed normal keys (P := P) (env := env₁) (ctx := ctx)
    (holes := holes) p.memberCtors {} ⟨rfl, fun e he => by simp at he⟩ hall
  have hU : nestUniform (m := CheckM) ctx p.memberCtors = .ok () := by
    unfold nestUniform
    rw [(List.findSome?_eq_none_iff).mpr fun cs hcs =>
      List.find?_eq_none.mpr fun ctor hctor => by simp [hunif cs hcs ctor hctor]]
    rfl
  have habs : checkAbsCtorSortsAll (pureOps .verified) env₁ ctx p.memberCtors outs = .ok () := by
    refine checkAbsCtorSortsAll_of_typed typed _ _ ?_
    intro c cs os hc ho j ctor o hj ho'
    obtain ⟨crest, m, ks, nds, cur, hcr, hw, hko, hno, -⟩ := hpos c cs os hc ho j ctor o hj ho'
    have hctor : ctor ∈ cs := List.mem_of_getElem? hj
    obtain ⟨crest', m', ks', nds', cur', hcr', hw', hab⟩ :=
      htele cs (List.mem_of_getElem? hc) ctor hctor
    rw [hcr] at hcr'
    obtain rfl := Option.some.inj hcr'
    obtain ⟨-, hn, hr⟩ := tele_det typed normal keys (P := P) (env := env₁) (ctx := ctx) {} ⟨rfl, fun e he => by simp at he⟩
      hw hw'
    rw [hno, hn, hr]
    exact hab
  refine ⟨outs, st', ?_, hI.2⟩
  simp only [checkBlockPositivity, hbn, bind, Except.bind, hU, hroot, habs, pure, Except.pure]

/-- The same certificate gives the stage's inverted record (`PositivityRun`), the form the block run
carries. -/
theorem positivityRun_of_typed {Ty : Typing} {NF : Normalization} {KT : KeyTyping} (typed : TypingRun Ty) (normal : NormalizationRun NF)
    (keys : KeyTypingRun KT) {P : NestCtorNf → Prop} {env₁ : Env}
    {find? : Name → Option ConstantInfo} {p : BlockShape} {cvTa0 : ConstantVal}
    {pq₁ : List ConLeche.Expr} {pq₂ : ConLeche.Expr} {holes : List ConLeche.Expr}
    (hhead : p.formers.head? = some cvTa0) (hopen : openPisAtFvars p.nP cvTa0.type 0 = some (pq₁, pq₂))
    (hholes : nestHoles (p.nestCtx pq₁ find?) = some holes)
    (hunif : ∀ cs ∈ p.memberCtors, ∀ ctor ∈ cs, nestUniformOk (p.nestCtx pq₁ find?) ctor.1 = true)
    (hall : ∀ cs ∈ p.memberCtors, ∃ n, (∀ x ∈ cs, ∀ crest,
        nestCrest (p.nestCtx pq₁ find?).names ((p.nestCtx pq₁ find?).lps.map .param)
          (p.nestCtx pq₁ find?).params holes
          (x.1.type.instantiateLevelParams x.1.levelParams ((p.nestCtx pq₁ find?).lps.map .param))
          = some crest → n ≤ whnfWalkFuel crest) ∧
      TypedWalk Ty NF KT P env₁ (p.nestCtx pq₁ find?) n (.ctors [] [] ((p.nestCtx pq₁ find?).hiAt 0)
        ((p.nestCtx pq₁ find?).lps.map .param) (p.nestCtx pq₁ find?).params
        (p.nestCtx pq₁ find?).names holes cs))
    (htele : ∀ cs ∈ p.memberCtors, ∀ ctor ∈ cs, RootTeleTyped Ty NF KT P env₁ (p.nestCtx pq₁ find?) holes ctor) :
    ∃ kinds nfs pos, PositivityRun (pureOps .verified) env₁ find? p kinds nfs pos ∧
      (∀ e ∈ pos.ctorNfs.toList, P e) := by
  obtain ⟨outs, st, h, hP⟩ := checkBlockPositivity_of_typed typed normal keys hhead hopen hholes hunif hall htele
  exact ⟨nestOutKinds outs, outs.map (·.map (·.2)), st, ⟨outs, h, rfl, rfl⟩, hP⟩


/-! ## The root certificate -/

/-- **The root certificate at a typed walk**: the first former's opened telescope, the holes, the
uniform-occurrence check, the root walk within the fuel, and each constructor's telescope and sorts. -/
structure RootCertTyped (Ty : Typing) (NF : Normalization) (KT : KeyTyping) (P : NestCtorNf → Prop)
    (env : Env) (p : BlockShape) (params holes : List ConLeche.Expr) : Prop where
  head : ∃ cv body, p.formers.head? = some cv ∧
    openPisAtFvars p.nP cv.type 0 = some (params, body)
  holesRead : nestHoles (p.nestCtx params env.find?) = some holes
  uniform : ∀ cs ∈ p.memberCtors, ∀ ctor ∈ cs,
    nestUniformOk (p.nestCtx params env.find?) ctor.1 = true
  walk : ∀ cs ∈ p.memberCtors, ∃ n,
    (∀ x ∈ cs, ∀ crest,
      nestCrest p.memberNames (p.lps.map .param) params holes
        (x.1.type.instantiateLevelParams x.1.levelParams (p.lps.map .param)) = some crest →
      n ≤ whnfWalkFuel crest) ∧
    TypedWalk Ty NF KT P env (p.nestCtx params env.find?) n
      (.ctors [] [] ((p.nestCtx params env.find?).hiAt 0) (p.lps.map .param) params
        p.memberNames holes cs)
  fields : ∀ cs ∈ p.memberCtors, ∀ ctor ∈ cs,
    RootTeleTyped Ty NF KT P env (p.nestCtx params env.find?) holes ctor

theorem RootCertTyped.context {Ty : Typing} {NF : Normalization} {KT : KeyTyping}
    {P : NestCtorNf → Prop} {env : Env} {p : BlockShape} {params holes : List ConLeche.Expr}
    (h : RootCertTyped Ty NF KT P env p params holes) :
    blockNestCtx (m := CheckM) p env.find? = .ok (p.nestCtx params env.find?, holes) := by
  obtain ⟨cv, body, head, opened⟩ := h.head
  simp [blockNestCtx, head, opened, h.holesRead, unwrapOr, bind, Except.bind, pure, Except.pure]

/-- **The actual `checkBlockPositivity` runs on a typed root certificate**, ending with no walk in
progress, every row its table records satisfying `P`. -/
theorem RootCertTyped.run {Ty : Typing} {NF : Normalization} {KT : KeyTyping}
    (typed : TypingRun Ty) (normal : NormalizationRun NF) (keys : KeyTypingRun KT)
    {P : NestCtorNf → Prop} {env : Env} {p : BlockShape} {params holes : List ConLeche.Expr}
    (h : RootCertTyped Ty NF KT P env p params holes) :
    ∃ outs pos, checkBlockPositivity (pureOps .verified) env env.find? p = .ok (outs, pos) ∧
      RInvP P pos [] := by
  obtain ⟨cv, body, head, opened⟩ := h.head
  obtain ⟨outs, pos, run, rows⟩ := checkBlockPositivity_of_typed typed normal keys head opened
    h.holesRead h.uniform h.walk h.fields
  have active : pos.active = [] := by
    obtain ⟨cv', params', body', holes', outs', head', opened', holesRead', _, root', _, _, _⟩ :=
      checkBlockPositivity_inv (show PositivityRun (pureOps .verified) env env.find? p
        (nestOutKinds outs) (outs.map (·.map (·.2))) pos from ⟨outs, run, rfl, rfl⟩)
    rw [head] at head'
    obtain rfl := Option.some.inj head'
    rw [opened] at opened'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj opened')
    rw [h.holesRead] at holesRead'
    obtain rfl := Option.some.inj holesRead'
    obtain ⟨outs₀, pos₀, root₀, inv₀, _, _, _⟩ := nestRoot_typedRows typed normal keys (P := P)
      (env := env) (ctx := p.nestCtx params env.find?) (holes := holes) p.memberCtors {}
      ⟨rfl, fun e he => by simp at he⟩ h.walk
    have same := congrArg Prod.snd (Except.ok.inj (root₀.symm.trans root'))
    change pos₀ = pos at same
    rw [← same]
    exact inv₀.1
  exact ⟨outs, pos, run, active, rows⟩

end VLean.Families.NestedTypedRoot
