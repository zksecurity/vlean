import Proof.Families.NestedLiteralWalkRows
import Proof.Families.NestedLiteralCtors
import Proof.Families.NestedLiteralRules

/-!
# The positivity stage's root, from a finite certificate

`checkBlockPositivity` is the walk's context, the uniform-occurrence check, the root frame (`nestRoot`)
and the fields' universes at the holes (`checkAbsCtorSortsAll`). From the root literal walk
(`LiteralWalkP`) and, per constructor, the explicit telescope walk with its normal form's sorts, the
actual stage succeeds with the explicit outputs the walk fixes. No run of the root frame or of the
sort check is a premise.
-/

set_option autoImplicit false
namespace VLean.Families.NestedLiteralRoot
open ConLeche VLean.Families.NestedLiteralWhnf VLean.Families.NestedLiteralKeys
  VLean.FamilySoundness.NestedLiteralInference VLean.Families.NestedLiteralWalk
  VLean.Families.NestedLiteralWalkRows VLean.FamilySoundness.NestedLiteralCtors

/-- The fields' universes of a constructor's normal form at the holes, literally. -/
def AbsCtorLiteral (env : Env) (ctx : NestCtx) (c : ConstantVal × Nat) (nf : Expr) : Prop :=
  nf.allLevelParamsDefined ctx.lps = true ∧ ∃ xs rest,
    openPisAtFvars c.2 nf (ctx.hiAt 0) = some (xs, rest) ∧
    FieldsLiteral env (Level.isEquiv ctx.sort .zero == some true) false ctx.sort (ctx.hiAt 0) xs []

theorem checkAbsCtorSorts_of_literal {env : Env} {ctx : NestCtx} :
    ∀ (cs : List (ConstantVal × Nat)) (os : List (List NestFieldKind × Expr)),
      (∀ (j : Nat) (c : ConstantVal × Nat) (o : List NestFieldKind × Expr), cs[j]? = some c →
        os[j]? = some o → AbsCtorLiteral env ctx c o.2) →
      checkAbsCtorSorts (pureOps .verified) env ctx cs os = .ok ()
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | c :: cs, o :: os, h => by
    obtain ⟨hdef, xs, rest, hop, hfields⟩ := h 0 c o rfl rfl
    have hl : xs.length = c.2 := Verify.openPisAtFvars_length _ hop
    have fields := checkStructFieldSortsI_of_literal hfields c.2 (by omega)
    have tail := checkAbsCtorSorts_of_literal cs os
      (fun j c' o' hc ho => h (j + 1) c' o' (by simpa using hc) (by simpa using ho))
    simp [checkAbsCtorSorts, hdef, unwrapOr, hop, fields, tail, bind, Except.bind, pure, Except.pure]

theorem checkAbsCtorSortsAll_of_literal {env : Env} {ctx : NestCtx} :
    ∀ (css : List (List (ConstantVal × Nat))) (oss : List (List (List NestFieldKind × Expr))),
      (∀ (c : Nat) (cs : List (ConstantVal × Nat)) (os : List (List NestFieldKind × Expr)),
        css[c]? = some cs → oss[c]? = some os →
        ∀ (j : Nat) (ctor : ConstantVal × Nat) (o : List NestFieldKind × Expr), cs[j]? = some ctor →
          os[j]? = some o → AbsCtorLiteral env ctx ctor o.2) →
      checkAbsCtorSortsAll (pureOps .verified) env ctx css oss = .ok ()
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | cs :: css, os :: oss, h => by
    have head := checkAbsCtorSorts_of_literal (env := env) (ctx := ctx) cs os
      (h 0 cs os rfl rfl)
    have tail := checkAbsCtorSortsAll_of_literal css oss
      (fun c cs' os' hc ho => h (c + 1) cs' os' (by simpa using hc) (by simpa using ho))
    simp [checkAbsCtorSortsAll, head, tail, bind, Except.bind, pure, Except.pure]

section Root

variable {P : NestCtorNf → Prop} {env : Env} {ctx : NestCtx}

/-- **A telescope walk fixes its outputs**: two derivations of one telescope from the same state agree
on the kinds, the field normal forms and the result. -/
theorem tele_det {act : List NestKey} {prog : List NestHole} {base nF j : Nat} {cur : Expr}
    {ks₁ ks₂ : List NestFieldKind} {nds₁ nds₂ : List Expr} {res₁ res₂ : Expr} {m₁ m₂ : Nat}
    (st : NestState) (hI : RInvP P st act)
    (h₁ : LiteralWalkP P env ctx m₁ (.tele act prog base nF j cur ks₁ nds₁ res₁))
    (h₂ : LiteralWalkP P env ctx m₂ (.tele act prog base nF j cur ks₂ nds₂ res₂)) :
    ks₁ = ks₂ ∧ nds₁ = nds₂ ∧ res₁ = res₂ := by
  obtain ⟨k₁, s₁, run₁, e₁, -⟩ := literalWalkP_run h₁ (max m₁ m₂) (Nat.le_max_left _ _) st hI
  obtain ⟨k₂, s₂, run₂, e₂, -⟩ := literalWalkP_run h₂ (max m₁ m₂) (Nat.le_max_right _ _) st hI
  have a := run₁ (.internal "")
  have b := run₂ (.internal "")
  rw [a] at b
  simp only [Except.ok.injEq, Prod.mk.injEq] at b
  obtain ⟨hk, hn, hr, -⟩ := b
  exact ⟨e₁.symm.trans (hk.trans e₂), hn, hr⟩

/-- **A constructor's root certificate**: its telescope walked at the root, and the sorts of the
fields of the normal form the walk fixes. -/
def RootTele (P : NestCtorNf → Prop) (env : Env) (ctx : NestCtx) (holes : List Expr)
    (ctor : ConstantVal × Nat) : Prop :=
  ∃ crest m ks nds cur,
    nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
      (ctor.1.type.instantiateLevelParams ctor.1.levelParams (ctx.lps.map .param)) = some crest ∧
    LiteralWalkP P env ctx m (.tele [] [] (ctx.hiAt 0) ctor.2 0 crest ks nds cur) ∧
    AbsCtorLiteral env ctx ctor (closeTelescope nds (ctx.hiAt 0) cur)

end Root

/-- **The positivity stage's root, from a finite certificate.** The first former's opened telescope
gives the canonical parameters and the holes; every member constructor passes the uniform-occurrence
check; the root literal walk covers every member's constructors within the walk's fuel; and each
constructor's explicit telescope walk fixes the normal form whose fields' sorts fit the family's.
Then the actual `checkBlockPositivity` succeeds, and every row its table records satisfies `P`. -/
theorem checkBlockPositivity_of_literal {P : NestCtorNf → Prop} {env₁ : Env}
    {find? : Name → Option ConstantInfo} {p : BlockShape} {cvTa0 : ConstantVal}
    {pq₁ : List Expr} {pq₂ : Expr} {holes : List Expr}
    (hhead : p.formers.head? = some cvTa0) (hopen : openPisAtFvars p.nP cvTa0.type 0 = some (pq₁, pq₂))
    (hholes : nestHoles (p.nestCtx pq₁ find?) = some holes)
    (hunif : ∀ cs ∈ p.memberCtors, ∀ ctor ∈ cs, nestUniformOk (p.nestCtx pq₁ find?) ctor.1 = true)
    (hall : ∀ cs ∈ p.memberCtors, ∃ n, (∀ x ∈ cs, ∀ crest,
        nestCrest (p.nestCtx pq₁ find?).names ((p.nestCtx pq₁ find?).lps.map .param)
          (p.nestCtx pq₁ find?).params holes
          (x.1.type.instantiateLevelParams x.1.levelParams ((p.nestCtx pq₁ find?).lps.map .param))
          = some crest → n ≤ whnfWalkFuel crest) ∧
      LiteralWalkP P env₁ (p.nestCtx pq₁ find?) n (.ctors [] [] ((p.nestCtx pq₁ find?).hiAt 0)
        ((p.nestCtx pq₁ find?).lps.map .param) (p.nestCtx pq₁ find?).params
        (p.nestCtx pq₁ find?).names holes cs))
    (htele : ∀ cs ∈ p.memberCtors, ∀ ctor ∈ cs, RootTele P env₁ (p.nestCtx pq₁ find?) holes ctor) :
    ∃ outs st, checkBlockPositivity (pureOps .verified) env₁ find? p = .ok (outs, st) ∧
      (∀ e ∈ st.ctorNfs.toList, P e) := by
  have hbn : blockNestCtx (m := CheckM) p find? = .ok (p.nestCtx pq₁ find?, holes) := by
    simp [blockNestCtx, unwrapOr, hhead, hopen, hholes, bind, Except.bind, pure, Except.pure]
  generalize hctx : p.nestCtx pq₁ find? = ctx at hbn hunif hall htele hholes
  obtain ⟨outs, st', hroot, hI, -, -, hpos⟩ := nestRoot_literalRows (P := P) (env := env₁) (ctx := ctx)
    (holes := holes) p.memberCtors {} ⟨rfl, fun e he => by simp at he⟩ hall
  have hU : nestUniform (m := CheckM) ctx p.memberCtors = .ok () := by
    unfold nestUniform
    rw [(List.findSome?_eq_none_iff).mpr fun cs hcs =>
      List.find?_eq_none.mpr fun ctor hctor => by simp [hunif cs hcs ctor hctor]]
    rfl
  have habs : checkAbsCtorSortsAll (pureOps .verified) env₁ ctx p.memberCtors outs = .ok () := by
    refine checkAbsCtorSortsAll_of_literal _ _ ?_
    intro c cs os hc ho j ctor o hj ho'
    obtain ⟨crest, m, ks, nds, cur, hcr, hw, hko, hno, -⟩ := hpos c cs os hc ho j ctor o hj ho'
    have hctor : ctor ∈ cs := List.mem_of_getElem? hj
    obtain ⟨crest', m', ks', nds', cur', hcr', hw', hab⟩ :=
      htele cs (List.mem_of_getElem? hc) ctor hctor
    rw [hcr] at hcr'
    obtain rfl := Option.some.inj hcr'
    obtain ⟨-, hn, hr⟩ := tele_det (P := P) (env := env₁) (ctx := ctx) {} ⟨rfl, fun e he => by simp at he⟩
      hw hw'
    rw [hno, hn, hr]
    exact hab
  refine ⟨outs, st', ?_, hI.2⟩
  simp only [checkBlockPositivity, hbn, bind, Except.bind, hU, hroot, habs, pure, Except.pure]

/-- The same certificate gives the stage's inverted record (`PositivityRun`), the form the block run
carries. -/
theorem positivityRun_of_literal {P : NestCtorNf → Prop} {env₁ : Env}
    {find? : Name → Option ConstantInfo} {p : BlockShape} {cvTa0 : ConstantVal}
    {pq₁ : List Expr} {pq₂ : Expr} {holes : List Expr}
    (hhead : p.formers.head? = some cvTa0) (hopen : openPisAtFvars p.nP cvTa0.type 0 = some (pq₁, pq₂))
    (hholes : nestHoles (p.nestCtx pq₁ find?) = some holes)
    (hunif : ∀ cs ∈ p.memberCtors, ∀ ctor ∈ cs, nestUniformOk (p.nestCtx pq₁ find?) ctor.1 = true)
    (hall : ∀ cs ∈ p.memberCtors, ∃ n, (∀ x ∈ cs, ∀ crest,
        nestCrest (p.nestCtx pq₁ find?).names ((p.nestCtx pq₁ find?).lps.map .param)
          (p.nestCtx pq₁ find?).params holes
          (x.1.type.instantiateLevelParams x.1.levelParams ((p.nestCtx pq₁ find?).lps.map .param))
          = some crest → n ≤ whnfWalkFuel crest) ∧
      LiteralWalkP P env₁ (p.nestCtx pq₁ find?) n (.ctors [] [] ((p.nestCtx pq₁ find?).hiAt 0)
        ((p.nestCtx pq₁ find?).lps.map .param) (p.nestCtx pq₁ find?).params
        (p.nestCtx pq₁ find?).names holes cs))
    (htele : ∀ cs ∈ p.memberCtors, ∀ ctor ∈ cs, RootTele P env₁ (p.nestCtx pq₁ find?) holes ctor) :
    ∃ kinds nfs pos, PositivityRun (pureOps .verified) env₁ find? p kinds nfs pos ∧
      (∀ e ∈ pos.ctorNfs.toList, P e) := by
  obtain ⟨outs, st, h, hP⟩ := checkBlockPositivity_of_literal hhead hopen hholes hunif hall htele
  exact ⟨nestOutKinds outs, outs.map (·.map (·.2)), st, ⟨outs, h, rfl, rfl⟩, hP⟩

end VLean.Families.NestedLiteralRoot
