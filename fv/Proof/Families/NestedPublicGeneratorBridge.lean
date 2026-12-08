import Spec.Rules.Families.NestedPublicGenerator
import Proof.Families.NestedLiteralMajors
import Proof.Families.NestedPublicWalkBridge
import Proof.Families.NestedPublicGeneratorRename
import Proof.Families.NestedLiteralRules

/-!
The public certificate's class, key and row readings imply the proof-side
readings consumed by the actual recursor-stage argument. The indexed positive
pair list is converted to the inductive pair list; no conversion verdict is
postulated during this change of representation.
-/

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open ConLeche VLean.FamilySoundness.NestedLiteralInference

theorem pubGen_eq (fe : FEnv) (p : BlockShape) (params : List ConLeche.Expr) (rd : ClassRead) :
    pubGen fe p params rd = VLean.FamilySoundness.NestedPublicGenerator.pubGen fe p params rd := rfl

theorem MajorLiteral.toLiteral {fe : FEnv} {p : BlockShape} {params : List ConLeche.Expr}
    {key : ClassKey} {M : TargetMajor} (h : MajorLiteral fe p params key M) :
    VLean.FamilySoundness.NestedLiteralMajors.MajorLiteral fe p params key M := by
  cases h with
  | member I us args t m member atMember levels parameters =>
    exact .member I us args t m member atMember levels parameters
  | outside I us args np ctors cv caps ty s notMember notQuot constructors arity scope
      nested stored literal inst sort sameLevel =>
    exact .outside I us args np ctors cv caps ty s notMember notQuot constructors arity scope
      nested stored literal inst sort sameLevel

theorem PinsLiteral.toLiteral {fe : FEnv} {d : Nat} {M : TargetMajor}
    (h : PinsLiteral fe fe.env d M) :
    VLean.FamilySoundness.NestedLiteralMajors.PinsLiteral fe d M := by
  intro hn
  obtain ⟨typed, cv, caps, found, arity, shows, spine⟩ := h hn
  exact ⟨fun a ha => let ⟨ty, ht⟩ := typed a ha; ⟨ty, ht.toLiteral⟩,
    cv, caps, found, arity, shows, spine.toSpineTyped⟩

theorem AliasPair.toLiteral {env : Env} {N C : Name} (h : AliasPair env N C) :
    VLean.FamilySoundness.NestedAliasCompare.AliasPair env N C :=
  ⟨h.ne, h.notZero, h.alias, h.family, h.sameSort⟩

theorem ParamPairLit.toLiteral {env : Env} {absM : ConLeche.Expr → ConLeche.Expr}
    {pfvs : List ConLeche.Expr} {a b : ConLeche.Expr} (h : ParamPairLit env absM pfvs a b) :
    VLean.FamilySoundness.NestedAliasCompare.ParamPairLit env absM pfvs a b := by
  obtain ⟨ha, hb, hfa, hfb, eq⟩ := h
  refine ⟨ha, hb, hfa, hfb, ?_⟩
  rcases eq with eq | ⟨N, C, pair, hat⟩
  · exact .inl eq
  · exact .inr ⟨N, C, pair.toLiteral, hat⟩

theorem PairsLit.toLiteral {env : Env} {absM : ConLeche.Expr → ConLeche.Expr}
    {pfvs : List ConLeche.Expr} {as bs : List ConLeche.Expr} (h : PairsLit env absM pfvs as bs) :
    VLean.FamilySoundness.NestedAliasCompare.PairsLit env absM pfvs as bs := by
  induction as generalizing bs with
  | nil =>
    have empty : bs = [] := List.length_eq_zero_iff.mp h.1.symm
    subst empty
    exact .nil
  | cons a as ih =>
    cases bs with
    | nil => simp [PairsLit] at h
    | cons b bs =>
      apply VLean.FamilySoundness.NestedAliasCompare.PairsLit.cons
      · exact (h.2 0 a b rfl rfl).toLiteral
      · apply ih
        refine ⟨by simpa using h.1, ?_⟩
        intro i a' b' ha hb
        exact h.2 (i+1) a' b' (by simpa using ha) (by simpa using hb)

theorem KeyMatch.toLiteral {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr}
    {M : TargetMajor} {us : List ConLeche.Level} {ds : List ConLeche.Expr}
    (h : KeyMatch env p formerTys M us ds) :
    VLean.FamilySoundness.NestedLiteralMatching.KeyMatchLiteral env p formerTys M us ds :=
  ⟨h.1, h.2.toLiteral⟩

theorem fieldRelB_eq (n : Nat) : ∀ (k : Nat) (a b : ConLeche.Expr),
    fieldRelB n k a b = VLean.FamilySoundness.NestedPublicRows.fieldRelB n k a b
  | 0, _, _ => rfl
  | k+1, a, b => by
    cases a <;> cases b <;>
      simp only [fieldRelB, VLean.FamilySoundness.NestedPublicRows.fieldRelB, fieldRelB_eq n k]

theorem teleRelB_eq : ∀ (ss : List (Option (Nat × Nat))) (a b : ConLeche.Expr),
    teleRelB ss a b = VLean.FamilySoundness.NestedPublicRows.teleRelB ss a b
  | [], _, _ => rfl
  | s::ss, a, b => by
    cases a <;> cases b <;>
      simp only [teleRelB, VLean.FamilySoundness.NestedPublicRows.teleRelB, teleRelB_eq ss]
    cases s with
    | none => rfl
    | some pair => cases pair; simp only [fieldRelB_eq]

theorem RowP.toLiteral {p : BlockShape} {g : ClassGen} {rd : ClassRead} {c : Nat}
    {x : ClassCtor} {e : NestCtorNf} (h : RowP p g rd c x e) :
    VLean.FamilySoundness.NestedPublicRows.RowP p g rd c x e := by
  refine ⟨h.ctor, ?_, h.kinds, h.leaf⟩
  rw [← teleRelB_eq]
  exact h.tele

theorem RowMatch.toLiteral {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr}
    {g : ClassGen} {x : ClassCtor} {e : NestCtorNf} (h : RowMatch env p formerTys g x e) :
    VLean.FamilySoundness.NestedPublicRows.RowMatchLiteral env p formerTys g x e := by
  intro i t tele hk
  obtain ⟨bs, l, us, hat, head, key⟩ := h i t tele hk
  exact ⟨bs, l, us, hat, head, key.toLiteral⟩

theorem RowOK.publicRows {env : Env} {p : BlockShape} {g : ClassGen} {rd : ClassRead}
    {Ms : List TargetMajor} {e : NestCtorNf} (h : RowOK env p g rd Ms e) :
    VLean.FamilySoundness.NestedPublicRowsRename.RowOK env p (p.formers.map (·.type)) g rd e := by
  intro c x hx he
  obtain ⟨row, leaf⟩ := h.2 c x hx he
  exact ⟨row.toLiteral, leaf.toLiteral⟩

open VLean.TermAdmission.PublicRename VLean.FamilySoundness.NestedGeneratorRename
  VLean.FamilySoundness.NestedPublicRowsRename VLean.FamilySoundness.NestedLiteralWalkRename
  VLean.FamilySoundness.NestedLiteralMatching in
theorem RowOK.renameLiteral {env env' : Env} {p : BlockShape} {g : ClassGen} {rd : ClassRead}
    {Ms : List TargetMajor} {e : NestCtorNf} (h : RowOK env p g rd Ms e)
    (c : Name → Name) (inj : Function.Injective c) (hanon : c .anonymous = .anonymous)
    (hnat : NatAvoid c env) (aliases : AliasLookups c env env') :
    (∀ M ∈ Ms.map (renameTargetMajor c id), M.ctors.any (·.1.name == (renameNf c e).ctor) = true →
      KeyMatchLiteral env' (renameBlockShape c p) ((renameBlockShape c p).formers.map (·.type))
        M (renameNf c e).lvls (renameNf c e).ds) ∧
    VLean.FamilySoundness.NestedPublicRowsRename.RowOK env' (renameBlockShape c p)
      ((renameBlockShape c p).formers.map (·.type)) (renameClassGen c id g)
      (renameClassRead c rd) (renameNf c e) := by
  have formers : (renameBlockShape c p).formers.map (·.type) =
      (p.formers.map (·.type)).map (renameExpr c id) := by
    simp [BlockShape.formers, renameBlockShape, renameMemberShape, renameConstantVal,
      List.map_map, Function.comp_def]
  have eqNames (a b : Name) : (c a == c b) = (a == b) :=
    Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, inj.eq_iff])
  constructor
  · intro M mapped has
    obtain ⟨M, mem, rfl⟩ := List.mem_map.mp mapped
    have has' : M.ctors.any (·.1.name == e.ctor) = true := by
      simpa only [renameTargetMajor, renameNf, List.any_map, renameConstantVal,
        Function.comp_def, eqNames] using has
    have key := keyMatchLiteral_rename c inj hnat aliases (shapeNames_rename c p)
      (h.1 M mem has').toLiteral
    rw [formers]
    exact key
  · rw [formers]
    exact VLean.FamilySoundness.NestedPublicRowsRename.rowOK_rename c inj hanon hnat aliases
      (shapeNames_rename c p) h.publicRows

end VLean.Core.Families.Nested.PublicCheck
