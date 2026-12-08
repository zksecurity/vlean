import Proof.Families.NestedPublicInferCertificate
import Spec.Rules.Families.NestedPublicRelaxedCertificate

/-! Finite producers for the public spine, key and field-sort readings. The
literal slots are data; their authenticated entries and stage head support
appear only in the soundness theorems. No checker operation is evaluated. -/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicStageCertificate
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested.PublicCheck
open VLean.FamilySoundness.NestedPublicInferCertificate
open VLean.FamilySoundness.NestedPublicCompareCertificate
open VLean.FamilySoundness.NestedDecodeView
open VLean.FamilySoundness.NestedViewCertificate

def spineAtGB (natSlot strSlot : Option Nat) (stage : Context) (view : ConLeche.Env)
    (ps : List ConLeche.Name) (nfuel fuel d : Nat) : ConLeche.Expr → List ConLeche.Expr → Bool
  | _, [] => true
  | .forallE dom body, a :: args =>
    match inferAtTypeG natSlot strSlot stage view ps nfuel fuel d a with
    | some ta => compareAtB stage view ps d ta dom &&
      spineAtGB natSlot strSlot stage view ps nfuel fuel d (body.instantiate1 a) args
    | none => false
  | _, _ :: _ => false

def keyAtB (natSlot strSlot : Option Nat) (stage : Context) (view : ConLeche.Env)
    (ps : List ConLeche.Name) (nfuel fuel : Nat) (ctx : ConLeche.NestCtx) (d : Nat)
    (C : ConLeche.Name) (us : List ConLeche.Level) (ds : List ConLeche.Expr) : Bool :=
  match ctx.find? C with
  | some (.indInfo cv _) => us.length == cv.levelParams.length && !ConLeche.formerDefHeaded cv &&
      spineAtGB natSlot strSlot stage view ps nfuel fuel d
        (cv.type.instantiateLevelParams cv.levelParams us) ds
  | _ => false

def fieldSortB (isProp large : Bool) (sort : ConLeche.Level)
    (idx : List ConLeche.Expr) (fv : ConLeche.Expr) (u : ConLeche.Level) : Bool :=
  if isProp then !large || (ConLeche.Level.isEquiv u .zero == some true || idx.contains fv)
  else ConLeche.Level.leq u sort == some true

theorem fieldSortB_sound {isProp large : Bool} {sort : ConLeche.Level}
    {idx : List ConLeche.Expr} {fv : ConLeche.Expr} {u : ConLeche.Level}
    (h : fieldSortB isProp large sort idx fv u = true) :
    FieldSortOk isProp large sort idx fv u := by
  cases isProp <;> cases large <;> simp_all [fieldSortB, FieldSortOk]

def fieldsAtB (natSlot strSlot : Option Nat) (stage : Context) (view : ConLeche.Env)
    (ps : List ConLeche.Name) (nfuel fuel : Nat) (isProp large : Bool) (sort : ConLeche.Level)
    (nP : Nat) (fvs idx : List ConLeche.Expr) : Bool :=
  fvs.zipIdx.all fun (fv, i) =>
    match inferAtTypeG natSlot strSlot stage view ps nfuel fuel (nP + i) fv.fvarTypeD with
    | some (.sort u) => fieldSortB isProp large sort idx fv u
    | _ => false

def ctorAtB (natSlot strSlot : Option Nat) (b : StageBundle) (nfuel fuel : Nat)
    (sh : ConLeche.BlockShape) (ms : ConLeche.MemberShape) (cvC : ConLeche.ConstantVal)
    (nF : Nat) : Bool :=
  ((do
    let .sort _ ← inferAtTypeG natSlot strSlot b.stage b.view b.formals nfuel fuel 0 cvC.type | none
    let (_, body) ← cvC.type.stripPis (sh.nP + nF)
    let (ps, rest) ← ConLeche.openPisAtFvars sh.nP cvC.type 0
    let (qs, _) ← ConLeche.openPisAtFvars sh.nP ms.cvT.type 0
    let (xs, resid) ← ConLeche.openPisAtFvars nF rest sh.nP
    pure (body.getAppFn == .const ms.cvT.name (sh.lps.map .param) &&
      body.getAppArgs.length == sh.nP + ms.nIdx &&
      body.getAppArgs.take sh.nP == ConLeche.structPsAt nF sh.nP &&
      ps == qs && resid.getAppFn == .const ms.cvT.name (sh.lps.map .param) &&
      resid.getAppArgs.take sh.nP == ps && resid.getAppArgs.length == sh.nP + ms.nIdx &&
      fieldsAtB natSlot strSlot b.stage b.view b.formals nfuel fuel sh.isProp sh.large sh.resSort
        sh.nP xs (resid.getAppArgs.drop sh.nP))) : Option Bool).getD false

section Sound
variable {source : Environment} (natSlot strSlot : Option Nat)
  (natEntry : ∀ s, natSlot = some s → ∃ x : NatEntry source, x.slot = s)
  (strEntry : ∀ s, strSlot = some s → ∃ x : StringEntry source, x.slot = s)
  {stage : Context} {view : ConLeche.Env} (heads : HeadSupport stage view)
  {ps : List ConLeche.Name} (nfuel fuel : Nat)

include natEntry strEntry heads in
theorem spineAtGB_sound (d : Nat) : ∀ (t : ConLeche.Expr) (args : List ConLeche.Expr),
    spineAtGB natSlot strSlot stage view ps nfuel fuel d t args = true →
      SpineAt source stage ps view d t args
  | _, [], _ => .nil _
  | .forallE dom body, a :: args, h => by
    simp only [spineAtGB] at h
    cases ht : inferAtTypeG natSlot strSlot stage view ps nfuel fuel d a with
    | none => simp [ht] at h
    | some ta =>
      simp only [ht, Bool.and_eq_true] at h
      exact .cons dom body a ta args
        (inferAtTypeG_sound natSlot strSlot natEntry strEntry heads nfuel fuel d a ta ht)
        (compareAtB_sound heads h.1)
        (spineAtGB_sound d _ _ h.2)
  | .bvar _, _ :: _, h | .fvar _ _, _ :: _, h | .sort _, _ :: _, h | .const _ _, _ :: _, h
  | .app _ _, _ :: _, h | .lam _ _, _ :: _, h | .letE _ _ _, _ :: _, h
  | .lit _, _ :: _, h | .proj _ _ _, _ :: _, h => by simp [spineAtGB] at h

include natEntry strEntry heads in
theorem keyAtB_sound {ctx : ConLeche.NestCtx} {d : Nat} {C : ConLeche.Name}
    {us : List ConLeche.Level} {ds : List ConLeche.Expr}
    (h : keyAtB natSlot strSlot stage view ps nfuel fuel ctx d C us ds = true) :
    KeyAt source stage ps view ctx d C us ds := by
  cases hit : ctx.find? C with
  | none => simp [keyAtB, hit] at h
  | some ci =>
    cases ci <;> simp only [keyAtB, hit] at h <;> try contradiction
    case indInfo cv caps =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      exact ⟨cv, caps, hit, h.1.1, h.1.2,
        spineAtGB_sound natSlot strSlot natEntry strEntry heads nfuel fuel d _ _ h.2⟩

include natEntry strEntry heads in
theorem fieldsAtB_sound {isProp large : Bool} {sort : ConLeche.Level} {nP : Nat}
    {fvs idx : List ConLeche.Expr}
    (h : fieldsAtB natSlot strSlot stage view ps nfuel fuel isProp large sort nP fvs idx = true) :
    FieldsAt source stage ps view isProp large sort nP fvs idx := by
  intro i fv hf
  have mem : (fv, i) ∈ fvs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hf
  have field := List.all_eq_true.mp h (fv, i) mem
  change (match inferAtTypeG natSlot strSlot stage view ps nfuel fuel (nP + i) fv.fvarTypeD with
    | some (.sort u) => fieldSortB isProp large sort idx fv u
    | _ => false) = true at field
  cases ht : inferAtTypeG natSlot strSlot stage view ps nfuel fuel (nP + i) fv.fvarTypeD with
  | none => simp [ht] at field
  | some ty =>
    cases ty <;> simp only [ht] at field <;> try contradiction
    case sort u =>
      exact ⟨u, inferAtTypeG_sound natSlot strSlot natEntry strEntry heads nfuel fuel _ _ _ ht,
        fieldSortB_sound field⟩

end Sound

theorem ctorAtB_sound {source : Environment} (natSlot strSlot : Option Nat)
    (natEntry : ∀ s, natSlot = some s → ∃ x : NatEntry source, x.slot = s)
    (strEntry : ∀ s, strSlot = some s → ∃ x : StringEntry source, x.slot = s)
    {b : StageBundle} (heads : HeadSupport b.stage b.view) (nfuel fuel : Nat)
    {sh : ConLeche.BlockShape} {ms : ConLeche.MemberShape} {cvC : ConLeche.ConstantVal} {nF : Nat}
    (h : ctorAtB natSlot strSlot b nfuel fuel sh ms cvC nF = true) :
    CtorCertAt source b sh ms cvC nF := by
  cases ht : inferAtTypeG natSlot strSlot b.stage b.view b.formals nfuel fuel 0 cvC.type with
  | none => simp [ctorAtB, ht] at h
  | some ty =>
    cases ty <;> simp only [ctorAtB, ht] at h <;> try contradiction
    case sort u =>
      cases hs : cvC.type.stripPis (sh.nP + nF) with
      | none => simp [hs] at h
      | some q =>
        obtain ⟨pre, body⟩ := q
        cases ho : ConLeche.openPisAtFvars sh.nP cvC.type 0 with
        | none => simp [hs, ho] at h
        | some q =>
          obtain ⟨ps, rest⟩ := q
          cases hf : ConLeche.openPisAtFvars sh.nP ms.cvT.type 0 with
          | none => simp [hs, ho, hf] at h
          | some q =>
            obtain ⟨qs, tbody⟩ := q
            cases hx : ConLeche.openPisAtFvars nF rest sh.nP with
            | none => simp [hs, ho, hf, hx] at h
            | some q =>
              obtain ⟨xs, resid⟩ := q
              simp only [hs, ho, hf, hx, bind, Option.bind, pure, Option.getD_some,
                Bool.and_eq_true, beq_iff_eq] at h
              obtain ⟨⟨⟨⟨⟨⟨⟨hhead, hlen⟩, hargs⟩, rfl⟩, rhead⟩, rargs⟩, rlen⟩, fields⟩ := h
              refine ⟨⟨u, inferAtTypeG_sound natSlot strSlot natEntry strEntry heads nfuel fuel _ _ _ ht⟩,
                ⟨pre, body, hs, hhead, hlen, hargs⟩,
                ⟨ps, rest, tbody, xs, resid, ho, hf, hx, rhead, rargs, rlen, ?_⟩⟩
              exact fieldsAtB_sound natSlot strSlot natEntry strEntry heads nfuel fuel fields

end VLean.FamilySoundness.NestedPublicStageCertificate
