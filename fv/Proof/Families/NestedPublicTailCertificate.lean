import Spec.Rules.Families.NestedPublicRelaxedCertificate
import Proof.Families.NestedPublicStreamCertificate

/-! Finite positive readings for the stream and projection fields of the
raw certificate. Literal support and head support come from the source
validation; no checker operation is called. -/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicTailCertificate
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested.PublicCheck
open VLean.FamilySoundness.NestedDecodeView VLean.FamilySoundness.NestedViewCertificate
open VLean.FamilySoundness.NestedPublicInferCertificate
open VLean.FamilySoundness.NestedPublicStreamCertificate

def resolvesAtB (natSlot strSlot : Option Nat) (view : ConLeche.Env) : ConLeche.Expr → Bool
  | .sort _ | .bvar _ => true
  | .const c _ => (view.find? c).isSome
  | .app a b | .lam a b | .forallE a b =>
      resolvesAtB natSlot strSlot view a && resolvesAtB natSlot strSlot view b
  | .letE t v b => resolvesAtB natSlot strSlot view t &&
      resolvesAtB natSlot strSlot view v && resolvesAtB natSlot strSlot view b
  | .proj c _ e => (view.find? c).isSome && resolvesAtB natSlot strSlot view e
  | .lit (.natVal _) => natSlot.isSome
  | .lit (.strVal _) => strSlot.isSome
  | .fvar _ _ => false

theorem resolvesAtB_sound {source : Environment} (natSlot strSlot : Option Nat)
    (natEntry : ∀ s, natSlot = some s → ∃ x : NatEntry source, x.slot = s)
    (strEntry : ∀ s, strSlot = some s → ∃ x : StringEntry source, x.slot = s)
    (view : ConLeche.Env) : ∀ e, resolvesAtB natSlot strSlot view e = true → ResolvesAt source view e
  | .sort u, _ => .sort u
  | .bvar i, _ => .bvar i
  | .const c us, h => by
      obtain ⟨ci, hit⟩ := Option.isSome_iff_exists.mp h
      exact .const c us ci hit
  | .app a b, h => by
      obtain ⟨ha, hb⟩ := by simpa only [resolvesAtB, Bool.and_eq_true] using h
      exact .app (resolvesAtB_sound natSlot strSlot natEntry strEntry view a ha)
        (resolvesAtB_sound natSlot strSlot natEntry strEntry view b hb)
  | .lam a b, h => by
      obtain ⟨ha, hb⟩ := by simpa only [resolvesAtB, Bool.and_eq_true] using h
      exact .lam (resolvesAtB_sound natSlot strSlot natEntry strEntry view a ha)
        (resolvesAtB_sound natSlot strSlot natEntry strEntry view b hb)
  | .forallE a b, h => by
      obtain ⟨ha, hb⟩ := by simpa only [resolvesAtB, Bool.and_eq_true] using h
      exact .pi (resolvesAtB_sound natSlot strSlot natEntry strEntry view a ha)
        (resolvesAtB_sound natSlot strSlot natEntry strEntry view b hb)
  | .letE t v b, h => by
      obtain ⟨⟨ht, hv⟩, hb⟩ := by simpa only [resolvesAtB, Bool.and_eq_true] using h
      exact .letE (resolvesAtB_sound natSlot strSlot natEntry strEntry view t ht)
        (resolvesAtB_sound natSlot strSlot natEntry strEntry view v hv)
        (resolvesAtB_sound natSlot strSlot natEntry strEntry view b hb)
  | .proj c i e, h => by
      obtain ⟨hc, he⟩ := by simpa only [resolvesAtB, Bool.and_eq_true] using h
      obtain ⟨ci, hit⟩ := Option.isSome_iff_exists.mp hc
      exact .proj c i e ci hit (resolvesAtB_sound natSlot strSlot natEntry strEntry view e he)
  | .lit (.natVal v), h => by
      obtain ⟨slot, hs⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨entry, he⟩ := natEntry slot hs
      exact .nat v entry.slot entry.provider entry.type entry.address entry.stored entry.support
  | .lit (.strVal v), h => by
      obtain ⟨slot, hs⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨entry, he⟩ := strEntry slot hs
      exact .string v entry.slot entry.provider entry.type entry.address entry.stored entry.support
  | .fvar _ _, h => by contradiction

def projectionAtB (natSlot strSlot : Option Nat) (view : ConLeche.Env) (t : ConLeche.ProjTable) : Bool :=
  t.bodies.size == t.numFields && (t.bodies.toList.all fun b =>
    !b.hasFvar && b.allLevelParamsDefined t.levelParams &&
      b.looseBVarsBounded (t.numParams + 1) && resolvesAtB natSlot strSlot view b) &&
    (view.find? t.structName).isSome

theorem projectionAtB_sound {source : Environment} (natSlot strSlot : Option Nat)
    (natEntry : ∀ s, natSlot = some s → ∃ x : NatEntry source, x.slot = s)
    (strEntry : ∀ s, strSlot = some s → ∃ x : StringEntry source, x.slot = s)
    {view : ConLeche.Env} {t : ConLeche.ProjTable}
    (h : projectionAtB natSlot strSlot view t = true) : ProjectionAt source view t := by
  simp only [projectionAtB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  refine ⟨h.1.1, ?_, h.2⟩
  intro b hb
  obtain ⟨⟨⟨hf, hp⟩, hs⟩, hr⟩ := h.1.2 b hb
  exact ⟨hf, hp, hs, resolvesAtB_sound natSlot strSlot natEntry strEntry view b hr⟩

def streamDomainsB (natSlot strSlot : Option Nat) (b : StageBundle) (nfuel tfuel n : Nat)
    (sfvs gfvs : List ConLeche.Expr) : Bool :=
  (List.range n).all fun j =>
    match sfvs[j]?, gfvs[j]? with
    | some x, some y => streamCompareAtB natSlot strSlot b.stage b.view b.formals nfuel tfuel j
        x.fvarTypeD y.fvarTypeD
    | _, _ => false

def recTypeAtB (natSlot strSlot : Option Nat) (b : StageBundle) (nfuel tfuel : Nat)
    (lps : List ConLeche.Name) (n : Nat) (s g : ConLeche.Expr) : Bool :=
  s.looseBVarsBounded 0 && !s.hasFvar && !g.hasFvar && s.allLevelParamsDefined lps &&
    (match inferAtTypeG natSlot strSlot b.stage b.view b.formals nfuel tfuel 0 s with
      | some (.sort _) => true | _ => false) &&
    match ConLeche.openPisAtFvars n s 0, ConLeche.openPisAtFvars n g 0 with
    | some (sfvs, sr), some (gfvs, gr) =>
      streamDomainsB natSlot strSlot b nfuel tfuel n sfvs gfvs &&
        streamCompareAtB natSlot strSlot b.stage b.view b.formals nfuel tfuel n sr gr
    | _, _ => false

def ruleAgreeAtB (natSlot strSlot : Option Nat) (b : StageBundle) (nfuel tfuel : Nat)
    (lps : List ConLeche.Name) (s g : ConLeche.Expr) : Bool :=
  s.looseBVarsBounded 0 && !s.hasFvar && !g.hasFvar && s.allLevelParamsDefined lps &&
    match inferAtTypeG natSlot strSlot b.stage b.view b.formals nfuel tfuel 0 s,
        inferAtTypeG natSlot strSlot b.stage b.view b.formals nfuel tfuel 0 g with
    | some ts, some tg =>
      streamCompareAtB natSlot strSlot b.stage b.view b.formals nfuel tfuel 0 ts tg &&
        streamCompareAtB natSlot strSlot b.stage b.view b.formals nfuel tfuel 0 s g
    | _, _ => false

section Sound
variable {source : Environment} (natSlot strSlot : Option Nat)
  (natEntry : ∀ s, natSlot = some s → ∃ x : NatEntry source, x.slot = s)
  (strEntry : ∀ s, strSlot = some s → ∃ x : StringEntry source, x.slot = s)
  {b : StageBundle} (heads : HeadSupport b.stage b.view) (nfuel tfuel : Nat)

include natEntry strEntry heads in
theorem streamDomainsB_sound {n : Nat} {sfvs gfvs : List ConLeche.Expr}
    (h : streamDomainsB natSlot strSlot b nfuel tfuel n sfvs gfvs = true) :
    ∀ j, j < n → ∃ x y, sfvs[j]? = some x ∧ gfvs[j]? = some y ∧
      b.streamCompare source j x.fvarTypeD y.fvarTypeD := by
  intro j hj
  have hit := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  cases hx : sfvs[j]? with
  | none => simp [hx] at hit
  | some x =>
    cases hy : gfvs[j]? with
    | none => simp [hx, hy] at hit
    | some y =>
      rw [hx, hy] at hit
      exact ⟨x, y, rfl, rfl, streamCompareAtB_sound natSlot strSlot natEntry strEntry heads nfuel tfuel j hit⟩

include natEntry strEntry heads in
theorem recTypeAtB_sound {lps : List ConLeche.Name} {n : Nat} {s g : ConLeche.Expr}
    (h : recTypeAtB natSlot strSlot b nfuel tfuel lps n s g = true) :
    RecTypeAt source b lps n s g := by
  unfold recTypeAtB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hs, hf⟩, hg⟩, hp⟩, ht⟩, ho⟩ := h
  refine ⟨⟨hs, hf, hg, hp⟩, ?_, ?_⟩
  · cases hi : inferAtTypeG natSlot strSlot b.stage b.view b.formals nfuel tfuel 0 s with
    | none => simp [hi] at ht
    | some ty =>
      cases ty <;> simp only [hi] at ht <;> try contradiction
      case sort u =>
        exact ⟨u, inferAtTypeG_sound natSlot strSlot natEntry strEntry heads nfuel tfuel 0 s _ hi⟩
  · cases hs : ConLeche.openPisAtFvars n s 0 with
    | none => simp [hs] at ho
    | some sp =>
      cases hg : ConLeche.openPisAtFvars n g 0 with
      | none => simp [hs, hg] at ho
      | some gp =>
        obtain ⟨sfvs, sr⟩ := sp
        obtain ⟨gfvs, gr⟩ := gp
        rw [hs, hg] at ho
        obtain ⟨hd, hr⟩ := by simpa only [Bool.and_eq_true] using ho
        exact ⟨sfvs, sr, gfvs, gr, rfl, rfl,
          streamDomainsB_sound natSlot strSlot natEntry strEntry heads nfuel tfuel hd,
          streamCompareAtB_sound natSlot strSlot natEntry strEntry heads nfuel tfuel n hr⟩

include natEntry strEntry heads in
theorem ruleAgreeAtB_sound {lps : List ConLeche.Name} {s g : ConLeche.Expr}
    (h : ruleAgreeAtB natSlot strSlot b nfuel tfuel lps s g = true) :
    RuleAgreeAt source b lps s g := by
  unfold ruleAgreeAtB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hs, hf⟩, hg⟩, hp⟩, ht⟩ := h
  refine ⟨⟨hs, hf, hg, hp⟩, ?_⟩
  cases hts : inferAtTypeG natSlot strSlot b.stage b.view b.formals nfuel tfuel 0 s with
  | none => simp [hts] at ht
  | some ts =>
    cases htg : inferAtTypeG natSlot strSlot b.stage b.view b.formals nfuel tfuel 0 g with
    | none => simp [hts, htg] at ht
    | some tg =>
      rw [hts, htg] at ht
      obtain ⟨hc, he⟩ := by simpa only [resolvesAtB, Bool.and_eq_true] using ht
      exact ⟨ts, tg,
        inferAtTypeG_sound natSlot strSlot natEntry strEntry heads nfuel tfuel 0 s _ hts,
        inferAtTypeG_sound natSlot strSlot natEntry strEntry heads nfuel tfuel 0 g _ htg,
        streamCompareAtB_sound natSlot strSlot natEntry strEntry heads nfuel tfuel 0 hc,
        streamCompareAtB_sound natSlot strSlot natEntry strEntry heads nfuel tfuel 0 he⟩

end Sound
end VLean.FamilySoundness.NestedPublicTailCertificate
