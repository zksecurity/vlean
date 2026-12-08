import Proof.Families.NestedPublicStageCertificate
import Spec.Rules.Families.NestedPublicRelaxedCertificate

/-!
# The relaxed certificate's classes, decided

`majorLitB` decides `MajorLiteral` (con-leche's `targetMajorOf` as a finite reading) of a class key
against its recorded major, and `pinsAtB` decides `PinsAt` through the stage producers. The recorded
major is compared field by field, with no recorded rows (the witness's classes carry none: the walked
data enters through the generator's data matrix).
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRelaxedClasses
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested.PublicCheck
open VLean.FamilySoundness.NestedPublicStageCertificate VLean.FamilySoundness.NestedPublicInferCertificate
  VLean.FamilySoundness.NestedDecodeView VLean.FamilySoundness.NestedViewCertificate

/-- A recorded major equals an expected one, field by field, with no rows. -/
def majorEqB (M N : ConLeche.TargetMajor) : Bool :=
  M.ind == N.ind && M.lvls == N.lvls && M.ds == N.ds && M.nPc == N.nPc && M.nIdx == N.nIdx &&
    M.ctors == N.ctors && M.member == N.member && M.nfs.isEmpty && M.pfvs == N.pfvs

theorem majorEqB_sound {M N : ConLeche.TargetMajor} (hN : N.nfs = []) (h : majorEqB M N = true) : M = N := by
  obtain ⟨a, b, c, d, e, f, g, i, j⟩ := M
  obtain ⟨a', b', c', d', e', f', g', i', j'⟩ := N
  simp only [majorEqB, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  simp only at hN
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 hN
  rfl

def memberMajor (p : ConLeche.BlockShape) (params : List ConLeche.Expr) (key : ConLeche.ClassKey)
    (m : ConLeche.MemberShape) (t : Nat) : ConLeche.TargetMajor :=
  { ind := key.ind, lvls := key.lvls, ds := params.take p.nP, nPc := p.nP, nIdx := m.nIdx,
    ctors := m.ctors, member := some t, pfvs := params }

def outsideMajor (params : List ConLeche.Expr) (key : ConLeche.ClassKey) (np nIdx : Nat)
    (ctors : List (ConLeche.ConstantVal × Nat)) : ConLeche.TargetMajor :=
  { ind := key.ind, lvls := key.lvls, ds := key.ds.take np, nPc := np, nIdx := nIdx,
    ctors := ctors, member := none, pfvs := params }

def majorLitB (fe : ConLeche.FEnv) (p : ConLeche.BlockShape) (params : List ConLeche.Expr)
    (key : ConLeche.ClassKey) (M : ConLeche.TargetMajor) : Bool :=
  match p.memberNames.findIdx? (· == key.ind) with
  | some t =>
    match p.members[t]? with
    | some m =>
      key.lvls == p.lps.map .param && key.ds.take p.nP == params.take p.nP &&
        majorEqB M (memberMajor p params key m t)
    | none => false
  | none =>
    key.ind != ConLeche.quotName &&
    match ConLeche.targetCtorsOf fe key.ind with
    | some (np, ctors) =>
      (key.ds.take np).length == np &&
      (key.ds.take np).all (fun x => x.bvarB == 0 && x.fvarB ≤ p.nP) &&
      (key.ds.take np).any (fun x => x.nestOcc p.memberNames 0 0) &&
      match fe.find? key.ind with
      | some (.indInfo cv _) =>
        !ConLeche.formerDefHeaded cv &&
        match ConLeche.instPisWith (key.ds.take np) (cv.type.instantiateLevelParams cv.levelParams key.lvls) with
        | some ty =>
          match ty.piBinders.2 with
          | .sort s =>
            ConLeche.Level.isEquiv s p.resSort == some true &&
              majorEqB M (outsideMajor params key np ty.piBinders.1.length ctors)
          | _ => false
        | none => false
      | _ => false
    | none => false

theorem majorLitB_sound {fe : ConLeche.FEnv} {p : ConLeche.BlockShape} {params : List ConLeche.Expr}
    {key : ConLeche.ClassKey} {M : ConLeche.TargetMajor} (h : majorLitB fe p params key M = true) :
    MajorLiteral fe p params key M := by
  obtain ⟨I, us, args⟩ := key
  unfold majorLitB at h
  cases hf : p.memberNames.findIdx? (· == I) with
  | some t =>
    simp only [hf] at h
    cases hm : p.members[t]? with
    | none => simp [hm] at h
    | some m =>
      simp only [hm, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have := majorEqB_sound (N := memberMajor p params ⟨I, us, args⟩ m t) rfl h3
      subst this
      exact .member I us args t m hf hm h1 h2
  | none =>
    simp only [hf, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨hq, h⟩ := h
    cases hc : ConLeche.targetCtorsOf fe I with
    | none => simp [hc] at h
    | some q =>
      obtain ⟨np, ctors⟩ := q
      simp only [hc, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      cases hs : fe.find? I with
      | none => simp [hs] at h4
      | some ci =>
        cases ci <;> simp only [hs] at h4 <;> try (simp at h4; done)
        case indInfo cv caps =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h4
          obtain ⟨h5, h6⟩ := h4
          cases hi : ConLeche.instPisWith (args.take np) (cv.type.instantiateLevelParams cv.levelParams us) with
          | none => simp [hi] at h6
          | some ty =>
            simp only [hi] at h6
            cases hty : ty.piBinders.2 with
            | sort s =>
              simp only [hty, Bool.and_eq_true, beq_iff_eq] at h6
              have := majorEqB_sound (N := outsideMajor params ⟨I, us, args⟩ np ty.piBinders.1.length ctors) rfl h6.2
              subst this
              exact .outside I us args np ctors cv caps ty s hf hq hc h1
                (by simpa using h2) (by simpa using h3) hs h5 hi hty h6.1
            | _ => simp [hty] at h6

/-- A class's pins, decided through the stage's producers. -/
def pinsAtB (natSlot strSlot : Option Nat) (b : StageBundle) (nfuel ifuel : Nat) (fe : ConLeche.FEnv)
    (d : Nat) (M : ConLeche.TargetMajor) : Bool :=
  M.member.isSome ||
    ((M.ds.all fun a => (inferAtTypeG natSlot strSlot b.stage b.view b.formals nfuel ifuel d a).isSome) &&
      match fe.find? M.ind with
      | some (.indInfo cv _) =>
        M.lvls.length == cv.levelParams.length && !ConLeche.formerDefHeaded cv &&
          spineAtGB natSlot strSlot b.stage b.view b.formals nfuel ifuel d
            (cv.type.instantiateLevelParams cv.levelParams M.lvls) M.ds
      | _ => false)

section Sound
variable {source : Environment} (natSlot strSlot : Option Nat)
  (natEntry : ∀ s, natSlot = some s → ∃ x : NatEntry source, x.slot = s)
  (strEntry : ∀ s, strSlot = some s → ∃ x : StringEntry source, x.slot = s)
  {b : StageBundle} (heads : HeadSupport b.stage b.view) (nfuel ifuel : Nat)

include natEntry strEntry heads in
theorem pinsAtB_sound {fe : ConLeche.FEnv} {d : Nat} {M : ConLeche.TargetMajor}
    (h : pinsAtB natSlot strSlot b nfuel ifuel fe d M = true) : PinsAt source b fe d M := by
  intro hm
  simp only [pinsAtB, Bool.or_eq_true] at h
  rcases h with h | h
  · simp [hm] at h
  · simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨fun a ha => ?_, ?_⟩
    · cases hq : inferAtTypeG natSlot strSlot b.stage b.view b.formals nfuel ifuel d a with
      | none => have := h1 a ha; rw [hq] at this; simp at this
      | some ty => exact ⟨ty, inferAtTypeG_sound natSlot strSlot natEntry strEntry heads nfuel ifuel d a ty hq⟩
    · cases hs : fe.find? M.ind with
      | none => simp [hs] at h2
      | some ci =>
        cases ci <;> simp only [hs] at h2 <;> try (simp at h2; done)
        case indInfo cv caps =>
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
          exact ⟨cv, caps, rfl, h2.1.1, h2.1.2,
            spineAtGB_sound natSlot strSlot natEntry strEntry heads nfuel ifuel d _ _ h2.2⟩

end Sound

end VLean.FamilySoundness.NestedRelaxedClasses
