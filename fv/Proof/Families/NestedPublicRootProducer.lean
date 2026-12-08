import Proof.Families.NestedPublicWalkProducer

/-!
# The finite producer of the public root frame and the outside seeds

`rootCertB` produces `RootCertAt` for a block's members and `seedB` produces `SeedCertAt` for an outside
class's seed, from the walk producer `ctorsP`/`teleP`/`frameP` and the stage's field producers
(`fieldsAtB`). Each returns the constructor rows its walks record; soundness: a successful run whose
rows satisfy `P` gives the certificate. The walk's fuel indices are chosen by the caller (`nsel` for the
root's member walks, `m` for the field telescopes, `n` for a seed) and checked against con-leche's
`whnfWalkFuel` bounds. No checker operation is evaluated.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicRootProducer
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested.PublicCheck
open VLean.FamilySoundness.NestedPublicWalkDecide VLean.FamilySoundness.NestedPublicNormalCertificate
  VLean.FamilySoundness.NestedPublicStageCertificate VLean.FamilySoundness.NestedDecodeView
  VLean.FamilySoundness.NestedPublicInferCertificate VLean.FamilySoundness.NestedViewCertificate
  VLean.FamilySoundness.NestedPublicWalkProducer

/-- Run a producer over a list, concatenating its rows. -/
def collect {α : Type} (f : α → Option (List ConLeche.NestCtorNf)) :
    List α → Option (List ConLeche.NestCtorNf)
  | [] => some []
  | a :: l =>
    match f a with
    | some r1 =>
      match collect f l with
      | some r2 => some (r1 ++ r2)
      | none => none
    | none => none

theorem collect_sound {α : Type} {f : α → Option (List ConLeche.NestCtorNf)} :
    ∀ {l : List α} {rows : List ConLeche.NestCtorNf}, collect f l = some rows →
      ∀ a ∈ l, ∃ r, f a = some r ∧ ∀ x ∈ r, x ∈ rows
  | [], rows, h, a, ha => by simp at ha
  | b :: l, rows, h, a, ha => by
    simp only [collect] at h
    cases hf : f b with
    | none => simp [hf] at h
    | some r1 =>
      cases hc : collect f l with
      | none => simp [hf, hc] at h
      | some r2 =>
        simp only [hf, hc, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp ha with rfl | hl
        · exact ⟨r1, hf, fun x hx => List.mem_append_left _ hx⟩
        · obtain ⟨r, hr, hs⟩ := collect_sound hc a hl
          exact ⟨r, hr, fun x hx => List.mem_append_right _ (hs x hx)⟩

variable (C : Cfg)

/-! ## The root's constructor fields -/

def absCtorB (c : ConLeche.ConstantVal × Nat) (nf : ConLeche.Expr) : Bool :=
  nf.allLevelParamsDefined C.ctx.lps &&
  match ConLeche.openPisAtFvars c.2 nf (C.ctx.hiAt 0) with
  | some (xs, _) =>
    fieldsAtB C.natSlot C.strSlot C.stage C.view C.ps C.nfuel C.ifuel
      (ConLeche.Level.isEquiv C.ctx.sort .zero == some true) false C.ctx.sort (C.ctx.hiAt 0) xs []
  | none => false

section Sound
variable {source : Environment}
  (natEntry : ∀ s, C.natSlot = some s → ∃ x : NatEntry source, x.slot = s)
  (strEntry : ∀ s, C.strSlot = some s → ∃ x : StringEntry source, x.slot = s)
  (heads : HeadSupport C.stage C.view) (P : ConLeche.NestCtorNf → Prop)

include natEntry strEntry heads in
theorem absCtorB_sound {c : ConLeche.ConstantVal × Nat} {nf : ConLeche.Expr}
    (h : absCtorB C c nf = true) : AbsCtorAt source C.stage C.ps C.view C.ctx c nf := by
  unfold absCtorB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  cases ho : ConLeche.openPisAtFvars c.2 nf (C.ctx.hiAt 0) with
  | none => simp [ho] at h2
  | some q =>
    obtain ⟨xs, rest⟩ := q
    simp only [ho] at h2
    exact ⟨h1, xs, rest, ho, fieldsAtB_sound C.natSlot C.strSlot natEntry strEntry heads C.nfuel C.ifuel h2⟩

end Sound

def rootTeleB (gas m : Nat) (holes : List ConLeche.Expr) (ctor : ConLeche.ConstantVal × Nat) :
    Option (List ConLeche.NestCtorNf) :=
  match ConLeche.nestCrest C.ctx.names (C.ctx.lps.map .param) C.ctx.params holes
      (ctor.1.type.instantiateLevelParams ctor.1.levelParams (C.ctx.lps.map .param)) with
  | some crest =>
    match teleP C gas m [] [] (C.ctx.hiAt 0) ctor.2 0 crest with
    | some (_, nds, cur, rows) =>
      if absCtorB C ctor (ConLeche.closeTelescope nds (C.ctx.hiAt 0) cur) = true then some rows else none
    | none => none
  | none => none

section Sound2
variable {source : Environment}
  (natEntry : ∀ s, C.natSlot = some s → ∃ x : NatEntry source, x.slot = s)
  (strEntry : ∀ s, C.strSlot = some s → ∃ x : StringEntry source, x.slot = s)
  (heads : HeadSupport C.stage C.view) (P : ConLeche.NestCtorNf → Prop)

include natEntry strEntry heads in
theorem rootTeleB_sound {gas m : Nat} {holes : List ConLeche.Expr}
    {ctor : ConLeche.ConstantVal × Nat} {rows : List ConLeche.NestCtorNf}
    (h : rootTeleB C gas m holes ctor = some rows) (hr : ∀ r ∈ rows, P r) :
    RootTeleAt source C.stage C.ps C.view P C.ctx holes ctor := by
  unfold rootTeleB at h
  cases hc : ConLeche.nestCrest C.ctx.names (C.ctx.lps.map .param) C.ctx.params holes
      (ctor.1.type.instantiateLevelParams ctor.1.levelParams (C.ctx.lps.map .param)) with
  | none => simp [hc] at h
  | some crest =>
    simp only [hc] at h
    cases ht : teleP C gas m [] [] (C.ctx.hiAt 0) ctor.2 0 crest with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨ks, nds, cur, r1⟩ := q
      simp only [ht] at h
      split at h
      · rename_i hab
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨crest, m, ks, nds, cur, hc,
          (walkP_sound C natEntry strEntry heads P gas).2.1 m [] [] (C.ctx.hiAt 0) ctor.2 0 crest ks nds cur
            r1 ht hr,
          absCtorB_sound C natEntry strEntry heads hab⟩
      · simp at h

end Sound2

/-! ## The root frame -/

/-- The fuel index fits each constructor's crest. -/
def walkBoundB (p : ConLeche.BlockShape) (params holes : List ConLeche.Expr) (n : Nat)
    (cs : List (ConLeche.ConstantVal × Nat)) : Bool :=
  cs.all fun x =>
    match ConLeche.nestCrest p.memberNames (p.lps.map .param) params holes
        (x.1.type.instantiateLevelParams x.1.levelParams (p.lps.map .param)) with
    | some crest => decide (n ≤ ConLeche.whnfWalkFuel crest)
    | none => true

def rootCertB (gas m : Nat) (nsel : List (ConLeche.ConstantVal × Nat) → Nat)
    (p : ConLeche.BlockShape) (params holes : List ConLeche.Expr) :
    Option (List ConLeche.NestCtorNf) :=
  match p.formers.head? with
  | some cv =>
    match ConLeche.openPisAtFvars p.nP cv.type 0 with
    | some (ps0, _) =>
      if ps0 = params ∧ ConLeche.nestHoles C.ctx = some holes ∧
          (p.memberCtors.all fun cs => cs.all fun x => ConLeche.nestUniformOk C.ctx x.1) = true ∧
          (p.memberCtors.all fun cs => walkBoundB p params holes (nsel cs) cs) = true then
        match collect (fun cs => ctorsP C gas (nsel cs) [] [] (C.ctx.hiAt 0) (p.lps.map .param) params
            p.memberNames holes cs) p.memberCtors with
        | some r1 =>
          match collect (fun cs => collect (rootTeleB C gas m holes) cs) p.memberCtors with
          | some r2 => some (r1 ++ r2)
          | none => none
        | none => none
      else none
    | none => none
  | none => none

section Sound3
variable {source : Environment}
  (natEntry : ∀ s, C.natSlot = some s → ∃ x : NatEntry source, x.slot = s)
  (strEntry : ∀ s, C.strSlot = some s → ∃ x : StringEntry source, x.slot = s)
  (heads : HeadSupport C.stage C.view) (P : ConLeche.NestCtorNf → Prop)

include natEntry strEntry heads in
/-- **The root frame is produced**: a successful run whose rows satisfy `P` is a `RootCertAt`. -/
theorem rootCertB_sound {gas m : Nat} {nsel : List (ConLeche.ConstantVal × Nat) → Nat}
    {p : ConLeche.BlockShape} {params holes : List ConLeche.Expr} {rows : List ConLeche.NestCtorNf}
    (h : rootCertB C gas m nsel p params holes = some rows) (hr : ∀ r ∈ rows, P r) :
    RootCertAt source C.stage C.ps C.view P p C.ctx params holes := by
  unfold rootCertB at h
  cases hh : p.formers.head? with
  | none => simp [hh] at h
  | some cv =>
    simp only [hh] at h
    cases ho : ConLeche.openPisAtFvars p.nP cv.type 0 with
    | none => simp [ho] at h
    | some q =>
      obtain ⟨ps0, body⟩ := q
      simp only [ho] at h
      split at h
      · rename_i hc
        obtain ⟨c1, c2, c3, c4⟩ := hc
        cases hw : collect (fun cs => ctorsP C gas (nsel cs) [] [] (C.ctx.hiAt 0) (p.lps.map .param)
            params p.memberNames holes cs) p.memberCtors with
        | none => simp [hw] at h
        | some r1 =>
          cases hf : collect (fun cs => collect (rootTeleB C gas m holes) cs) p.memberCtors with
          | none => simp [hw, hf] at h
          | some r2 =>
            simp only [hw, hf, Option.some.injEq] at h
            subst h
            refine ⟨⟨cv, body, hh, by rw [ho, c1]⟩, c2, ?_, ?_, ?_⟩
            · intro cs hcs ctor hct
              exact List.all_eq_true.mp (List.all_eq_true.mp c3 cs hcs) ctor hct
            · intro cs hcs
              obtain ⟨r, hr1, hs⟩ := collect_sound hw cs hcs
              refine ⟨nsel cs, ?_, ?_⟩
              · intro x hx crest hcrest
                have := List.all_eq_true.mp (List.all_eq_true.mp c4 cs hcs) x hx
                simp only [hcrest, decide_eq_true_eq] at this
                exact this
              · exact (walkP_sound C natEntry strEntry heads P gas).2.2.1 (nsel cs) [] []
                  (C.ctx.hiAt 0) _ _ _ _ cs r hr1 (fun x hx => hr x (List.mem_append_left _ (hs x hx)))
            · intro cs hcs ctor hct
              obtain ⟨r, hr1, hs⟩ := collect_sound hf cs hcs
              obtain ⟨r', hr2, hs2⟩ := collect_sound hr1 ctor hct
              exact rootTeleB_sound C natEntry strEntry heads P hr2
                (fun x hx => hr x (List.mem_append_right _ (hs _ (hs2 x hx))))
      · simp at h

end Sound3

/-! ## The seeds -/

def seedB (gas n : Nat) (s : ConLeche.NestKey × Nat) : Option (List ConLeche.NestCtorNf) :=
  match instLitOf C.ctx (C.ctx.hiAt 0) s.1 with
  | some _ =>
    if s.1.ds.length = s.2 ∧ n ≤ s.1.ds.foldl (fun a d => max a (ConLeche.whnfWalkFuel d)) ConLeche.fuelSlack then
      match grpTypes C.ctx (C.ctx.hiAt 0) s.1.lvls s.1.ds (s.1.cname :: ConLeche.nestFrameMates C.ctx s.1.cname) with
      | some grp => frameP C gas n [] [] s.1.lvls s.1.ds grp
      | none => none
    else none
  | none => none

section Sound4
variable {source : Environment}
  (natEntry : ∀ s, C.natSlot = some s → ∃ x : NatEntry source, x.slot = s)
  (strEntry : ∀ s, C.strSlot = some s → ∃ x : StringEntry source, x.slot = s)
  (heads : HeadSupport C.stage C.view) (P : ConLeche.NestCtorNf → Prop)

include natEntry strEntry heads in
/-- **An outside class's seed is produced.** -/
theorem seedB_sound {gas n : Nat} {s : ConLeche.NestKey × Nat} {rows : List ConLeche.NestCtorNf}
    (h : seedB C gas n s = some rows) (hr : ∀ r ∈ rows, P r) :
    SeedCertAt source C.stage C.ps C.view P C.ctx s := by
  unfold seedB at h
  cases hi : instLitOf C.ctx (C.ctx.hiAt 0) s.1 with
  | none => simp [hi] at h
  | some q =>
    obtain ⟨nI, cty⟩ := q
    simp only [hi] at h
    split at h
    · rename_i hc
      cases hg : grpTypes C.ctx (C.ctx.hiAt 0) s.1.lvls s.1.ds
          (s.1.cname :: ConLeche.nestFrameMates C.ctx s.1.cname) with
      | none => simp [hg] at h
      | some grp =>
        simp only [hg] at h
        have names := grpTypes_names hg
        have hhead : (grp.headD default).1 = s.1.cname := by
          cases grp with
          | nil => simp at names
          | cons a r => simpa using (List.cons.inj names).1
        exact ⟨nI, cty, n, grp, instLitOf_sound hi, hc.1,
          (walkP_sound C natEntry strEntry heads P gas).2.2.2 n [] [] _ _ grp rows h hr, hhead, hc.2⟩
    · simp at h

end Sound4

end VLean.FamilySoundness.NestedPublicRootProducer
