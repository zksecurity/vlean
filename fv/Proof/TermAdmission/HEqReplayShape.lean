import Proof.TermAdmission.ListReplayShape
import Proof.TermAdmission.EqualityReuse
import Proof.TermAdmission.StructuralFamilyShape

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.ReservedHEqShape
open Core Core.Admission Core.Families CoreSoundness
open ReservedListShape
open NaturalGeneral (closePiRaw closeLamRaw)

def heqName : ConLeche.Name := .str .anonymous "HEq"
def heqReflName : ConLeche.Name := heqName.str "refl"
/-- The exported universe parameter of the HEq record. -/
def heqLevel : ConLeche.Name := .num .anonymous 0

/-! ## The raw terms of HEq

HEq.{u} : (α : Sort u) → α → (β : Sort u) → β → Prop with parameters α, a and
indices β, b, one constructor with no fields, large and K. The family
universe is `param 1` once the recursor's motive level takes `param 0`. -/

def sortU : Expr := .sort (.param 0)
def heqApp (f : Nat) (u : Level) (a b c d : Expr) : Expr :=
  .app (.app (.app (.app (.const f [u]) a) b) c) d

def formerTypeAt : Expr := .pi sortU (.pi (.bvar 0) (.pi sortU (.pi (.bvar 0) (.sort .zero))))
def reflTypeAt (f : Nat) : Expr :=
  .pi sortU (.pi (.bvar 0) (heqApp f (.param 0) (.bvar 1) (.bvar 0) (.bvar 1) (.bvar 0)))

def famU (f : Nat) : Expr := .const f [.param 1]
def sortV : Expr := .sort (.param 1)
def motTAt (f : Nat) : Expr :=
  .pi sortV (.pi (.bvar 0) (.pi (heqApp f (.param 1) (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)) (.sort (.param 0))))
def reflMinorTAt (c : Nat) : Expr :=
  .app (.app (.app (.bvar 0) (.bvar 2)) (.bvar 1)) (.app (.app (.const c [.param 1]) (.bvar 2)) (.bvar 1))

/-- The HEq recursor type at arbitrary slots: `f` is HEq, `c` its constructor. -/
def recTypeAt (f c : Nat) : Expr :=
  .pi sortV (.pi (.bvar 0) (.pi (motTAt f) (.pi (reflMinorTAt c) (.pi sortV (.pi (.bvar 0)
    (.pi (heqApp f (.param 1) (.bvar 5) (.bvar 4) (.bvar 1) (.bvar 0))
      (.app (.app (.app (.bvar 4) (.bvar 2)) (.bvar 1)) (.bvar 0))))))))

def reflRhsAt (f c : Nat) : Expr :=
  .lam sortV (.lam (.bvar 0) (.lam (motTAt f) (.lam (reflMinorTAt c) (.bvar 0))))


/-! ## Identity of an authenticated block -/

def uC : ConLeche.Level := .param heqLevel
def sortUC : ConLeche.Expr := .sort uC
def heqAppC (a b c d : ConLeche.Expr) : ConLeche.Expr :=
  .app (.app (.app (.app (.const heqName [uC]) a) b) c) d
def formerC : ConLeche.Expr :=
  .forallE sortUC (.forallE (.bvar 0) (.forallE sortUC (.forallE (.bvar 0) (.sort .zero))))
def reflC : ConLeche.Expr :=
  .forallE sortUC (.forallE (.bvar 0) (heqAppC (.bvar 1) (.bvar 0) (.bvar 1) (.bvar 0)))

theorem heqFamilyRecord : Reserved.generatedFamilies.lookup heqName =
    some ⟨[heqLevel],2,(heqName,formerC),[(heqReflName,reflC)]⟩ := rfl

theorem heqFamilyRecordNone : Reserved.familyRecord heqName = none := by
  unfold Reserved.familyRecord
  decide

/-- The reserved reader's local names: the former's own index reads as HEq. -/
def localNamesHEq (h : Reserved.History) (m : Member) : Reserved.History :=
  fun i => if i = m.former.index then some heqName else h i

private theorem matchFields {h : Reserved.History} {b : Block} {m : Member}
    (single : b.members = [m]) (name : m.former.name = heqName)
    (matched : Reserved.blockMatches h b = true) :
    ∃ c, m.ctors = [c] ∧ b.numUniverses = 1 ∧ b.numParams = 2 ∧ c.name = heqReflName ∧
      Reserved.namedTerm (localNamesHEq h m) [heqLevel] m.former.type = formerC ∧
      Reserved.namedTerm (localNamesHEq h m) [heqLevel] c.type = reflC := by
  simp [Reserved.blockMatches,single,name,heqFamilyRecordNone,heqFamilyRecord,Reserved.matchesType] at matched
  obtain ⟨c,ctors⟩ := List.length_eq_one_iff.mp matched.1.2.symm
  have ctor := matched.2 c heqReflName reflC (by rw [ctors]; exact List.mem_singleton_self _)
  exact ⟨c,ctors,matched.1.1.2.1,matched.1.1.1.symm,ctor.1.1,matched.1.1.2.2,ctor.2⟩

private theorem readApp {L : Reserved.History} {ps : List ConLeche.Name} {e : Expr} {a b : ConLeche.Expr}
    (h : Reserved.namedTerm L ps e = .app a b) :
    ∃ x y, e = .app x y ∧ Reserved.namedTerm L ps x = a ∧ Reserved.namedTerm L ps y = b := by
  cases e <;> simp [Reserved.namedTerm,term] at h
  case app x y => exact ⟨x,y,rfl,h.1,h.2⟩

private theorem readPi {L : Reserved.History} {ps : List ConLeche.Name} {e : Expr} {a b : ConLeche.Expr}
    (h : Reserved.namedTerm L ps e = .forallE a b) :
    ∃ x y, e = .pi x y ∧ Reserved.namedTerm L ps x = a ∧ Reserved.namedTerm L ps y = b := by
  cases e <;> simp [Reserved.namedTerm,term] at h
  case pi x y => exact ⟨x,y,rfl,h.1,h.2⟩

private theorem readBvar {L : Reserved.History} {ps : List ConLeche.Name} {e : Expr} {i : Nat}
    (h : Reserved.namedTerm L ps e = .bvar i) : e = .bvar i := by
  cases e <;> simp [Reserved.namedTerm,term] at h ⊢
  all_goals exact h

private theorem readSortZero {L : Reserved.History} {ps : List ConLeche.Name} {e : Expr}
    (h : Reserved.namedTerm L ps e = .sort .zero) : e = .sort .zero := by
  cases e <;> simp [Reserved.namedTerm,term] at h
  case sort l =>
    cases l <;> simp [level] at h ⊢

/-- A level read as the universe parameter is the first parameter. -/
private theorem readLevelU {n : Names} (hn : n.levelParam = fun i => [heqLevel][i]?.getD .anonymous)
    {l : Level} (h : level n l = uC) : l = .param 0 := by
  cases l <;> simp [level,uC] at h
  case param i =>
    simp only [hn] at h
    cases i with
    | zero => rfl
    | succ i => simp [heqLevel] at h

private theorem readSortU {L : Reserved.History} {e : Expr}
    (h : Reserved.namedTerm L [heqLevel] e = sortUC) : e = sortU := by
  cases e <;> simp [Reserved.namedTerm,term,sortUC] at h
  case sort l =>
    show Expr.sort l = Expr.sort (.param 0)
    rw [readLevelU rfl h]

private theorem readConstU {L : Reserved.History} {e : Expr} {n : ConLeche.Name}
    (h : Reserved.namedTerm L [heqLevel] e = .const n [uC]) :
    ∃ c, e = .const c [.param 0] ∧ (L c).getD .anonymous = n := by
  cases e <;> simp only [Reserved.namedTerm,term] at h <;> try (exact absurd h (by intro h; cases h))
  case const c us =>
    obtain ⟨hc,hl⟩ := ConLeche.Expr.const.inj h
    cases us with
    | nil => simp at hl
    | cons l t =>
      simp only [List.map_cons,List.cons.injEq] at hl
      have tn : t = [] := List.map_eq_nil_iff.mp hl.2
      refine ⟨c,?_,hc⟩
      rw [tn,readLevelU rfl hl.1]

private theorem readNamed {L : Reserved.History} {c : Nat} {n : ConLeche.Name}
    (h : (L c).getD .anonymous = n) (ne : n ≠ .anonymous) : L c = some n := by
  cases hl : L c with
  | none => rw [hl] at h; exact absurd h.symm ne
  | some a => rw [hl] at h; exact congrArg some h

/-- The raw HEq block of an authenticated history. -/
structure HEqIdentity (b : Block) (m : Member) (c : Constructor) : Prop where
  ctors : m.ctors = [c]
  universes : b.numUniverses = 1
  params : b.numParams = 2
  ctorName : c.name = heqReflName
  former : m.former.type = formerTypeAt
  ctorType : c.type = reflTypeAt m.former.index

theorem heqIdentity {prior b m}
    (one : b.members = [m]) (name : m.former.name = heqName)
    (new : NewNames prior (.family b))
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    ∃ c, HEqIdentity b m c := by
  obtain ⟨c,ctors,u,p,cn,ft,ct⟩ := matchFields one name matched
  have noOld (i : Nat) (hit : canonical prior i = some heqName) : False := by
    obtain ⟨d,hd,hk⟩ := List.mem_flatMap.mp (canonicalEntry hit)
    exact new _ (List.mem_map_of_mem (formerEntry one)) _ hd _ hk name
  let L := localNamesHEq (canonical prior) m
  have ne : heqName ≠ .anonymous := by decide
  have fam (e : Expr) (read : Reserved.namedTerm L [heqLevel] e = .const heqName [uC]) :
      e = .const m.former.index [.param 0] := by
    obtain ⟨c,rfl,key⟩ := readConstU read
    have rd := readNamed key ne
    by_cases same : c = m.former.index
    · rw [same]
    · simp only [L,localNamesHEq,same,ite_false] at rd
      exact (noOld c rd).elim
  refine ⟨c,ctors,u,p,cn,?_,?_⟩
  · obtain ⟨a1,d1,hm1,ra1,rd1⟩ := readPi ft
    obtain ⟨a2,d2,rfl,ra2,rd2⟩ := readPi rd1
    obtain ⟨a3,d3,rfl,ra3,rd3⟩ := readPi rd2
    obtain ⟨a4,d4,rfl,ra4,rd4⟩ := readPi rd3
    rw [hm1,readSortU ra1,readBvar ra2,readSortU ra3,readBvar ra4,readSortZero rd4]
    rfl
  · obtain ⟨a1,d1,hc1,ra1,rd1⟩ := readPi ct
    obtain ⟨a2,d2,rfl,ra2,rd2⟩ := readPi rd1
    obtain ⟨x1,y1,rfl,rx1,ry1⟩ := readApp rd2
    obtain ⟨x2,y2,rfl,rx2,ry2⟩ := readApp rx1
    obtain ⟨x3,y3,rfl,rx3,ry3⟩ := readApp rx2
    obtain ⟨x4,y4,rfl,rx4,ry4⟩ := readApp rx3
    rw [hc1,readSortU ra1,readBvar ra2,fam x4 rx4,readBvar ry4,readBvar ry3,readBvar ry2,readBvar ry1]
    rfl

/-! ## Level instantiation -/

theorem linstSortZero {us : List Level} {out : Expr} (h : LInst (.sort .zero) us out) : out = .sort .zero := by
  cases h with
  | linst_skip => rfl
  | linst_sort _ v _ _ subst => cases subst <;> rfl

theorem linstSortU {w : Level} {out : Expr} (h : LInst sortU [w] out) : out = .sort w :=
  StructuralShape.linstSortParam h

theorem linstFormer {w : Level} {out : Expr} (h : LInst formerTypeAt [w] out) :
    out = .pi (.sort w) (.pi (.bvar 0) (.pi (.sort w) (.pi (.bvar 0) (.sort .zero)))) := by
  cases h with
  | linst_skip _ _ _ params => simp [formerTypeAt,sortU,exprLpb,lpb] at params
  | linst_pi _ _ _ _ _ _ a b =>
    rw [linstSortU a]
    cases b with
    | linst_skip _ _ _ params => simp [exprLpb,lpb,sortU] at params
    | linst_pi _ _ _ _ _ _ a2 b2 =>
      rw [linstBvar a2]
      cases b2 with
      | linst_skip _ _ _ params => simp [exprLpb,lpb,sortU] at params
      | linst_pi _ _ _ _ _ _ a3 b3 =>
        rw [linstSortU a3]
        cases b3 with
        | linst_skip => rfl
        | linst_pi _ _ _ _ _ _ a4 b4 => rw [linstBvar a4,linstSortZero b4]

theorem linstRefl {f : Nat} {w : Level} {out : Expr} (h : LInst (reflTypeAt f) [w] out) :
    out = .pi (.sort w) (.pi (.bvar 0) (heqApp f w (.bvar 1) (.bvar 0) (.bvar 1) (.bvar 0))) := by
  cases h with
  | linst_skip _ _ _ params => simp [reflTypeAt,heqApp,sortU,exprLpb,lpb] at params
  | linst_pi _ _ _ _ _ _ a b =>
    rw [linstSortU a]
    cases b with
    | linst_skip _ _ _ params => simp [exprLpb,lpb,sortU,heqApp] at params
    | linst_pi _ _ _ _ _ _ a2 b2 =>
      rw [linstBvar a2]
      cases b2 with
      | linst_skip _ _ _ params => simp [exprLpb,lpb,heqApp] at params
      | linst_app _ _ _ _ _ _ f1 g1 =>
        cases f1 with
        | linst_skip _ _ _ params => simp [exprLpb,lpb,heqApp] at params
        | linst_app _ _ _ _ _ _ f2 g2 =>
          cases f2 with
          | linst_skip _ _ _ params => simp [exprLpb,lpb,heqApp] at params
          | linst_app _ _ _ _ _ _ f3 g3 =>
            cases f3 with
            | linst_skip _ _ _ params => simp [exprLpb,lpb,heqApp] at params
            | linst_app _ _ _ _ _ _ f4 g4 =>
              rw [linstConstParam f4,linstBvar g4,linstBvar g3,linstBvar g2,linstBvar g1]
              rfl

/-! ## The opened locals of the certificate, at arbitrary depths -/

def aV (dA : Nat) : Expr := .fvar dA sortV
def bV (dA dB : Nat) : Expr := .fvar dB (aV dA)
def iAV (iA : Nat) : Expr := .fvar iA sortV
def iBV (iA iB : Nat) : Expr := .fvar iB (iAV iA)
def motTy (f dA dB : Nat) : Expr :=
  .pi sortV (.pi (.bvar 0) (.pi (heqApp f (.param 1) (aV dA) (bV dA dB) (.bvar 1) (.bvar 0)) (.sort (.param 0))))
def motV (f dA dB mD : Nat) : Expr := .fvar mD (motTy f dA dB)
def reflMinorTy (f c dA dB mD : Nat) : Expr :=
  .app (.app (.app (motV f dA dB mD) (aV dA)) (bV dA dB)) (.app (.app (.const c [.param 1]) (aV dA)) (bV dA dB))
def reflV (f c dA dB mD rD : Nat) : Expr := .fvar rD (reflMinorTy f c dA dB mD)
def majV (f dA dB iA iB jD : Nat) : Expr :=
  .fvar jD (heqApp f (.param 1) (aV dA) (bV dA dB) (iAV iA) (iBV iA iB))

theorem recClose (f c dA dB mD rD iA iB jD : Nat)
    (h1 : dA < dB) (h2 : dB < mD) (h3 : mD < rD) (h4 : rD < iA) (h5 : iA < iB) (h6 : iB < jD) :
    closePiRaw [aV dA,bV dA dB,motV f dA dB mD,reflV f c dA dB mD rD,iAV iA,iBV iA iB,majV f dA dB iA iB jD]
      (.app (.app (.app (motV f dA dB mD) (iAV iA)) (iBV iA iB)) (majV f dA dB iA iB jD)) = recTypeAt f c := by
  have edAdB : dA ≠ dB := by omega
  have edAmD : dA ≠ mD := by omega
  have edArD : dA ≠ rD := by omega
  have edAiA : dA ≠ iA := by omega
  have edAiB : dA ≠ iB := by omega
  have edAjD : dA ≠ jD := by omega
  have edBmD : dB ≠ mD := by omega
  have edBrD : dB ≠ rD := by omega
  have edBiA : dB ≠ iA := by omega
  have edBiB : dB ≠ iB := by omega
  have edBjD : dB ≠ jD := by omega
  have emDrD : mD ≠ rD := by omega
  have emDiA : mD ≠ iA := by omega
  have emDiB : mD ≠ iB := by omega
  have emDjD : mD ≠ jD := by omega
  have erDiA : rD ≠ iA := by omega
  have erDiB : rD ≠ iB := by omega
  have erDjD : rD ≠ jD := by omega
  have eiAiB : iA ≠ iB := by omega
  have eiAjD : iA ≠ jD := by omega
  have eiBjD : iB ≠ jD := by omega
  simp [closePiRaw,abstractLocal,aV,bV,iAV,iBV,motV,motTy,reflV,reflMinorTy,majV,apps,heqApp,
    recTypeAt,motTAt,reflMinorTAt,sortV,edAdB, Ne.symm edAdB, edAmD, Ne.symm edAmD, edArD, Ne.symm edArD, edAiA, Ne.symm edAiA, edAiB, Ne.symm edAiB, edAjD, Ne.symm edAjD, edBmD, Ne.symm edBmD, edBrD, Ne.symm edBrD, edBiA, Ne.symm edBiA, edBiB, Ne.symm edBiB, edBjD, Ne.symm edBjD, emDrD, Ne.symm emDrD, emDiA, Ne.symm emDiA, emDiB, Ne.symm emDiB, emDjD, Ne.symm emDjD, erDiA, Ne.symm erDiA, erDiB, Ne.symm erDiB, erDjD, Ne.symm erDjD, eiAiB, Ne.symm eiAiB, eiAjD, Ne.symm eiAjD, eiBjD, Ne.symm eiBjD]

theorem reflClose (f c dA dB mD rD : Nat)
    (h1 : dA < dB) (h2 : dB < mD) (h3 : mD < rD) :
    closeLamRaw [aV dA,bV dA dB,motV f dA dB mD,reflV f c dA dB mD rD] (reflV f c dA dB mD rD) =
      reflRhsAt f c := by
  have edAdB : dA ≠ dB := by omega
  have edAmD : dA ≠ mD := by omega
  have edArD : dA ≠ rD := by omega
  have edBmD : dB ≠ mD := by omega
  have edBrD : dB ≠ rD := by omega
  have emDrD : mD ≠ rD := by omega
  simp [closeLamRaw,closePiRaw,abstractLocal,aV,bV,motV,motTy,reflV,reflMinorTy,apps,heqApp,
    reflRhsAt,motTAt,reflMinorTAt,sortV,edAdB, Ne.symm edAdB, edAmD, Ne.symm edAmD, edArD, Ne.symm edArD, edBmD, Ne.symm edBmD, edBrD, Ne.symm edBrD, emDrD, Ne.symm emDrD]

/-! ## Telescopes -/

/-- The former opens two parameters and two indices, and ends in `Prop`. -/
theorem opensFormerHEq {ann : Nat → Option Nat} {Γ : Context} {w r : Level} {xs ds : List Expr} {z : Expr}
    (h : Opens ann Γ false 0 (.pi (.sort w) (.pi (.bvar 0) (.pi (.sort w) (.pi (.bvar 0) (.sort .zero)))))
      xs ds z) (reach : Reduces Γ z (.sort r)) :
    ∃ a b c d, xs = [.fvar a (.sort w),.fvar b (.fvar a (.sort w)),.fvar c (.sort w),
        .fvar d (.fvar c (.sort w))] ∧
      ds = [.sort w,.fvar a (.sort w),.sort w,.fvar c (.sort w)] ∧ z = .sort .zero := by
  have stuck : ∀ {t out : Expr}, t.isPi = true → Reduces Γ t (.sort r) → False := by
    intro t out ht r
    rcases r with r | r
    · subst r; simp [Expr.isPi] at ht
    · cases t <;> simp [Expr.isPi] at ht
      exact noPiRed r
  cases h with
  | nil =>
    rcases reach with h | h
    · cases h
    · exact (noPiRed h).elim
  | pi head stripped _ _ _ _ _ inst tail =>
    rcases head with h | ⟨_,red⟩
    · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
      rw [stripsSort (stripped rfl)] at inst ⊢
      rw [instPlug inst] at tail
      simp only [Core.Families.Example.plug] at tail
      cases tail with
      | nil =>
        rcases reach with h | h
        · cases h
        · exact (noPiRed h).elim
      | pi head2 stripped2 _ _ _ _ _ inst2 tail2 =>
        rcases head2 with h | ⟨_,red⟩
        · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
          rw [stripsFvar (stripped2 rfl)] at inst2 ⊢
          rw [instPlug inst2] at tail2
          simp only [Core.Families.Example.plug] at tail2
          cases tail2 with
          | nil =>
            rcases reach with h | h
            · cases h
            · exact (noPiRed h).elim
          | pi head3 stripped3 _ _ _ _ _ inst3 tail3 =>
            rcases head3 with h | ⟨_,red⟩
            · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
              rw [stripsSort (stripped3 rfl)] at inst3 ⊢
              rw [instPlug inst3] at tail3
              simp only [Core.Families.Example.plug] at tail3
              cases tail3 with
              | nil =>
                rcases reach with h | h
                · cases h
                · exact (noPiRed h).elim
              | pi head4 stripped4 _ _ _ _ _ inst4 tail4 =>
                rcases head4 with h | ⟨_,red⟩
                · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
                  rw [stripsFvar (stripped4 rfl)] at inst4 ⊢
                  rw [instPlug inst4] at tail4
                  simp only [Core.Families.Example.plug] at tail4
                  obtain ⟨rfl,rfl,rfl⟩ := NaturalGeneral.opensSort tail4
                  exact ⟨_,_,_,_,rfl,rfl,rfl⟩
                · exact (noPiRed red).elim
            · exact (noPiRed red).elim
        · exact (noPiRed red).elim
    · exact (noPiRed red).elim

/-- The raw refl telescope under two shared parameters. -/
theorem opensReflHEq {ann : Nat → Option Nat} {Γ : Context} {f : Nat} {w : Level} {xs ds : List Expr} {z : Expr}
    (h : Opens ann Γ true 2 (.pi (.sort w) (.pi (.bvar 0) (heqApp f w (.bvar 1) (.bvar 0) (.bvar 1) (.bvar 0))))
      xs ds z) :
    ∃ d1 X1 d2 X2, xs = [.fvar d1 X1,.fvar d2 X2] ∧ ds = [.sort w,.fvar d1 X1] ∧
      z = heqApp f w (.fvar d1 X1) (.fvar d2 X2) (.fvar d1 X1) (.fvar d2 X2) := by
  cases h with
  | pi head stripped annotation _ _ _ _ inst tail =>
    rcases head with h | ⟨bad,_⟩
    · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
      rw [instPlug inst] at tail
      simp only [Core.Families.Example.plug,heqApp] at tail
      cases tail with
      | pi head2 stripped2 _ _ _ _ _ inst2 tail2 =>
        rcases head2 with h | ⟨bad,_⟩
        · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
          rw [instPlug inst2] at tail2
          simp only [Core.Families.Example.plug,heqApp] at tail2
          cases tail2 with
          | nil => exact ⟨_,_,_,_,rfl,rfl,rfl⟩
          | pi head3 =>
            rcases head3 with h | ⟨bad,_⟩
            · cases h
            · cases bad
        · cases bad
    · cases bad

/-! ## The shape theorem -/

theorem oneLeOfNotZero {l : Level} (h : l.isZero = false) : 1 ≤ value (fun _ => 1) l := by
  induction l with
  | zero => simp [Level.isZero] at h
  | param => simp [value]
  | succ a ih => simp [value]
  | max a b iha ihb =>
    simp only [Level.isZero,Bool.and_eq_false_iff] at h
    simp only [value]
    rcases h with h | h
    · have := iha h; omega
    · have := ihb h; omega
  | imax a b iha ihb =>
    simp only [Level.isZero] at h
    have := ihb h
    simp only [value]
    split <;> omega

/-- A block level that agrees with zero is zero. -/
theorem isZeroOfZero {l : Level} (same : BlockLevel .zero l) : l.isZero = true := by
  cases hz : l.isZero with
  | true => rfl
  | false =>
    have h := BlockLevel.eval same ⟨fun _ => .anonymous,fun _ => .anonymous⟩ (fun _ => 1)
    rw [readLevel,readLevel] at h
    have := oneLeOfNotZero hz
    simp only [value] at h
    omega

theorem appsConstApp {c : Nat} {us : List Level} {xs : List Expr} {g x : Expr}
    (h : apps (.const c us) xs = .app g x) : ∃ ys, xs = ys ++ [x] ∧ apps (.const c us) ys = g := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys,y,rfl⟩
  · simp [apps] at h
  · simp only [apps,List.concat_eq_append,List.foldl_append,List.foldl_nil] at h
    obtain ⟨h1,h2⟩ := Expr.app.inj h
    exact ⟨ys,by rw [h2]; simp,h1⟩

theorem appsConstFour {c : Nat} {us : List Level} {xs : List Expr} {a b d e : Expr}
    (h : apps (.const c us) xs = .app (.app (.app (.app (.const c us) a) b) d) e) : xs = [a,b,d,e] := by
  obtain ⟨y1,rfl,h1⟩ := appsConstApp h
  obtain ⟨y2,rfl,h2⟩ := appsConstApp h1
  obtain ⟨y3,rfl,h3⟩ := appsConstApp h2
  obtain ⟨y4,rfl,h4⟩ := appsConstApp h3
  have := (NaturalGeneral.appsConst (f := .const c us) (xs := y4) (c := c) (us := us) h4)
  simp [this.1]

theorem heqShape {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block} {m : Member}
    {c : Constructor} (family : IndexedMember roles ann before b m) (ident : HEqIdentity b m c) :
    b.large = true ∧ m.numIndices = 2 ∧ m.isK = true ∧ c.numFields = 0 ∧
      m.recursor.type = recTypeAt m.former.index c.index ∧ c.rhs = reflRhsAt m.former.index c.index := by
  obtain ⟨result,l,ps,is,pds,ids,minors,motiveDepth,majorDepth,shifted,terminal,motiveType,erasure,
    opening,elim,nm,ne,constructors,rec⟩ := family.shape
  have uni : universes b.numUniverses b.large.toNat = [.param b.large.toNat] := by
    simp [universes,ident.universes]
  have shift := opening.shift
  rw [ident.former,uni] at shift
  have shiftEq := linstFormer shift
  have tele := opening.telescope
  rw [shiftEq] at tele
  obtain ⟨dA,dB,iA,iB,hxs,_,hterm⟩ := opensFormerHEq tele opening.resultSort
  have ps2 : ps.length = 2 := opening.paramCount.trans ident.params
  obtain ⟨p1,p2,rfl⟩ : ∃ a c, ps = [a,c] := by
    match ps, ps2 with
    | [a,c], _ => exact ⟨a,c,rfl⟩
  simp only [List.cons_append,List.nil_append,List.cons.injEq] at hxs
  obtain ⟨rfl,rfl,his⟩ := hxs
  subst his
  have numIdx : m.numIndices = 2 := opening.indexCount.symm
  have resultEq : result = .zero := by
    have r := opening.resultSort
    rw [hterm] at r
    rcases r with r | r
    · exact (Expr.sort.inj r).symm
    · exact (Core.Examples.Inversion.noSort r).elim
  have one : m.ctors.length = 1 := by rw [ident.ctors]; rfl
  obtain ⟨x,rfl⟩ : ∃ a, minors = [a] := List.length_eq_one_iff.mp (nm.trans one)
  obtain ⟨e,rfl⟩ : ∃ a, erasure = [a] := List.length_eq_one_iff.mp (ne.trans one)
  have cert := constructors 0 c x e (by simp [ident.ctors]) rfl rfl
  obtain ⟨_,shC,fieldsC,pdsC,domsC,riC,minorDepth,minorType,sortsC,openC,fsorts,minorC,_⟩ := cert
  have shiftC := openC.shift
  rw [ident.ctorType,uni] at shiftC
  have shEqC := linstRefl shiftC
  have teleC := openC.telescope
  rw [shEqC,uni] at teleC
  obtain ⟨d1,X1,d2,X2,hxsC,_,hzC⟩ := opensReflHEq teleC
  simp only [List.cons_append,List.nil_append,List.cons.injEq] at hxsC
  obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,hfC⟩ := hxsC
  have fieldsNeq : fieldsC = [] := hfC
  subst fieldsNeq
  have numFields : c.numFields = 0 := by simpa using openC.fieldCount.symm
  have riEq : riC = [.fvar dA (.sort (.param b.large.toNat)),.fvar dB (.fvar dA (.sort (.param b.large.toNat)))] := by
    have := appsConstFour hzC
    simp only [List.cons_append,List.nil_append,List.cons.injEq] at this
    exact this.2.2
  subst riEq
  have erased : e = true := by
    have := fsorts.visible
    simpa using this
  have large : b.large = true := by
    rw [elim.large]; simp [ident.ctors,erased]
  have isK : m.isK = true := by
    rw [elim.isK]
    have z := isZeroOfZero (resultEq ▸ opening.sameLevel)
    simp [ident.ctors,z,numFields]
  have k : b.large.toNat = 1 := by simp [large]
  have uni1 : universes b.numUniverses b.large.toNat = [.param 1] := by simp [universes,ident.universes,k]
  have uni1' : universes b.numUniverses 1 = [.param 1] := by simp [universes,ident.universes]
  have mnTypeEq := NaturalGeneral.ClosePi.raw minorC.typeShape
  have rhsRaw := NaturalGeneral.CloseLam.raw minorC.equationBody
  have mEq := minorC.localExpr
  subst mEq
  simp only [uni1,k,uni1'] at mnTypeEq rhsRaw rec
  have order := rec.localOrder
  obtain ⟨_,_,e1,o1,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [_,_,_,_,_,_]) order
  obtain ⟨_,_,e2,o2,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [_,_,_,_,_]) order
  obtain ⟨_,_,e3,o3,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [_,_,_,_]) order
  obtain ⟨_,_,e4,o4,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [_,_,_]) order
  obtain ⟨_,_,e5,o5,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [_,_]) order
  obtain ⟨_,_,e6,o6,_,_⟩ := NaturalGeneral.LocalsAfter.snoc (p := [_]) order
  cases e1; cases e2; cases e3; cases e4; cases e5; cases e6
  simp only [arrayFvb,Expr.fvb,List.foldr_cons,List.foldr_nil] at o1 o2 o3 o4 o5 o6
  have h1 : dA < dB := by omega
  have h2 : dB < motiveDepth := by omega
  have h3 : motiveDepth < minorDepth := by omega
  have h4 : minorDepth < iA := by omega
  have h5 : iA < iB := by omega
  have h6 : iB < majorDepth := by omega
  have d1 : iA ≠ dA := by omega
  have d2 : iA ≠ dB := by omega
  have d3 : iB ≠ dA := by omega
  have d4 : iB ≠ dB := by omega
  have motEq : motiveType = motTy m.former.index dA dB := by
    have h := NaturalGeneral.ClosePi.raw rec.motiveShape
    simp only [large,uni1,k,uni1'] at h
    have ne5 : iA ≠ iB := by omega
    have ne5' : iB ≠ iA := by omega
    rw [h]
    simp [closePiRaw,apps,abstractLocal,motTy,heqApp,aV,bV,iAV,iBV,sortV,d1,d2,d3,d4,ne5,ne5',Ne.symm d1,
      Ne.symm d2,Ne.symm d3,Ne.symm d4]
  subst motEq
  have mnTypeEq' : minorType = reflMinorTy m.former.index c.index dA dB motiveDepth := by
    rw [mnTypeEq]
    simp [closePiRaw,apps,reflMinorTy,motV,aV,bV,sortV]
  subst mnTypeEq'
  refine ⟨large,numIdx,isK,numFields,?_,?_⟩
  · have raw := NaturalGeneral.ClosePi.raw rec.typeShape
    rw [raw]
    exact recClose m.former.index c.index dA dB motiveDepth minorDepth iA iB majorDepth h1 h2 h3 h4 h5 h6
  · rw [rhsRaw]
    exact reflClose m.former.index c.index dA dB motiveDepth minorDepth h1 h2 h3

/-! ## Any family arm -/

theorem recursiveFieldsNil {ann : Nat → Option Nat} {ΓF : Context} {b : Block} {m : Member}
    {params : List Expr} {minDepth : Nat} {motive recApplied : Expr} {ds hs cs ws rs : List Expr} {flag : Bool}
    (h : RecursiveFields ann ΓF b m params minDepth motive recApplied [] ds hs cs ws rs flag) :
    flag = false := by
  generalize e : ([] : List Expr) = fs at h
  cases h <;> first | rfl | simp at e

/-- A recursive family arm cannot certify a fieldless constructor. -/
theorem noRecursiveHEq {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block} {m : Member}
    {c : Constructor} (family : RecursiveMember roles ann before b m) (ident : HEqIdentity b m c) : False := by
  obtain ⟨result,l,ps,is,pds,ids,minors,motiveDepth,majorDepth,shifted,terminal,motiveType,erasure,recursion,
    opening,elim,nm,ne,nr,anyEq,constructors,rec⟩ := family.shape
  have uni : universes b.numUniverses b.large.toNat = [.param b.large.toNat] := by
    simp [universes,ident.universes]
  have ps2 : ps.length = 2 := opening.paramCount.trans ident.params
  have one : m.ctors.length = 1 := by rw [ident.ctors]; rfl
  obtain ⟨x,rfl⟩ : ∃ a, minors = [a] := List.length_eq_one_iff.mp (nm.trans one)
  obtain ⟨e,rfl⟩ : ∃ a, erasure = [a] := List.length_eq_one_iff.mp (ne.trans one)
  obtain ⟨r,rfl⟩ : ∃ a, recursion = [a] := List.length_eq_one_iff.mp (nr.trans one)
  have cert := constructors 0 c x e r (by simp [ident.ctors]) rfl rfl rfl
  obtain ⟨_,shC,fieldsC,pdsC,domsC,riC,hypsC,callsC,walkedC,rfC,minorDepth,minorType,sortsC,openC,_,fieldsRC,_,
    minorC,_⟩ := cert
  have shiftC := openC.shift
  rw [ident.ctorType,uni] at shiftC
  have shEqC := linstRefl shiftC
  have teleC := openC.telescope
  rw [shEqC,ps2] at teleC
  obtain ⟨d1,X1,d2,X2,hxsC,_,_⟩ := opensReflHEq teleC
  have len := congrArg List.length hxsC
  simp only [List.length_append,ps2,List.length_cons,List.length_nil] at len
  have fieldsNeq : fieldsC = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst fieldsNeq
  have flag := recursiveFieldsNil fieldsRC
  have rec' : b.recursive = r := by rw [anyEq]; simp
  have := family.recursive
  rw [rec',flag] at this
  exact Bool.noConfusion this

/-- The raw syntax and flags an admitted HEq certificate fixes, at the block's own slots. -/
structure HEqRaw (m : Member) (c : Constructor) (b : Block) : Prop where
  large : b.large = true
  indices : m.numIndices = 2
  isK : m.isK = true
  fields : c.numFields = 0
  recType : m.recursor.type = recTypeAt m.former.index c.index
  rhs : c.rhs = reflRhsAt m.former.index c.index

/-- An authenticated HEq block admitted by any family arm is a nonrecursive, large, K family with
the exact raw recursor type and equation. -/
theorem heqRawOfStep {prior Γ Δ b m}
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (member : m ∈ b.members) (name : m.former.name = heqName)
    (new : NewNames prior (.family b))
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    b.members = [m] ∧ b.recursive = false ∧ m.recursor.name = m.former.name.str "rec" ∧
      ∃ c, HEqIdentity b m c ∧ HEqRaw m c b := by
  cases step with
  | nonrecursive m' family distinct unique recName types bodies =>
    have same := List.mem_singleton.mp (family.single ▸ member)
    subst m'
    obtain ⟨c,ident⟩ := heqIdentity family.single name new matched
    obtain ⟨large,indices,isK,fields,rt,rr⟩ := heqShape family ident
    exact ⟨family.single,family.nonrecursive,recName,c,ident,⟨large,indices,isK,fields,rt,rr⟩⟩
  | empty m' family _ _ _ _ =>
    have same := List.mem_singleton.mp (family.single ▸ member)
    subst m'
    obtain ⟨c,ident⟩ := heqIdentity family.single name new matched
    have := family.noParams
    rw [ident.params] at this
    exact absurd this (by decide)
  | direct m' family _ _ _ _ =>
    have same := List.mem_singleton.mp (family.single ▸ member)
    subst m'
    obtain ⟨c,ident⟩ := heqIdentity family.single name new matched
    have := family.noParams
    rw [ident.params] at this
    exact absurd this (by decide)
  | «mutual» _ family _ _ _ _ _ => exact (ReservedEquality.blockMatchNotSeveral matched family.several).elim
  | directRecursive m' family idx decl recName types =>
    have same := List.mem_singleton.mp (family.single ▸ member)
    subst m'
    obtain ⟨c,ident⟩ := heqIdentity family.single name new matched
    have := family.noParams
    rw [ident.params] at this
    exact absurd this (by decide)
  | recursive m' family idx decl recName types bodies =>
    have same := List.mem_singleton.mp (family.single ▸ member)
    subst m'
    obtain ⟨c,ident⟩ := heqIdentity family.single name new matched
    exact (noRecursiveHEq family ident).elim

end VLean.TermAdmission.ReservedHEqShape
