import Proof.TermAdmission.ListReplayShape
import Proof.TermAdmission.EqualityReuse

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

theorem heqFamilyRecord : Reserved.NatData.families.lookup heqName =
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

end VLean.TermAdmission.ReservedHEqShape
