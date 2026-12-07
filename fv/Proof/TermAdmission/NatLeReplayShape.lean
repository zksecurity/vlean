import Proof.TermAdmission.ListReplayShape
import Proof.TermAdmission.PeanoLEBlock

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.ReservedNatLeShape
open Core Core.Admission Core.Families CoreSoundness
open ReservedListShape
open NaturalGeneral (closePiRaw closeLamRaw)

def leName : ConLeche.Name := .str (.str .anonymous "Nat") "le"
def leReflName : ConLeche.Name := leName.str "refl"
def leStepName : ConLeche.Name := leName.str "step"

/-! ## The raw terms at arbitrary slots

The former index `f`, the Nat slot `nat` and the successor slot `sc` are
parameters; the constructors and the recursor have their own slots. -/

def leApp (f : Nat) (x y : Expr) : Expr := .app (.app (.const f []) x) y

def formerTypeAt (nat : Nat) : Expr := .pi (.const nat []) (.pi (.const nat []) (.sort .zero))
def reflTypeAt (nat f : Nat) : Expr := .pi (.const nat []) (leApp f (.bvar 0) (.bvar 0))
def stepTypeAt (nat sc f : Nat) : Expr :=
  .pi (.const nat []) (.pi (.const nat []) (.pi (leApp f (.bvar 1) (.bvar 0))
    (leApp f (.bvar 2) (.app (.const sc []) (.bvar 1)))))

theorem formerTypeAtReference : formerTypeAt 0 = PeanoLE.formerType := rfl
theorem reflTypeAtReference : reflTypeAt 0 4 = PeanoLE.reflType := rfl
theorem stepTypeAtReference : stepTypeAt 0 2 4 = PeanoLE.stepType := rfl

def motTAt (nat f : Nat) : Expr :=
  .pi (.const nat []) (.pi (leApp f (.bvar 1) (.bvar 0)) (.sort .zero))
def reflMinorTAt (refl : Nat) : Expr :=
  .app (.app (.bvar 0) (.bvar 1)) (.app (.const refl []) (.bvar 1))
def stepMinorTAt (nat sc f step : Nat) : Expr :=
  .pi (.const nat []) (.pi (leApp f (.bvar 3) (.bvar 0)) (.pi (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))
    (.app (.app (.bvar 4) (.app (.const sc []) (.bvar 2)))
      (.app (.app (.app (.const step []) (.bvar 5)) (.bvar 2)) (.bvar 1)))))

/-- The recursor type of `Nat.le` at arbitrary slots. -/
def recTypeAt (nat sc f refl step : Nat) : Expr :=
  .pi (.const nat []) (.pi (motTAt nat f) (.pi (reflMinorTAt refl) (.pi (stepMinorTAt nat sc f step)
    (.pi (.const nat []) (.pi (leApp f (.bvar 4) (.bvar 0)) (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0)))))))

def reflRhsAt (nat sc f refl step : Nat) : Expr :=
  .lam (.const nat []) (.lam (motTAt nat f) (.lam (reflMinorTAt refl) (.lam (stepMinorTAt nat sc f step) (.bvar 1))))

def stepRhsAt (nat sc f refl step r : Nat) : Expr :=
  .lam (.const nat []) (.lam (motTAt nat f) (.lam (reflMinorTAt refl) (.lam (stepMinorTAt nat sc f step)
    (.lam (.const nat []) (.lam (leApp f (.bvar 4) (.bvar 0))
      (.app (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
        (.app (.app (.app (.app (.app (.app (.const r []) (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2))
          (.bvar 1)) (.bvar 0))))))))

theorem recTypeAtReference : recTypeAt 0 2 4 5 6 = PeanoLE.recType := rfl
theorem reflRhsAtReference : reflRhsAt 0 2 4 5 6 = PeanoLE.reflBody := rfl
theorem stepRhsAtReference : stepRhsAt 0 2 4 5 6 7 = PeanoLE.stepBody := rfl


/-! ## Identity of an authenticated block -/

private theorem readConst {L : Reserved.History} {e : Expr} {n : ConLeche.Name}
    (h : Reserved.namedTerm L [] e = .const n []) : ∃ c, e = .const c [] ∧ (L c).getD .anonymous = n := by
  cases e <;> simp [Reserved.namedTerm,term] at h
  case const c us =>
    refine ⟨c,?_,h.1⟩
    rw [h.2]

private theorem readNamed {L : Reserved.History} {c : Nat} {n : ConLeche.Name}
    (h : (L c).getD .anonymous = n) (ne : n ≠ .anonymous) : L c = some n := by
  cases hl : L c with
  | none => rw [hl] at h; exact absurd h.symm ne
  | some a => rw [hl] at h; exact congrArg some h

private theorem readSortZero {L : Reserved.History} {e : Expr}
    (h : Reserved.namedTerm L [] e = .sort .zero) : e = .sort .zero := by
  cases e <;> simp [Reserved.namedTerm,term] at h
  case sort l =>
    cases l <;> simp [level] at h ⊢

private theorem readBvar {L : Reserved.History} {e : Expr} {i : Nat}
    (h : Reserved.namedTerm L [] e = .bvar i) : e = .bvar i := by
  cases e <;> simp [Reserved.namedTerm,term] at h ⊢
  all_goals exact h


open ConLeche (natName natSuccName) in
/-- The reserved record of `Nat.le`, as translated names. -/
def natC : ConLeche.Expr := .const natName []
def leFormerC : ConLeche.Expr := .forallE natC (.forallE natC (.sort .zero))
def leAppC (x y : ConLeche.Expr) : ConLeche.Expr := .app (.app (.const leName []) x) y
def leReflC : ConLeche.Expr := .forallE natC (leAppC (.bvar 0) (.bvar 0))
def leStepC : ConLeche.Expr :=
  .forallE natC (.forallE natC (.forallE (leAppC (.bvar 1) (.bvar 0))
    (leAppC (.bvar 2) (.app (.const ConLeche.natSuccName []) (.bvar 1)))))

theorem leFamilyRecord : Reserved.NatData.families.lookup leName =
    some ⟨[],1,(leName,leFormerC),[(leReflName,leReflC),(leStepName,leStepC)]⟩ := rfl

theorem leFamilyRecordNone : Reserved.familyRecord leName = none := by
  unfold Reserved.familyRecord
  decide

/-- The reserved reader's local names: the former's own index reads as Nat.le. -/
def localNamesLe (h : Reserved.History) (m : Member) : Reserved.History :=
  fun i => if i = m.former.index then some leName else h i

private theorem matchFields {h : Reserved.History} {b : Block} {m : Member}
    (single : b.members = [m]) (name : m.former.name = leName)
    (matched : Reserved.blockMatches h b = true) :
    ∃ refl step, m.ctors = [refl,step] ∧ b.numUniverses = 0 ∧ b.numParams = 1 ∧
      refl.name = leReflName ∧ step.name = leStepName ∧
      Reserved.namedTerm (localNamesLe h m) [] m.former.type = leFormerC ∧
      Reserved.namedTerm (localNamesLe h m) [] refl.type = leReflC ∧
      Reserved.namedTerm (localNamesLe h m) [] step.type = leStepC := by
  simp [Reserved.blockMatches,single,name,leFamilyRecordNone,leFamilyRecord,Reserved.matchesType] at matched
  have two : m.ctors.length = 2 := matched.1.2.symm
  have nonempty : m.ctors ≠ [] := fun nil => by simp [nil] at two
  obtain ⟨x,xs,r⟩ := List.exists_cons_of_ne_nil nonempty
  have one : xs.length = 1 := by rw [r] at two; simpa using two
  obtain ⟨y,ry⟩ := List.length_eq_one_iff.mp one
  subst xs
  have xMatch := matched.2 x _ _ (by rw [r]; exact .head _)
  have yMatch := matched.2 y _ _ (by rw [r]; exact .tail _ (.head _))
  exact ⟨x,y,r,matched.1.1.2.1,matched.1.1.1.symm,xMatch.1.1,yMatch.1.1,matched.1.1.2.2,xMatch.2,yMatch.2⟩


private theorem readApp {L : Reserved.History} {e : Expr} {a b : ConLeche.Expr}
    (h : Reserved.namedTerm L [] e = .app a b) :
    ∃ x y, e = .app x y ∧ Reserved.namedTerm L [] x = a ∧ Reserved.namedTerm L [] y = b := by
  cases e <;> simp [Reserved.namedTerm,term] at h
  case app x y => exact ⟨x,y,rfl,h.1,h.2⟩

private theorem readPi {L : Reserved.History} {e : Expr} {a b : ConLeche.Expr}
    (h : Reserved.namedTerm L [] e = .forallE a b) :
    ∃ x y, e = .pi x y ∧ Reserved.namedTerm L [] x = a ∧ Reserved.namedTerm L [] y = b := by
  cases e <;> simp [Reserved.namedTerm,term] at h
  case pi x y => exact ⟨x,y,rfl,h.1,h.2⟩

/-- The raw Nat.le block of an authenticated history, at its own slots. -/
structure LeIdentity (prior : List Declaration) (b : Block) (m : Member) (refl step : Constructor)
    (nat sc : Nat) : Prop where
  ctors : m.ctors = [refl,step]
  universes : b.numUniverses = 0
  params : b.numParams = 1
  reflName : refl.name = leReflName
  stepName : step.name = leStepName
  natName : canonical prior nat = some ConLeche.natName
  succName : canonical prior sc = some ConLeche.natSuccName
  natNe : nat ≠ m.former.index
  succNe : sc ≠ m.former.index
  former : m.former.type = formerTypeAt nat
  reflType : refl.type = reflTypeAt nat m.former.index
  stepType : step.type = stepTypeAt nat sc m.former.index

theorem leIdentity {prior b m}
    (one : b.members = [m]) (name : m.former.name = leName)
    (new : NewNames prior (.family b))
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (inj : ∀ i j n, canonical prior i = some n → canonical prior j = some n → i = j) :
    ∃ refl step nat sc, LeIdentity prior b m refl step nat sc := by
  obtain ⟨refl,step,ctors,u,p,rn,sn,ft,rt,st⟩ := matchFields one name matched
  have noOld (i : Nat) (hit : canonical prior i = some leName) : False := by
    obtain ⟨d,hd,hk⟩ := List.mem_flatMap.mp (canonicalEntry hit)
    exact new _ (List.mem_map_of_mem (formerEntry one)) _ hd _ hk name
  let L := localNamesLe (canonical prior) m
  have ne1 : ConLeche.natName ≠ leName := by decide
  have ne2 : ConLeche.natSuccName ≠ leName := by decide
  have ne3 : ConLeche.natName ≠ .anonymous := by decide
  have ne4 : ConLeche.natSuccName ≠ .anonymous := by decide
  have ne5 : leName ≠ .anonymous := by decide
  -- A constant read as a named dependency is an old slot with that name.
  have dep (e : Expr) (n : ConLeche.Name) (nn : n ≠ leName) (nz : n ≠ .anonymous)
      (read : Reserved.namedTerm L [] e = .const n []) :
      ∃ c, e = .const c [] ∧ canonical prior c = some n ∧ c ≠ m.former.index := by
    obtain ⟨c,rfl,key⟩ := readConst read
    have rd := readNamed key nz
    by_cases same : c = m.former.index
    · simp only [L,localNamesLe,same,ite_true] at rd
      exact absurd (Option.some.inj rd).symm nn
    · simp only [L,localNamesLe,same,ite_false] at rd
      exact ⟨c,rfl,rd,same⟩
  have fam (e : Expr) (read : Reserved.namedTerm L [] e = .const leName []) :
      e = .const m.former.index [] := by
    obtain ⟨c,rfl,key⟩ := readConst read
    have rd := readNamed key ne5
    by_cases same : c = m.former.index
    · rw [same]
    · simp only [L,localNamesLe,same,ite_false] at rd
      exact (noOld c rd).elim
  have bvar (e : Expr) (i : Nat) (read : Reserved.namedTerm L [] e = .bvar i) : e = .bvar i := readBvar read
  have leAppRead (e : Expr) (i : Nat) (j : ConLeche.Expr)
      (read : Reserved.namedTerm L [] e = leAppC (.bvar i) j) :
      ∃ z, e = leApp m.former.index (.bvar i) z ∧ Reserved.namedTerm L [] z = j := by
    obtain ⟨x1,x2,rfl,r1,r2⟩ := readApp read
    obtain ⟨x3,x4,rfl,r3,r4⟩ := readApp r1
    exact ⟨x2,by rw [fam x3 r3,bvar x4 i r4]; rfl,r2⟩
  -- the former
  obtain ⟨a1,d1,hm1,ra1,rd1⟩ := readPi ft
  obtain ⟨c1,rfl,cn1,cne1⟩ := dep a1 ConLeche.natName ne1 ne3 ra1
  obtain ⟨a2,z2,rfl,ra2,rz2⟩ := readPi rd1
  obtain ⟨c2,rfl,cn2,cne2⟩ := dep a2 ConLeche.natName ne1 ne3 ra2
  have sz := readSortZero (L := L) (e := z2) (by simpa using rz2)
  -- refl
  obtain ⟨b1,e1,hr1,rb1,re1⟩ := readPi rt
  obtain ⟨c3,rfl,cn3,cne3⟩ := dep b1 ConLeche.natName ne1 ne3 rb1
  obtain ⟨z3,hz3,rz3⟩ := leAppRead e1 0 (.bvar 0) re1
  have bz3 := readBvar (L := L) (e := z3) rz3
  -- step
  obtain ⟨s1,t1,hs1,rs1,rt1⟩ := readPi st
  obtain ⟨c4,rfl,cn4,cne4⟩ := dep s1 ConLeche.natName ne1 ne3 rs1
  obtain ⟨s2,t2,rfl,rs2,rt2⟩ := readPi rt1
  obtain ⟨c5,rfl,cn5,cne5⟩ := dep s2 ConLeche.natName ne1 ne3 rs2
  obtain ⟨s3,t3,rfl,rs3,rt3⟩ := readPi rt2
  obtain ⟨z6,hz6,rz6⟩ := leAppRead s3 1 (.bvar 0) rs3
  have bz6 := readBvar (L := L) (e := z6) rz6
  obtain ⟨z7,hz7,rz7⟩ := leAppRead t3 2 (.app (.const ConLeche.natSuccName []) (.bvar 1)) rt3
  obtain ⟨y1,y2,rfl,ry1,ry2⟩ := readApp rz7
  obtain ⟨c7,rfl,cn7,cne7⟩ := dep y1 ConLeche.natSuccName ne2 ne4 ry1
  have by2 := readBvar (L := L) (e := y2) ry2
  have e2 : c2 = c1 := inj _ _ _ cn2 cn1
  have e3 : c3 = c1 := inj _ _ _ cn3 cn1
  have e4 : c4 = c1 := inj _ _ _ cn4 cn1
  have e5 : c5 = c1 := inj _ _ _ cn5 cn1
  subst e2 e3 e4 e5
  subst bz3 bz6 by2
  rw [hz3] at hr1
  rw [hz6,hz7] at hs1
  exact ⟨refl,step,c5,c7,ctors,u,p,rn,sn,cn5,cn7,cne5,cne7,by rw [hm1,sz]; rfl,hr1,hs1⟩

theorem nodupSnd {α β : Type} (l : List (α × β)) (h : (l.map Prod.snd).Nodup) {x y : α × β}
    (hx : x ∈ l) (hy : y ∈ l) (e : x.2 = y.2) : x = y := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact absurd (e ▸ List.mem_map_of_mem hy') h.1
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd (e ▸ List.mem_map_of_mem hx') h.1
      · exact ih h.2 hx' hy'

/-- Names in an admitted history have a unique slot. -/
theorem canonicalInj {xs Γ} (h : Admits xs Γ) :
    ∀ i j n, canonical xs i = some n → canonical xs j = some n → i = j := by
  intro i j n hi hj
  have := nodupSnd _ (namesDistinct h) (canonicalEntry hi) (canonicalEntry hj) rfl
  exact (Prod.mk.inj this).1

end VLean.TermAdmission.ReservedNatLeShape
