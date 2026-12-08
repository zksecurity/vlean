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

theorem leFamilyRecord : Reserved.generatedFamilies.lookup leName =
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


/-! ## Stuck constant applications

A constant with no stored value that is neither a recursor, a primitive
operation nor a Nat constructor does not reduce, with zero, one or two arguments. -/

theorem spineApp2Const {c : Nat} {us : List Level} {x y h : Expr} {xs : List Expr}
    (sp : Spine (.app (.app (.const c us) x) y) h xs) : xs = [x,y] ∧ h = .const c us := by
  cases sp with
  | spine_head _ nope => exact (nope _ _ rfl).elim
  | spine_app _ _ _ _ fn =>
    obtain ⟨rfl,rfl⟩ := spineAppConst fn
    exact ⟨rfl,rfl⟩

private theorem noPrefix2 {Γ : Context} {f : Nat} {x y : Expr}
    (notRec : Γ.1.kind f ≠ .recursorSlot) {e : Expr}
    (shape : e = .const f [] ∨ e = .app (.const f []) x ∨ e = .app (.app (.const f []) x) y)
    {w : RecursorRows.Row} (p : RecursorRows.Prefix Γ.1 Γ.2 e w) : False := by
  obtain ⟨kind,_,sp,_⟩ := p
  rcases shape with rfl | rfl | rfl
  · have := (spineConst sp).1
    simp at this
  · obtain ⟨_,eq⟩ := spineAppConst sp
    obtain ⟨rfl,_⟩ := Expr.const.inj eq
    exact notRec kind
  · obtain ⟨_,eq⟩ := spineApp2Const sp
    obtain ⟨rfl,_⟩ := Expr.const.inj eq
    exact notRec kind

private theorem noFire2 {f : Nat} {x y : Expr} {e : Expr}
    (shape : e = .const f [] ∨ e = .app (.const f []) x ∨ e = .app (.app (.const f []) x) y)
    {w : QuotientRows.Row} {vs : List Level} {n : Nat}
    (hn : 3 ≤ n) {out : Expr} {red : Expr → Expr → Prop}
    (fire : QuotientRows.Fire red w vs n e out) : False := by
  obtain ⟨sp,len,args,_⟩ := fire
  rcases shape with rfl | rfl | rfl
  · rw [(spineConst sp).1] at args; simp at args
  · rw [(spineAppConst sp).1] at args
    have := congrArg List.length args
    simp at this
    omega
  · rw [(spineApp2Const sp).1] at args
    have := congrArg List.length args
    simp at this
    omega

theorem noSpineRed {Γ : Context} {f : Nat} {x y : Expr}
    (noValue : ∀ v p, ¬ Γ.1.constValue f v p) (notRec : Γ.1.kind f ≠ .recursorSlot)
    (cls : Γ.1.natOpClass f = 0) (ctor : ∀ b, Γ.1.natCtorAddress f ≠ some b)
    {e out : Expr} (shape : e = .const f [] ∨ e = .app (.const f []) x ∨ e = .app (.app (.const f []) x) y)
    (step : Core.Red Γ.1 Γ.2 e out) : False := by
  have h : Recursive.Full Γ.1 Γ.2 (.red e out) := step
  clear step
  generalize he : Core.Recursive.Fact.red e out = fact at h
  induction h generalizing e out with
  | step _ row _ ih =>
    cases he
    have shape' := shape
    rcases shape with rfl | rfl | rfl
    · cases row with
      | core row =>
        cases row with
        | reduce r => cases r
        | base row =>
          cases row with
          | red_trans _ _ _ read _ _ => exact ih _ read shape' rfl
          | red_delta _ _ _ _ _ _ _ _ _ _ value _ _ _ => exact noValue _ _ value
      | iota row => cases row <;> (first | exact noPrefix2 notRec shape' ‹_›)
      | lift row =>
        cases row with
        | red_quot_lift _ _ _ _ _ _ _ _ _ _ fire _ _ => exact noFire2 shape' (by decide) fire
      | ind row =>
        cases row with
        | red_quot_ind _ _ _ _ _ _ _ _ fire _ => exact noFire2 shape' (by decide) fire
    · cases row with
      | core row =>
        cases row with
        | reduce r => cases r
        | base row =>
          cases row with
          | red_trans _ _ _ read _ _ => exact ih _ read shape' rfl
          | red_app _ _ _ s _ => exact ih _ s (.inl rfl) rfl
          | red_nat_succ_lit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ address => exact ctor true ‹Γ.1.natCtorAddress f = some true›
      | iota row => cases row <;> (first | exact noPrefix2 notRec shape' ‹_›)
      | lift row =>
        cases row with
        | red_quot_lift _ _ _ _ _ _ _ _ _ _ fire _ _ => exact noFire2 shape' (by decide) fire
      | ind row =>
        cases row with
        | red_quot_ind _ _ _ _ _ _ _ _ fire _ => exact noFire2 shape' (by decide) fire
    · cases row with
      | core row =>
        cases row with
        | reduce r => cases r
        | base row =>
          cases row with
          | red_trans _ _ _ read _ _ => exact ih _ read shape' rfl
          | red_app _ _ _ s _ => exact ih _ s (.inr (.inl rfl)) rfl
          | _ => first | (exfalso; omega) | skip
      | iota row => cases row <;> (first | exact noPrefix2 notRec shape' ‹_›)
      | lift row =>
        cases row with
        | red_quot_lift _ _ _ _ _ _ _ _ _ _ fire _ _ => exact noFire2 shape' (by decide) fire
      | ind row =>
        cases row with
        | red_quot_ind _ _ _ _ _ _ _ _ fire _ => exact noFire2 shape' (by decide) fire


/-! ## Telescopes -/

theorem indMemberNil {s : Nat} {b : Bool} (h : IndMember s [] b) : b = false := by
  generalize e : ([] : List Expr) = block at h
  cases h with
  | ind_member_nil => rfl
  | ind_member_snoc _ _ _ _ _ => simp at e

theorem occursConstNe {c d : Nat} {us vs : List Level} (ne : c ≠ d)
    (h : Occurs (.const c us) [.const d vs] true) : False := by
  cases h with
  | occurs_const _ _ _ _ member =>
    generalize e : [Expr.const d vs] = block at member
    generalize f : true = flag at member
    cases member with
    | ind_member_nil => simp at e
    | ind_member_snoc entry us p b prev =>
      cases p with
      | nil =>
        simp at e
        obtain ⟨rfl,_⟩ := e
        rw [indMemberNil prev] at f
        simp [ne] at f
      | cons q p => simp at e

theorem occursApp2 {c : Nat} {us vs : List Level} {x y : Expr}
    (h : Occurs (.app (.app (.const c us) x) y) [.const c vs] false) : False := by
  generalize hb : false = b at h
  cases h with
  | occurs_leaf _ _ leaf => simp [occurrenceLeaf] at leaf
  | occurs_app _ _ _ left right first second =>
    have : left = false := by
      cases left with
      | false => rfl
      | true => simp at hb
    subst this
    exact occursApp first

/-- The former `Nat → Nat → Prop` opens two parameters-or-indices and ends in `Prop`. -/
theorem opensFormerLe {ann : Nat → Option Nat} {Γ : Context} {nat : Nat} {r : Level} {xs ds : List Expr}
    {z : Expr}
    (h : Opens ann Γ false 0 (formerTypeAt nat) xs ds z) (reach : Reduces Γ z (.sort r)) :
    ∃ a b, xs = [.fvar a (.const nat []),.fvar b (.const nat [])] ∧
      ds = [.const nat [],.const nat []] ∧ z = .sort .zero := by
  cases h with
  | nil =>
    rcases reach with h | h
    · cases h
    · exact (noPiRed h).elim
  | pi head stripped _ _ _ _ _ inst tail =>
    rcases head with h | ⟨_,red⟩
    · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
      rw [NaturalGeneral.stripsConst (stripped rfl)] at inst ⊢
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
          rw [NaturalGeneral.stripsConst (stripped2 rfl)] at inst2 ⊢
          rw [instPlug inst2] at tail2
          simp only [Core.Families.Example.plug] at tail2
          obtain ⟨rfl,rfl,rfl⟩ := NaturalGeneral.opensSort tail2
          exact ⟨_,_,rfl,rfl,rfl⟩
        · exact (noPiRed red).elim
    · exact (noPiRed red).elim

theorem stripsApp2 {ann : Nat → Option Nat} {c : Nat} {us : List Level} {x y out : Expr}
    (h : Strips ann (.app (.app (.const c us) x) y) out) (plain : ann c ≠ some 2) :
    out = .app (.app (.const c us) x) y := by
  cases h with
  | keep => rfl
  | wrapper sp arity _ =>
    obtain ⟨args,eq⟩ := spineApp2Const sp
    obtain ⟨rfl,rfl⟩ := Expr.const.inj eq
    rw [args] at arity
    exact (plain arity).elim

/-- The raw refl telescope under one shared parameter. -/
theorem opensReflLe {ann : Nat → Option Nat} {Γ : Context} {nat f : Nat} {xs ds : List Expr} {z : Expr}
    (h : Opens ann Γ true 1 (reflTypeAt nat f) xs ds z) :
    ∃ d X, xs = [.fvar d X] ∧ ds = [.const nat []] ∧ z = leApp f (.fvar d X) (.fvar d X) := by
  cases h with
  | pi head stripped annotation _ _ _ _ inst tail =>
    rcases head with h | ⟨bad,_⟩
    · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
      rw [instPlug inst] at tail
      simp only [Core.Families.Example.plug,leApp] at tail
      cases tail with
      | nil => exact ⟨_,_,rfl,rfl,rfl⟩
      | pi head2 =>
        rcases head2 with h | ⟨bad,_⟩
        · cases h
        · cases bad
    · cases bad

/-- The raw step telescope under one shared parameter. -/
theorem opensStepLe {ann : Nat → Option Nat} {Γ : Context} {nat sc f : Nat} {xs ds : List Expr} {z : Expr}
    (h : Opens ann Γ true 1 (stepTypeAt nat sc f) xs ds z) (plain : ann f ≠ some 2) (ends : z.isPi = false) :
    ∃ d X d2 d3, xs = [.fvar d X,.fvar d2 (.const nat []),
        .fvar d3 (leApp f (.fvar d X) (.fvar d2 (.const nat [])))] ∧
      ds = [.const nat [],.const nat [],leApp f (.fvar d X) (.fvar d2 (.const nat []))] ∧
      z = leApp f (.fvar d X) (.app (.const sc []) (.fvar d2 (.const nat []))) := by
  cases h with
  | pi head stripped annotation _ _ _ _ inst tail =>
    rcases head with h | ⟨bad,_⟩
    · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
      rw [instPlug inst] at tail
      simp only [Core.Families.Example.plug,leApp] at tail
      cases tail with
      | nil => simp [Expr.isPi] at ends
      | pi head2 stripped2 _ _ _ _ _ inst2 tail2 =>
        rcases head2 with h | ⟨bad,_⟩
        · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
          rw [NaturalGeneral.stripsConst (stripped2 rfl)] at inst2 ⊢
          rw [instPlug inst2] at tail2
          simp only [Core.Families.Example.plug,leApp] at tail2
          cases tail2 with
          | nil => simp [Expr.isPi] at ends
          | pi head3 stripped3 _ _ _ _ _ inst3 tail3 =>
            rcases head3 with h | ⟨bad,_⟩
            · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
              have s3 := stripsApp2 (stripped3 rfl) plain
              rw [s3] at inst3 ⊢
              rw [instPlug inst3] at tail3
              simp only [Core.Families.Example.plug,leApp] at tail3
              cases tail3 with
              | nil => exact ⟨_,_,_,_,rfl,rfl,rfl⟩
              | pi head4 =>
                rcases head4 with h | ⟨bad,_⟩
                · cases h
                · cases bad
            · cases bad
        · cases bad
    · cases bad

/-! ## Recursive fields -/

theorem opensStuck2 {ann : Nat → Option Nat} {Γ : Context} {p f : Nat} {x y : Expr}
    {xs ds : List Expr} {z : Expr} (noValue : ∀ v q, ¬ Γ.1.constValue f v q)
    (notRec : Γ.1.kind f ≠ .recursorSlot) (cls : Γ.1.natOpClass f = 0)
    (ctor : ∀ b, Γ.1.natCtorAddress f ≠ some b)
    (h : Opens ann Γ false p (.app (.app (.const f []) x) y) xs ds z) :
    xs = [] ∧ ds = [] ∧ z = .app (.app (.const f []) x) y := by
  cases h with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | pi head =>
    rcases head with h | ⟨_,red⟩
    · cases h
    · exact (noSpineRed noValue notRec cls ctor (.inr (.inr rfl)) red).elim

theorem appsApp2Const {c : Nat} {us : List Level} {a a' b' : Expr} {is : List Expr}
    (h : apps (.const c us) (a :: is) = .app (.app (.const c us) a') b') : is = [b'] ∧ a = a' := by
  rcases List.eq_nil_or_concat is with rfl | ⟨xs,y,rfl⟩
  · simp only [apps,List.foldl_cons,List.foldl_nil] at h
    cases (Expr.app.inj h).1
  · simp only [apps,List.foldl_cons,List.concat_eq_append,List.foldl_append,List.foldl_nil] at h
    obtain ⟨h1,h2⟩ := Expr.app.inj h
    subst h2
    have := appsAppConst (is := xs) (a := a) (a' := a') h1
    exact ⟨by rw [this.1]; rfl,this.2⟩

theorem recFieldsFirst {ann : Nat → Option Nat} {ΓF : Context} {b : Block} {m : Member}
    {params : List Expr} {minDepth : Nat} {motive recApplied x : Expr} {nat f : Nat}
    {hs cs ws rs : List Expr} {flag : Bool}
    (fam : recursiveFamily b m = .const f []) (ne : nat ≠ f)
    (h : RecursiveFields ann ΓF b m params minDepth motive recApplied [x] [.const nat []] hs cs ws rs flag) :
    hs = [] ∧ cs = [] := by
  generalize ef : [x] = fs at h
  generalize ed : [Expr.const nat []] = ds at h
  cases h with
  | nil => simp at ef
  | plain fields domains hyps calls walked recursiveFields x' domain _ step absent =>
    obtain ⟨hf,_⟩ := snocInj (show fields ++ [x'] = [] ++ [x] from ef.symm)
    obtain ⟨hd,_⟩ := snocInj (show domains ++ [domain] = [] ++ [Expr.const nat []] from ed.symm)
    subst hf; subst hd
    exact NaturalGeneral.RecursiveFields.noFields step
  | erased fields domains hyps calls walked recursiveFields args argumentDomains x' domain terminal cursor _ step view absent =>
    obtain ⟨_,hd⟩ := snocInj (show domains ++ [domain] = [] ++ [Expr.const nat []] from ed.symm)
    subst hd
    have occ := view.occurs
    rw [fam] at occ
    exact (occursConstNe ne occ).elim
  | recursive fields domains hyps calls walked recursiveFields args argumentDomains indices
      x' domain terminal cursor hypType call hypDepth _ step view target _ hyp recur =>
    obtain ⟨_,hd⟩ := snocInj (show domains ++ [domain] = [] ++ [Expr.const nat []] from ed.symm)
    subst hd
    have occ := view.occurs
    rw [fam] at occ
    exact (occursConstNe ne occ).elim

/-- The two fields of the step telescope: a plain Nat and a recursive proof. -/
theorem recFieldsStep {ann : Nat → Option Nat} {ΓF : Context} {b : Block} {m : Member}
    {P : Expr} {minDepth : Nat} {motive recApplied x1 x2 : Expr} {nat f : Nat}
    {hs cs ws rs : List Expr} {flag : Bool}
    (fam : recursiveFamily b m = .const f []) (ne : nat ≠ f)
    (noValue : ∀ v q, ¬ ΓF.1.constValue f v q) (notRec : ΓF.1.kind f ≠ .recursorSlot)
    (cls : ΓF.1.natOpClass f = 0) (ctor : ∀ b, ΓF.1.natCtorAddress f ≠ some b)
    (h : RecursiveFields ann ΓF b m [P] minDepth motive recApplied [x1,x2]
      [.const nat [],leApp f P x1] hs cs ws rs flag) :
    ∃ hd, hs = [.fvar hd (.app (.app motive x1) x2)] ∧ cs = [.app (.app recApplied x1) x2] := by
  generalize ef : [x1,x2] = fs at h
  generalize ed : [Expr.const nat [],leApp f P x1] = ds at h
  have reduces {u v : Expr} (r : Reduces ΓF u v) (s : u = leApp f P x1) : v = u := by
    rcases r with r | r
    · exact r.symm
    · exact (noSpineRed noValue notRec cls ctor (.inr (.inr s)) r).elim
  cases h with
  | nil => simp at ef
  | plain fields domains hyps calls walked recursiveFields x' domain _ step absent =>
    obtain ⟨_,hd⟩ := snocInj (show domains ++ [domain] = [Expr.const nat []] ++ [leApp f P x1] from ed.symm)
    subst hd
    rw [fam] at absent
    exact (occursApp2 absent).elim
  | erased fields domains hyps calls walked recursiveFields args argumentDomains x' domain terminal cursor _ step view absent =>
    obtain ⟨_,hd⟩ := snocInj (show domains ++ [domain] = [Expr.const nat []] ++ [leApp f P x1] from ed.symm)
    subst hd
    obtain ⟨_,_,rfl⟩ := opensStuck2 noValue notRec cls ctor view.opens
    rw [reduces view.reduces rfl,fam] at absent
    exact (occursApp2 absent).elim
  | recursive fields domains hyps calls walked recursiveFields args argumentDomains indices
      x' domain terminal cursor hypType call hypDepth _ step view target _ hyp recur =>
    obtain ⟨hf,hx⟩ := snocInj (show fields ++ [x'] = [x1] ++ [x2] from ef.symm)
    obtain ⟨hd,hdd⟩ := snocInj (show domains ++ [domain] = [Expr.const nat []] ++ [leApp f P x1] from ed.symm)
    subst hf; subst hd; subst hx; subst hdd
    obtain ⟨rfl,_,rfl⟩ := opensStuck2 noValue notRec cls ctor view.opens
    rw [reduces view.reduces rfl,fam] at target
    have target' : apps (.const f []) (P :: indices) = leApp f P x1 := target.symm
    obtain ⟨rfl,_⟩ := appsApp2Const target'
    obtain ⟨rfl,rfl⟩ := recFieldsFirst fam ne step
    rw [NaturalGeneral.ClosePi.raw hyp,NaturalGeneral.CloseLam.raw recur]
    exact ⟨hypDepth,rfl,rfl⟩


/-! ## The opened locals of the certificate, at arbitrary depths -/

def aV (nat dA : Nat) : Expr := .fvar dA (.const nat [])
def motTy (nat f dA : Nat) : Expr :=
  .pi (.const nat []) (.pi (leApp f (aV nat dA) (.bvar 0)) (.sort .zero))
def motV (nat f dA mD : Nat) : Expr := .fvar mD (motTy nat f dA)
def reflMinorTy (nat f refl dA mD : Nat) : Expr :=
  .app (.app (motV nat f dA mD) (aV nat dA)) (.app (.const refl []) (aV nat dA))
def reflV (nat f refl dA mD rD : Nat) : Expr := .fvar rD (reflMinorTy nat f refl dA mD)
def xV (nat xD : Nat) : Expr := .fvar xD (.const nat [])
def hV (nat f dA xD hD : Nat) : Expr := .fvar hD (leApp f (aV nat dA) (xV nat xD))
def ihV (nat f dA mD xD hD iD : Nat) : Expr :=
  .fvar iD (.app (.app (motV nat f dA mD) (xV nat xD)) (hV nat f dA xD hD))
def stepMinorTy (nat sc f step dA mD xD hD iD : Nat) : Expr :=
  closePiRaw [xV nat xD,hV nat f dA xD hD,ihV nat f dA mD xD hD iD]
    (.app (.app (motV nat f dA mD) (.app (.const sc []) (xV nat xD)))
      (apps (.const step []) [aV nat dA,xV nat xD,hV nat f dA xD hD]))
def stepV (nat sc f step dA mD sD xD hD iD : Nat) : Expr :=
  .fvar sD (stepMinorTy nat sc f step dA mD xD hD iD)
def ibV (nat bD : Nat) : Expr := .fvar bD (.const nat [])
def majV (nat f dA bD jD : Nat) : Expr := .fvar jD (leApp f (aV nat dA) (ibV nat bD))

theorem recClose (nat sc f refl step dA mD rD sD bD jD xD hD iD : Nat)
    (h1 : dA < mD) (h2 : mD < rD) (h3 : rD < sD) (h4 : sD < bD) (h5 : bD < jD)
    (h6 : sD < xD) (h7 : xD < hD) (h8 : hD < iD) :
    closePiRaw [aV nat dA,motV nat f dA mD,reflV nat f refl dA mD rD,
      stepV nat sc f step dA mD sD xD hD iD,ibV nat bD,majV nat f dA bD jD]
      (.app (.app (motV nat f dA mD) (ibV nat bD)) (majV nat f dA bD jD)) = recTypeAt nat sc f refl step := by
  have edAmD : dA ≠ mD := by omega
  have edArD : dA ≠ rD := by omega
  have edAsD : dA ≠ sD := by omega
  have edAbD : dA ≠ bD := by omega
  have edAjD : dA ≠ jD := by omega
  have edAxD : dA ≠ xD := by omega
  have edAhD : dA ≠ hD := by omega
  have edAiD : dA ≠ iD := by omega
  have emDrD : mD ≠ rD := by omega
  have emDsD : mD ≠ sD := by omega
  have emDbD : mD ≠ bD := by omega
  have emDjD : mD ≠ jD := by omega
  have emDxD : mD ≠ xD := by omega
  have emDhD : mD ≠ hD := by omega
  have emDiD : mD ≠ iD := by omega
  have erDsD : rD ≠ sD := by omega
  have erDbD : rD ≠ bD := by omega
  have erDjD : rD ≠ jD := by omega
  have esDbD : sD ≠ bD := by omega
  have esDjD : sD ≠ jD := by omega
  have ebDjD : bD ≠ jD := by omega
  have exDhD : xD ≠ hD := by omega
  have exDiD : xD ≠ iD := by omega
  have ehDiD : hD ≠ iD := by omega
  simp [closePiRaw,abstractLocal,aV,motV,motTy,reflV,reflMinorTy,stepV,stepMinorTy,xV,hV,ihV,ibV,majV,apps,
    recTypeAt,motTAt,reflMinorTAt,stepMinorTAt,leApp,edAmD, Ne.symm edAmD, edArD, Ne.symm edArD, edAsD, Ne.symm edAsD, edAbD, Ne.symm edAbD, edAjD, Ne.symm edAjD, edAxD, Ne.symm edAxD, edAhD, Ne.symm edAhD, edAiD, Ne.symm edAiD, emDrD, Ne.symm emDrD, emDsD, Ne.symm emDsD, emDbD, Ne.symm emDbD, emDjD, Ne.symm emDjD, emDxD, Ne.symm emDxD, emDhD, Ne.symm emDhD, emDiD, Ne.symm emDiD, erDsD, Ne.symm erDsD, erDbD, Ne.symm erDbD, erDjD, Ne.symm erDjD, esDbD, Ne.symm esDbD, esDjD, Ne.symm esDjD, ebDjD, Ne.symm ebDjD, exDhD, Ne.symm exDhD, exDiD, Ne.symm exDiD, ehDiD, Ne.symm ehDiD]

theorem reflClose (nat sc f refl step dA mD rD sD xD hD iD : Nat)
    (h1 : dA < mD) (h2 : mD < rD) (h3 : rD < sD) (h6 : sD < xD) (h7 : xD < hD) (h8 : hD < iD) :
    closeLamRaw [aV nat dA,motV nat f dA mD,reflV nat f refl dA mD rD,
      stepV nat sc f step dA mD sD xD hD iD] (reflV nat f refl dA mD rD) = reflRhsAt nat sc f refl step := by
  have edAmD : dA ≠ mD := by omega
  have edArD : dA ≠ rD := by omega
  have edAsD : dA ≠ sD := by omega
  have edAxD : dA ≠ xD := by omega
  have edAhD : dA ≠ hD := by omega
  have edAiD : dA ≠ iD := by omega
  have emDrD : mD ≠ rD := by omega
  have emDsD : mD ≠ sD := by omega
  have emDxD : mD ≠ xD := by omega
  have emDhD : mD ≠ hD := by omega
  have emDiD : mD ≠ iD := by omega
  have erDsD : rD ≠ sD := by omega
  have erDxD : rD ≠ xD := by omega
  have erDhD : rD ≠ hD := by omega
  have erDiD : rD ≠ iD := by omega
  have esDxD : sD ≠ xD := by omega
  have esDhD : sD ≠ hD := by omega
  have esDiD : sD ≠ iD := by omega
  have exDhD : xD ≠ hD := by omega
  have exDiD : xD ≠ iD := by omega
  have ehDiD : hD ≠ iD := by omega
  simp [closeLamRaw,closePiRaw,abstractLocal,aV,motV,motTy,reflV,reflMinorTy,stepV,stepMinorTy,xV,hV,ihV,apps,
    reflRhsAt,motTAt,reflMinorTAt,stepMinorTAt,leApp,edAmD, Ne.symm edAmD, edArD, Ne.symm edArD, edAsD, Ne.symm edAsD, edAxD, Ne.symm edAxD, edAhD, Ne.symm edAhD, edAiD, Ne.symm edAiD, emDrD, Ne.symm emDrD, emDsD, Ne.symm emDsD, emDxD, Ne.symm emDxD, emDhD, Ne.symm emDhD, emDiD, Ne.symm emDiD, erDsD, Ne.symm erDsD, erDxD, Ne.symm erDxD, erDhD, Ne.symm erDhD, erDiD, Ne.symm erDiD, esDxD, Ne.symm esDxD, esDhD, Ne.symm esDhD, esDiD, Ne.symm esDiD, exDhD, Ne.symm exDhD, exDiD, Ne.symm exDiD, ehDiD, Ne.symm ehDiD]

theorem stepClose (nat sc f refl step r dA mD rD sD xD hD iD : Nat)
    (h1 : dA < mD) (h2 : mD < rD) (h3 : rD < sD) (h6 : sD < xD) (h7 : xD < hD) (h8 : hD < iD) :
    closeLamRaw [aV nat dA,motV nat f dA mD,reflV nat f refl dA mD rD,
      stepV nat sc f step dA mD sD xD hD iD,xV nat xD,hV nat f dA xD hD]
      (.app (.app (.app (stepV nat sc f step dA mD sD xD hD iD) (xV nat xD)) (hV nat f dA xD hD))
        (.app (.app (apps (.const r []) [aV nat dA,motV nat f dA mD,reflV nat f refl dA mD rD,
          stepV nat sc f step dA mD sD xD hD iD]) (xV nat xD)) (hV nat f dA xD hD))) =
      stepRhsAt nat sc f refl step r := by
  have edAmD : dA ≠ mD := by omega
  have edArD : dA ≠ rD := by omega
  have edAsD : dA ≠ sD := by omega
  have edAxD : dA ≠ xD := by omega
  have edAhD : dA ≠ hD := by omega
  have edAiD : dA ≠ iD := by omega
  have emDrD : mD ≠ rD := by omega
  have emDsD : mD ≠ sD := by omega
  have emDxD : mD ≠ xD := by omega
  have emDhD : mD ≠ hD := by omega
  have emDiD : mD ≠ iD := by omega
  have erDsD : rD ≠ sD := by omega
  have erDxD : rD ≠ xD := by omega
  have erDhD : rD ≠ hD := by omega
  have erDiD : rD ≠ iD := by omega
  have esDxD : sD ≠ xD := by omega
  have esDhD : sD ≠ hD := by omega
  have esDiD : sD ≠ iD := by omega
  have exDhD : xD ≠ hD := by omega
  have exDiD : xD ≠ iD := by omega
  have ehDiD : hD ≠ iD := by omega
  simp [closeLamRaw,closePiRaw,abstractLocal,aV,motV,motTy,reflV,reflMinorTy,stepV,stepMinorTy,xV,hV,ihV,apps,
    stepRhsAt,motTAt,reflMinorTAt,stepMinorTAt,leApp,edAmD, Ne.symm edAmD, edArD, Ne.symm edArD, edAsD, Ne.symm edAsD, edAxD, Ne.symm edAxD, edAhD, Ne.symm edAhD, edAiD, Ne.symm edAiD, emDrD, Ne.symm emDrD, emDsD, Ne.symm emDsD, emDxD, Ne.symm emDxD, emDhD, Ne.symm emDhD, emDiD, Ne.symm emDiD, erDsD, Ne.symm erDsD, erDxD, Ne.symm erDxD, erDhD, Ne.symm erDhD, erDiD, Ne.symm erDiD, esDxD, Ne.symm esDxD, esDhD, Ne.symm esDhD, esDiD, Ne.symm esDiD, exDhD, Ne.symm exDhD, exDiD, Ne.symm exDiD, ehDiD, Ne.symm ehDiD]

/-! ## Level instantiation at no universes -/

/-- Terms whose only levels are `0` and whose constants carry no levels. -/
def PlainLevels : Expr → Prop
  | .bvar _ => True
  | .sort u => u = .zero
  | .const _ us => us = []
  | .app a b | .lam a b | .pi a b => PlainLevels a ∧ PlainLevels b
  | _ => False

theorem linstId {us : List Level} {e out : Expr} (h : LInst e us out) (plain : PlainLevels e) : out = e := by
  induction h with
  | linst_skip => rfl
  | linst_sort u v _ _ subst =>
    have : u = .zero := plain
    subst this
    cases subst <;> rfl
  | linst_const c vs ws _ _ subst =>
    have : vs = [] := plain
    subst this
    rw [NaturalGeneral.linstaNil subst]
  | linst_proj => exact plain.elim
  | linst_app _ _ _ _ _ _ _ _ iha ihb => rw [iha plain.1,ihb plain.2]
  | linst_lam _ _ _ _ _ _ _ _ iha ihb => rw [iha plain.1,ihb plain.2]
  | linst_pi _ _ _ _ _ _ _ _ iha ihb => rw [iha plain.1,ihb plain.2]
  | linst_let => exact plain.elim

theorem formerPlain (nat : Nat) : PlainLevels (formerTypeAt nat) := by
  simp [formerTypeAt,PlainLevels]
theorem reflPlain (nat f : Nat) : PlainLevels (reflTypeAt nat f) := by
  simp [reflTypeAt,leApp,PlainLevels]
theorem stepPlain (nat sc f : Nat) : PlainLevels (stepTypeAt nat sc f) := by
  simp [stepTypeAt,leApp,PlainLevels]

/-! ## The shape theorem -/

private theorem positiveAtZero (u : Level) : positive u = decide (0 < value (fun _ => 0) u) := by
  induction u with
  | zero => rfl
  | param => rfl
  | succ a ih => simp [positive,value]
  | max a b ih kh =>
    have eq : 0 < max (value (fun _ => 0) a) (value (fun _ => 0) b) ↔
      0 < value (fun _ => 0) a ∨ 0 < value (fun _ => 0) b := by omega
    simp [positive,value,ih,kh,eq,Bool.decide_or]
  | imax a b ih kh =>
    by_cases zero : value (fun _ => 0) b = 0
    · simp [positive,value,kh,zero]
    · have h : 0 < value (fun _ => 0) b := Nat.pos_of_ne_zero zero
      have pos : 0 < max (value (fun _ => 0) a) (value (fun _ => 0) b) := by omega
      simp [positive,value,kh,zero,h,pos]

/-- A block level that agrees with zero is not positive. -/
theorem notPositiveOfZero {l : Level} (same : BlockLevel .zero l) : positive l = false := by
  have h := BlockLevel.eval same ⟨fun _ => .anonymous,fun _ => .anonymous⟩ (fun _ => 0)
  rw [readLevel,readLevel] at h
  simp only [value] at h
  rw [positiveAtZero]
  simp only [decide_eq_false_iff_not]
  omega

theorem leShape {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block} {m : Member}
    {prior : List Declaration} {refl step : Constructor} {nat sc : Nat}
    (family : RecursiveMember roles ann before b m) (ident : LeIdentity prior b m refl step nat sc)
    (plain : ann m.former.index ≠ some 2)
    (noValue : ∀ v q, ¬ before.1.constValue m.former.index v q)
    (notRec : (withTypes before b roles b.formers).1.kind m.former.index ≠ .recursorSlot)
    (cls : (withTypes before b roles b.formers).1.natOpClass m.former.index = 0)
    (ctorAddr : ∀ c, (withTypes before b roles b.formers).1.natCtorAddress m.former.index ≠ some c) :
    b.large = false ∧ m.isK = false ∧ m.numIndices = 1 ∧ refl.numFields = 0 ∧ step.numFields = 2 ∧
      m.recursor.type = recTypeAt nat sc m.former.index refl.index step.index ∧
      refl.rhs = reflRhsAt nat sc m.former.index refl.index step.index ∧
      step.rhs = stepRhsAt nat sc m.former.index refl.index step.index m.recursor.index := by
  obtain ⟨result,l,ps,is,pds,ids,minors,motiveDepth,majorDepth,shifted,terminal,motiveType,erasure,recursion,
    opening,elim,nm,ne,nr,_,constructors,rec⟩ := family.shape
  have uni : universes b.numUniverses b.large.toNat = [] := by simp [universes,ident.universes]
  have shift := opening.shift
  rw [ident.former,uni] at shift
  have shiftEq := linstId shift (formerPlain nat)
  have tele := opening.telescope
  rw [shiftEq] at tele
  obtain ⟨dA,dB,hps,_,hterm⟩ := opensFormerLe tele opening.resultSort
  have ps1 : ps.length = 1 := opening.paramCount.trans ident.params
  obtain ⟨pA,rfl⟩ := List.length_eq_one_iff.mp ps1
  simp only [List.singleton_append,List.cons.injEq] at hps
  obtain ⟨rfl,rfl⟩ := hps
  have resultEq : result = .zero := by
    have r := opening.resultSort
    rw [hterm] at r
    rcases r with r | r
    · exact (Expr.sort.inj r).symm
    · exact (Core.Examples.Inversion.noSort r).elim
  have positive' : positive l = false := notPositiveOfZero (resultEq ▸ opening.sameLevel)
  have two : m.ctors.length = 2 := by rw [ident.ctors]; rfl
  have large : b.large = false := by
    rw [elim.large]
    simp [positive',ident.ctors]
  have k : b.large.toNat = 0 := by simp [large]
  have numIdx : m.numIndices = 1 := by simpa using opening.indexCount.symm
  have fam : recursiveFamily b m = .const m.former.index [] := by simp [recursiveFamily,uni]
  obtain ⟨mR,mS,rfl⟩ : ∃ a c, minors = [a,c] := by
    match minors, nm.trans two with
    | [a,c], _ => exact ⟨a,c,rfl⟩
  obtain ⟨eR,eS,rfl⟩ : ∃ a c, erasure = [a,c] := by
    match erasure, ne.trans two with
    | [a,c], _ => exact ⟨a,c,rfl⟩
  obtain ⟨rR,rS,rfl⟩ : ∃ a c, recursion = [a,c] := by
    match recursion, nr.trans two with
    | [a,c], _ => exact ⟨a,c,rfl⟩
  have certR := constructors 0 refl mR eR rR (by simp [ident.ctors]) rfl rfl rfl
  have certS := constructors 1 step mS eS rS (by simp [ident.ctors]) rfl rfl rfl
  clear constructors
  have notPi (x : List Expr) : (apps (recursiveFamily b m) x).isPi = false :=
    appsNotPi (by rw [fam]; rfl) x
  -- refl
  obtain ⟨_,shR,fieldsR,pdsR,domsR,riR,hypsR,callsR,walkedR,rfR,mrDepth,mrType,sortsR,openR,_,fieldsRR,_,minorR,_⟩ :=
    certR
  have shiftR := openR.shift
  rw [ident.reflType,uni] at shiftR
  have shEqR := linstId shiftR (reflPlain nat m.former.index)
  have teleR := openR.telescope
  rw [shEqR] at teleR
  obtain ⟨dR,XR,hxsR,_,hzR⟩ := opensReflLe teleR
  simp only [List.singleton_append,List.cons.injEq] at hxsR
  obtain ⟨⟨rfl,rfl⟩,hfR⟩ := hxsR
  subst hfR
  have reflFields : refl.numFields = 0 := by simpa using openR.fieldCount.symm
  have riReq : riR = [.fvar dA (.const nat [])] := by
    have tz : apps (.const m.former.index []) ([.fvar dA (.const nat [])] ++ riR) =
        leApp m.former.index (.fvar dA (.const nat [])) (.fvar dA (.const nat [])) := by
      rw [← fam]; exact hzR
    simp only [List.singleton_append] at tz
    exact (appsApp2Const tz).1
  subst riReq
  obtain ⟨rfl,rfl⟩ := NaturalGeneral.RecursiveFields.noFields fieldsRR
  have mReq := minorR.localExpr
  have mrTypeEq := NaturalGeneral.ClosePi.raw minorR.typeShape
  have reflRhsRaw := NaturalGeneral.CloseLam.raw minorR.equationBody
  subst mReq
  -- step
  obtain ⟨_,shS,fieldsS,pdsS,domsS,riS,hypsS,callsS,walkedS,rfS,msDepth,msType,sortsS,openS,_,fieldsRS,_,minorS,_⟩ :=
    certS
  have shiftS := openS.shift
  rw [ident.stepType,uni] at shiftS
  have shEqS := linstId shiftS (stepPlain nat sc m.former.index)
  have teleS := openS.telescope
  rw [shEqS] at teleS
  obtain ⟨dS,XS,dx,dh,hxsS,hdsS,hzS⟩ := opensStepLe teleS plain (notPi _)
  simp only [List.singleton_append,List.cons.injEq] at hxsS
  obtain ⟨⟨rfl,rfl⟩,hfS⟩ := hxsS
  subst hfS
  obtain ⟨x0,rfl⟩ : ∃ x, pdsS = [x] := List.length_eq_one_iff.mp openS.paramCount
  simp only [List.singleton_append,List.cons.injEq] at hdsS
  obtain ⟨_,hdS⟩ := hdsS
  subst hdS
  have stepFields : step.numFields = 2 := by simpa using openS.fieldCount.symm
  have riSeq : riS = [.app (.const sc []) (.fvar dx (.const nat []))] := by
    have tz : apps (.const m.former.index []) ([.fvar dA (.const nat [])] ++ riS) =
        leApp m.former.index (.fvar dA (.const nat []))
          (.app (.const sc []) (.fvar dx (.const nat []))) := by
      rw [← fam]; exact hzS
    simp only [List.singleton_append] at tz
    exact (appsApp2Const tz).1
  subst riSeq
  obtain ⟨iD,hhyps,hcalls⟩ := recFieldsStep (ΓF := withTypes before b roles b.formers) fam ident.natNe
    (fun v q h => noValue v q h) notRec cls ctorAddr fieldsRS
  subst hhyps; subst hcalls
  have mSeq := minorS.localExpr
  have msTypeEq := NaturalGeneral.ClosePi.raw minorS.typeShape
  have stepRhsRaw := NaturalGeneral.CloseLam.raw minorS.equationBody
  subst mSeq
  have uni2 : universes (b.numUniverses + b.large.toNat) 0 = [] := by simp [ident.universes,k,universes]
  simp only [uni,uni2] at mrTypeEq reflRhsRaw msTypeEq stepRhsRaw
  have order : LocalsAfter ([.fvar dA (.const nat []),.fvar motiveDepth motiveType,.fvar mrDepth mrType,
      .fvar msDepth msType,.fvar dB (.const nat [])] ++
      [.fvar majorDepth (apps (recursiveFamily b m) ([.fvar dA (.const nat [])] ++ [.fvar dB (.const nat [])]))]) 0 :=
    rec.localOrder
  obtain ⟨_,_,e1,o1,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [.fvar dA (.const nat []),
    .fvar motiveDepth motiveType,.fvar mrDepth mrType,.fvar msDepth msType,.fvar dB (.const nat [])]) order
  obtain ⟨_,_,e2,o2,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [.fvar dA (.const nat []),
    .fvar motiveDepth motiveType,.fvar mrDepth mrType,.fvar msDepth msType]) order
  obtain ⟨_,_,e3,o3,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [.fvar dA (.const nat []),
    .fvar motiveDepth motiveType,.fvar mrDepth mrType]) order
  obtain ⟨_,_,e4,o4,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [.fvar dA (.const nat []),
    .fvar motiveDepth motiveType]) order
  obtain ⟨_,_,e5,o5,_,_⟩ := NaturalGeneral.LocalsAfter.snoc (p := [.fvar dA (.const nat [])]) order
  have fieldOrder : LocalsAfter [.fvar dx (.const nat []),
      .fvar dh (leApp m.former.index (.fvar dA (.const nat [])) (.fvar dx (.const nat [])))]
      (arrayFvb [.fvar dA (.const nat []),.fvar motiveDepth motiveType,.fvar mrDepth mrType,
        .fvar msDepth msType]) := openS.fieldOrder
  obtain ⟨_,_,e6,o6,l6,fieldOrder⟩ := NaturalGeneral.LocalsAfter.snoc (p := [.fvar dx (.const nat [])]) fieldOrder
  obtain ⟨_,_,e7,o7,l7,_⟩ := NaturalGeneral.LocalsAfter.snoc (p := []) fieldOrder
  have hypOrder : LocalsAfter [.fvar iD (.app (.app (.fvar motiveDepth motiveType) (.fvar dx (.const nat [])))
      (.fvar dh (leApp m.former.index (.fvar dA (.const nat [])) (.fvar dx (.const nat [])))))]
      (max (arrayFvb [.fvar dx (.const nat []),
        .fvar dh (leApp m.former.index (.fvar dA (.const nat [])) (.fvar dx (.const nat [])))])
        (arrayFvb [.fvar dA (.const nat []),.fvar motiveDepth motiveType,.fvar mrDepth mrType,
          .fvar msDepth msType])) := minorS.orderedHyps
  obtain ⟨_,_,e8,o8,l8,_⟩ := NaturalGeneral.LocalsAfter.snoc (p := []) hypOrder
  cases e1; cases e2; cases e3; cases e4; cases e5; cases e6; cases e7; cases e8
  simp only [arrayFvb,Expr.fvb,List.foldr_cons,List.foldr_nil] at o1 o2 o3 o4 o5 o6 l6 o7 l7 o8 l8
  have h1 : dA < motiveDepth := by omega
  have h2 : motiveDepth < mrDepth := by omega
  have h3 : mrDepth < msDepth := by omega
  have h4 : msDepth < dB := by omega
  have h5 : dB < majorDepth := by omega
  have h6 : msDepth < dx := by omega
  have h7 : dx < dh := by omega
  have h8 : dh < iD := by omega
  have hAB : dA ≠ dB := by omega
  have motEq : motiveType = motTy nat m.former.index dA := by
    have h := NaturalGeneral.ClosePi.raw rec.motiveShape
    simp only [large,fam] at h
    rw [h]
    simp [closePiRaw,apps,abstractLocal,motTy,leApp,aV,hAB,Ne.symm hAB]
  subst motEq
  have mrTypeEq' : mrType = reflMinorTy nat m.former.index refl.index dA motiveDepth := by
    rw [mrTypeEq]
    simp [closePiRaw,apps,reflMinorTy,motV,aV]
  subst mrTypeEq'
  have msTypeEq' : msType = stepMinorTy nat sc m.former.index step.index dA motiveDepth dx dh iD := by
    rw [msTypeEq]
    simp [closePiRaw,apps,stepMinorTy,motV,aV,xV,hV,ihV]
  subst msTypeEq'
  refine ⟨large,?_,numIdx,reflFields,stepFields,?_,?_,?_⟩
  · rw [elim.isK]; simp [ident.ctors]
  · have raw := NaturalGeneral.ClosePi.raw rec.typeShape
    simp only [fam] at raw
    rw [raw]
    exact recClose nat sc m.former.index refl.index step.index dA motiveDepth mrDepth msDepth dB majorDepth
      dx dh iD h1 h2 h3 h4 h5 h6 h7 h8
  · rw [reflRhsRaw]
    exact reflClose nat sc m.former.index refl.index step.index dA motiveDepth mrDepth msDepth dx dh iD
      h1 h2 h3 h6 h7 h8
  · rw [stepRhsRaw]
    exact stepClose nat sc m.former.index refl.index step.index m.recursor.index dA motiveDepth mrDepth msDepth
      dx dh iD h1 h2 h3 h6 h7 h8

/-! ## Any family arm -/

theorem formerClasses {before : Context} {h : Reserved.History} {b : Block} {m : Member}
    (one : b.members = [m]) (name : m.former.name = leName) :
    (withTypes before b (Reserved.roles h) b.formers).1.natOpClass m.former.index = 0 ∧
      ∀ c, (withTypes before b (Reserved.roles h) b.formers).1.natCtorAddress m.former.index ≠ some c := by
  have ne1 : (leName == ConLeche.natSuccName) = false := by decide
  have ne2 : (leName == ConLeche.natZeroName) = false := by decide
  have ne3 : leName ≠ ConLeche.natSuccName := by decide
  have ne4 : leName ≠ ConLeche.natZeroName := by decide
  simp [withTypes,entriesSingle one,memberEntries,Reserved.roles,one,name,ne1,ne2]
  by_cases hc : (Reserved.blockMatches h b = false ∨ ¬leName ∈ Reserved.protectedNames) <;> simp [hc,ne3,ne4]

/-- The raw syntax a recursive Nat.le certificate fixes, at the block's own slots. -/
structure LeRaw (nat sc : Nat) (m : Member) (refl step : Constructor) (b : Block) : Prop where
  large : b.large = false
  noK : m.isK = false
  indices : m.numIndices = 1
  reflFields : refl.numFields = 0
  stepFields : step.numFields = 2
  recType : m.recursor.type = recTypeAt nat sc m.former.index refl.index step.index
  reflRhs : refl.rhs = reflRhsAt nat sc m.former.index refl.index step.index
  stepRhs : step.rhs = stepRhsAt nat sc m.former.index refl.index step.index m.recursor.index

/-- An authenticated Nat.le block admitted by any family arm has the exact raw shape. -/
theorem leRawOfStep {prior Γ Δ b m}
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (isRec : b.recursive = true) (member : m ∈ b.members) (name : m.former.name = leName)
    (new : NewNames prior (.family b))
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (inj : ∀ i j n, canonical prior i = some n → canonical prior j = some n → i = j)
    (plain : Reserved.annotations (canonical prior) m.former.index ≠ some 2)
    (noValue : ∀ v q, ¬ (withColumns Γ b (Reserved.roles (canonical prior))).1.constValue
      m.former.index v q) :
    b.members = [m] ∧ m.recursor.name = m.former.name.str "rec" ∧
      ∃ refl step' nat sc, LeIdentity prior b m refl step' nat sc ∧ LeRaw nat sc m refl step' b := by
  cases step with
  | nonrecursive _ family _ _ _ _ _ => exact Bool.noConfusion (isRec.symm.trans family.nonrecursive)
  | empty _ family _ _ _ _ => exact Bool.noConfusion (isRec.symm.trans family.nonrecursive)
  | direct _ family _ _ _ _ => exact Bool.noConfusion (isRec.symm.trans family.nonrecursive)
  | «mutual» _ family _ _ _ _ _ => exact (ReservedEquality.blockMatchNotSeveral matched family.several).elim
  | directRecursive member' family idx decl recName types =>
    have same := List.mem_singleton.mp (family.single ▸ member)
    subst member'
    obtain ⟨refl,step',nat,sc,ident⟩ := leIdentity family.single name new matched inj
    have := family.noParams
    rw [ident.params] at this
    exact absurd this (by decide)
  | recursive member' family idx decl recName types bodies =>
    have same := List.mem_singleton.mp (family.single ▸ member)
    subst member'
    obtain ⟨refl,step',nat,sc,ident⟩ := leIdentity family.single name new matched inj
    obtain ⟨cls,ctorAddr⟩ := formerClasses (before := withColumns Γ b (Reserved.roles (canonical prior)))
      (h := canonical prior) family.single name
    obtain ⟨large,noK,indices,rf,sf,rt,rr,sr⟩ :=
      leShape family ident plain noValue (formerKind family.single) cls ctorAddr
    exact ⟨family.single,recName,refl,step',nat,sc,ident,⟨large,noK,indices,rf,sf,rt,rr,sr⟩⟩

end VLean.TermAdmission.ReservedNatLeShape
