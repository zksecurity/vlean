/- The canonical Or: two unindexed Prop constructors with one local Prop field each. The admitted
step and the translated former and constructor types determine the translated recursor and both
equations; no recursion and no elimination into larger sorts are assumed. -/
import Proof.TermAdmission.HEqReplayShape
import Proof.TermAdmission.NatLeReplayShape

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.ReservedOrShape
open Core Core.Admission Core.Families CoreSoundness
open ReservedListShape
open NaturalGeneral (closePiRaw closeLamRaw)

/-! ## The raw terms of Or at arbitrary slots -/

def prop : Expr := .sort .zero
def orApp (f : Nat) (x y : Expr) : Expr := .app (.app (.const f []) x) y

def formerType : Expr := .pi prop (.pi prop prop)
def inlTypeAt (f : Nat) : Expr := .pi prop (.pi prop (.pi (.bvar 1) (orApp f (.bvar 2) (.bvar 1))))
def inrTypeAt (f : Nat) : Expr := .pi prop (.pi prop (.pi (.bvar 0) (orApp f (.bvar 2) (.bvar 1))))

def motTAt (f : Nat) : Expr := .pi (orApp f (.bvar 1) (.bvar 0)) prop
def inlMinorTAt (c : Nat) : Expr :=
  .pi (.bvar 2) (.app (.bvar 1) (.app (.app (.app (.const c []) (.bvar 3)) (.bvar 2)) (.bvar 0)))
def inrMinorTAt (c : Nat) : Expr :=
  .pi (.bvar 2) (.app (.bvar 2) (.app (.app (.app (.const c []) (.bvar 4)) (.bvar 3)) (.bvar 0)))

/-- The Or recursor type, with the former at `f` and its constructors at `l` and `r`. -/
def recTypeAt (f l r : Nat) : Expr :=
  .pi prop (.pi prop (.pi (motTAt f) (.pi (inlMinorTAt l) (.pi (inrMinorTAt r)
    (.pi (orApp f (.bvar 4) (.bvar 3)) (.app (.bvar 3) (.bvar 0)))))))

def inlRhsAt (f l r : Nat) : Expr :=
  .lam prop (.lam prop (.lam (motTAt f) (.lam (inlMinorTAt l) (.lam (inrMinorTAt r)
    (.lam (.bvar 4) (.app (.bvar 2) (.bvar 0)))))))
def inrRhsAt (f l r : Nat) : Expr :=
  .lam prop (.lam prop (.lam (motTAt f) (.lam (inlMinorTAt l) (.lam (inrMinorTAt r)
    (.lam (.bvar 3) (.app (.bvar 1) (.bvar 0)))))))

/-! ## The translated terms -/

abbrev CE := ConLeche.Expr
def cprop : CE := .sort .zero
def corApp (k : ConLeche.Name) (x y : CE) : CE := .app (.app (.const k []) x) y

def formerC : CE := .forallE cprop (.forallE cprop cprop)
def inlC (k : ConLeche.Name) : CE :=
  .forallE cprop (.forallE cprop (.forallE (.bvar 1) (corApp k (.bvar 2) (.bvar 1))))
def inrC (k : ConLeche.Name) : CE :=
  .forallE cprop (.forallE cprop (.forallE (.bvar 0) (corApp k (.bvar 2) (.bvar 1))))

def motC (k : ConLeche.Name) : CE := .forallE (corApp k (.bvar 1) (.bvar 0)) cprop
def inlMinorC (l : ConLeche.Name) : CE :=
  .forallE (.bvar 2) (.app (.bvar 1) (.app (.app (.app (.const l []) (.bvar 3)) (.bvar 2)) (.bvar 0)))
def inrMinorC (r : ConLeche.Name) : CE :=
  .forallE (.bvar 2) (.app (.bvar 2) (.app (.app (.app (.const r []) (.bvar 4)) (.bvar 3)) (.bvar 0)))

def recC (k l r : ConLeche.Name) : CE :=
  .forallE cprop (.forallE cprop (.forallE (motC k) (.forallE (inlMinorC l) (.forallE (inrMinorC r)
    (.forallE (corApp k (.bvar 4) (.bvar 3)) (.app (.bvar 3) (.bvar 0)))))))
def inlRuleC (k l r : ConLeche.Name) : CE :=
  .lam cprop (.lam cprop (.lam (motC k) (.lam (inlMinorC l) (.lam (inrMinorC r)
    (.lam (.bvar 4) (.app (.bvar 2) (.bvar 0)))))))
def inrRuleC (k l r : ConLeche.Name) : CE :=
  .lam cprop (.lam cprop (.lam (motC k) (.lam (inlMinorC l) (.lam (inrMinorC r)
    (.lam (.bvar 3) (.app (.bvar 1) (.bvar 0)))))))

/-! ## Reading the raw types back from their translations -/

section Read
variable {ns : Names}

theorem readSort {e : Expr} (h : term ns id e = cprop) : e = prop := by
  cases e <;> simp [term,cprop] at h
  case sort l =>
    cases l <;> simp [level] at h ⊢
    all_goals rfl

theorem readBvar {e : Expr} {i : Nat} (h : term ns id e = .bvar i) : e = .bvar i := by
  cases e <;> simp [term] at h ⊢
  all_goals exact h

theorem readPi {e : Expr} {a b : CE} (h : term ns id e = .forallE a b) :
    ∃ x y, e = .pi x y ∧ term ns id x = a ∧ term ns id y = b := by
  cases e <;> simp [term] at h
  case pi x y => exact ⟨x,y,rfl,h.1,h.2⟩

theorem readApp {e : Expr} {a b : CE} (h : term ns id e = .app a b) :
    ∃ x y, e = .app x y ∧ term ns id x = a ∧ term ns id y = b := by
  cases e <;> simp [term] at h
  case app x y => exact ⟨x,y,rfl,h.1,h.2⟩

theorem readConst {e : Expr} {k : ConLeche.Name} (h : term ns id e = .const k []) :
    ∃ c, e = .const c [] ∧ ns.constant c = k := by
  cases e <;> simp [term] at h
  case const c us =>
    exact ⟨c,by rw [h.2],h.1⟩

end Read

/-- The translated pins of Or at the slots of its admitted block. -/
structure OrSource (b : Block) (m : Member) (inl inr : Constructor) (n : Names) (key : ConLeche.Name) : Prop where
  members : b.members = [m]
  ctors : m.ctors = [inl,inr]
  arity : b.numUniverses = 0
  params : b.numParams = 2
  former : n.constant m.former.index = key
  formerType : term (declarationNames n (familyFormals b.numUniverses)) id m.former.type = formerC
  inlType : term (declarationNames n (familyFormals b.numUniverses)) id inl.type = inlC key
  inrType : term (declarationNames n (familyFormals b.numUniverses)) id inr.type = inrC key

/-- The raw types of an admitted Or. -/
structure OrIdentity (b : Block) (m : Member) (inl inr : Constructor) : Prop where
  ctors : m.ctors = [inl,inr]
  universes : b.numUniverses = 0
  params : b.numParams = 2
  former : m.former.type = formerType
  inlType : inl.type = inlTypeAt m.former.index
  inrType : inr.type = inrTypeAt m.former.index

theorem OrSource.identity {b m inl inr n key} (s : OrSource b m inl inr n key)
    (inj : Function.Injective n.constant) : OrIdentity b m inl inr := by
  have f := s.formerType
  have l := s.inlType
  have r := s.inrType
  rw [s.arity] at f l r
  have conv (c : Nat) (h : (declarationNames n (familyFormals 0)).constant c = key) : c = m.former.index :=
    inj (h.trans s.former.symm)
  refine ⟨s.ctors,s.arity,s.params,?_,?_,?_⟩
  · obtain ⟨a,d,hm,ra,rd⟩ := readPi f
    obtain ⟨a2,d2,rfl,ra2,rd2⟩ := readPi rd
    rw [hm,readSort ra,readSort ra2,readSort rd2]; rfl
  · obtain ⟨a,d,hm,ra,rd⟩ := readPi l
    obtain ⟨a2,d2,rfl,ra2,rd2⟩ := readPi rd
    obtain ⟨a3,d3,rfl,ra3,rd3⟩ := readPi rd2
    obtain ⟨x1,y1,rfl,rx1,ry1⟩ := readApp rd3
    obtain ⟨x2,y2,rfl,rx2,ry2⟩ := readApp rx1
    obtain ⟨c,rfl,cn⟩ := readConst rx2
    rw [hm,readSort ra,readSort ra2,readBvar ra3,readBvar ry2,readBvar ry1,conv c cn]
    rfl
  · obtain ⟨a,d,hm,ra,rd⟩ := readPi r
    obtain ⟨a2,d2,rfl,ra2,rd2⟩ := readPi rd
    obtain ⟨a3,d3,rfl,ra3,rd3⟩ := readPi rd2
    obtain ⟨x1,y1,rfl,rx1,ry1⟩ := readApp rd3
    obtain ⟨x2,y2,rfl,rx2,ry2⟩ := readApp rx1
    obtain ⟨c,rfl,cn⟩ := readConst rx2
    rw [hm,readSort ra,readSort ra2,readBvar ra3,readBvar ry2,readBvar ry1,conv c cn]
    rfl

/-! ## Telescopes -/

open Core.Families.Example (plug) in
theorem opensFormer {ann : Nat → Option Nat} {Γ : Context} {r : Level} {xs ds : List Expr} {z : Expr}
    (h : Opens ann Γ false 0 formerType xs ds z) (reach : Reduces Γ z (.sort r)) :
    ∃ a b, xs = [.fvar a prop,.fvar b prop] ∧ ds = [prop,prop] ∧ z = prop := by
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
      simp only [plug] at tail
      cases tail with
      | nil =>
        rcases reach with h | h
        · cases h
        · exact (noPiRed h).elim
      | pi head2 stripped2 _ _ _ _ _ inst2 tail2 =>
        rcases head2 with h | ⟨_,red⟩
        · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
          rw [stripsSort (stripped2 rfl)] at inst2 ⊢
          rw [instPlug inst2] at tail2
          obtain ⟨rfl,rfl,rfl⟩ := NaturalGeneral.opensSort tail2
          exact ⟨_,_,rfl,rfl,rfl⟩
        · exact (noPiRed red).elim
    · exact (noPiRed red).elim

open Core.Families.Example (plug) in
/-- The inl telescope under the two shared parameters: its field is the first parameter. -/
theorem opensInl {ann : Nat → Option Nat} {Γ : Context} {f : Nat} {xs ds : List Expr} {z : Expr}
    (h : Opens ann Γ true 2 (inlTypeAt f) xs ds z) (ends : z.isPi = false) :
    ∃ d1 X1 d2 X2 d3, xs = [.fvar d1 X1,.fvar d2 X2,.fvar d3 (.fvar d1 X1)] ∧
      ds = [prop,prop,.fvar d1 X1] ∧ z = orApp f (.fvar d1 X1) (.fvar d2 X2) := by
  cases h with
  | pi head stripped annotation _ _ _ _ inst tail =>
    rcases head with h | ⟨bad,_⟩
    · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
      rw [instPlug inst] at tail
      simp only [plug,orApp] at tail
      cases tail with
      | pi head2 stripped2 _ _ _ _ _ inst2 tail2 =>
        rcases head2 with h | ⟨bad,_⟩
        · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
          rw [instPlug inst2] at tail2
          simp only [plug,orApp] at tail2
          cases tail2 with
          | nil => simp [Expr.isPi] at ends
          | pi head3 stripped3 _ _ _ _ _ inst3 tail3 =>
            rcases head3 with h | ⟨bad,_⟩
            · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
              rw [stripsFvar (stripped3 rfl)] at inst3 ⊢
              rw [instPlug inst3] at tail3
              simp only [plug,orApp] at tail3
              cases tail3 with
              | nil => exact ⟨_,_,_,_,_,rfl,rfl,rfl⟩
              | pi head4 =>
                rcases head4 with h | ⟨bad,_⟩
                · cases h
                · cases bad
            · cases bad
        · cases bad
    · cases bad

open Core.Families.Example (plug) in
/-- The inr telescope: its field is the second parameter. -/
theorem opensInr {ann : Nat → Option Nat} {Γ : Context} {f : Nat} {xs ds : List Expr} {z : Expr}
    (h : Opens ann Γ true 2 (inrTypeAt f) xs ds z) (ends : z.isPi = false) :
    ∃ d1 X1 d2 X2 d3, xs = [.fvar d1 X1,.fvar d2 X2,.fvar d3 (.fvar d2 X2)] ∧
      ds = [prop,prop,.fvar d2 X2] ∧ z = orApp f (.fvar d1 X1) (.fvar d2 X2) := by
  cases h with
  | pi head stripped annotation _ _ _ _ inst tail =>
    rcases head with h | ⟨bad,_⟩
    · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
      rw [instPlug inst] at tail
      simp only [plug,orApp] at tail
      cases tail with
      | pi head2 stripped2 _ _ _ _ _ inst2 tail2 =>
        rcases head2 with h | ⟨bad,_⟩
        · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
          rw [instPlug inst2] at tail2
          simp only [plug,orApp] at tail2
          cases tail2 with
          | nil => simp [Expr.isPi] at ends
          | pi head3 stripped3 _ _ _ _ _ inst3 tail3 =>
            rcases head3 with h | ⟨bad,_⟩
            · obtain ⟨rfl,rfl⟩ := Expr.pi.inj h
              rw [stripsFvar (stripped3 rfl)] at inst3 ⊢
              rw [instPlug inst3] at tail3
              simp only [plug,orApp] at tail3
              cases tail3 with
              | nil => exact ⟨_,_,_,_,_,rfl,rfl,rfl⟩
              | pi head4 =>
                rcases head4 with h | ⟨bad,_⟩
                · cases h
                · cases bad
            · cases bad
        · cases bad
    · cases bad

/-! ## The opened locals of the certificate, at arbitrary depths -/

def pV (dP : Nat) : Expr := .fvar dP prop
def qV (dQ : Nat) : Expr := .fvar dQ prop
def motTy (f dP dQ : Nat) : Expr := .pi (orApp f (pV dP) (qV dQ)) prop
def motV (f dP dQ dM : Nat) : Expr := .fvar dM (motTy f dP dQ)
def inlMinorTy (f l dP dQ dM dX : Nat) : Expr :=
  closePiRaw [.fvar dX (pV dP)] (.app (motV f dP dQ dM) (apps (.const l []) [pV dP,qV dQ,.fvar dX (pV dP)]))
def inrMinorTy (f r dP dQ dM dY : Nat) : Expr :=
  closePiRaw [.fvar dY (qV dQ)] (.app (motV f dP dQ dM) (apps (.const r []) [pV dP,qV dQ,.fvar dY (qV dQ)]))
def lV (f l dP dQ dM dL dX : Nat) : Expr := .fvar dL (inlMinorTy f l dP dQ dM dX)
def rV (f r dP dQ dM dR dY : Nat) : Expr := .fvar dR (inrMinorTy f r dP dQ dM dY)
def majV (f dP dQ dJ : Nat) : Expr := .fvar dJ (orApp f (pV dP) (qV dQ))

theorem recClose (f l r dP dQ dM dL dR dJ dX dY : Nat)
    (h1 : dP < dQ) (h2 : dQ < dM) (h3 : dM < dL) (h4 : dL < dR) (h5 : dR < dJ) (h6 : dR < dX) (h7 : dR < dY) :
    closePiRaw [pV dP,qV dQ,motV f dP dQ dM,lV f l dP dQ dM dL dX,rV f r dP dQ dM dR dY,majV f dP dQ dJ]
      (.app (motV f dP dQ dM) (majV f dP dQ dJ)) = recTypeAt f l r := by
  have edPdQ : dP ≠ dQ := by omega
  have edPdM : dP ≠ dM := by omega
  have edPdL : dP ≠ dL := by omega
  have edPdR : dP ≠ dR := by omega
  have edPdJ : dP ≠ dJ := by omega
  have edQdM : dQ ≠ dM := by omega
  have edQdL : dQ ≠ dL := by omega
  have edQdR : dQ ≠ dR := by omega
  have edQdJ : dQ ≠ dJ := by omega
  have edMdL : dM ≠ dL := by omega
  have edMdR : dM ≠ dR := by omega
  have edMdJ : dM ≠ dJ := by omega
  have edLdR : dL ≠ dR := by omega
  have edLdJ : dL ≠ dJ := by omega
  have edRdJ : dR ≠ dJ := by omega
  have edPdX : dP ≠ dX := by omega
  have edQdX : dQ ≠ dX := by omega
  have edMdX : dM ≠ dX := by omega
  have edLdX : dL ≠ dX := by omega
  have edRdX : dR ≠ dX := by omega
  have edPdY : dP ≠ dY := by omega
  have edQdY : dQ ≠ dY := by omega
  have edMdY : dM ≠ dY := by omega
  have edLdY : dL ≠ dY := by omega
  have edRdY : dR ≠ dY := by omega
  simp [closePiRaw,abstractLocal,pV,qV,motV,motTy,lV,rV,majV,inlMinorTy,inrMinorTy,apps,orApp,
    recTypeAt,motTAt,inlMinorTAt,inrMinorTAt,prop,edPdQ, Ne.symm edPdQ, edPdM, Ne.symm edPdM, edPdL, Ne.symm edPdL, edPdR, Ne.symm edPdR, edPdJ, Ne.symm edPdJ, edQdM, Ne.symm edQdM, edQdL, Ne.symm edQdL, edQdR, Ne.symm edQdR, edQdJ, Ne.symm edQdJ, edMdL, Ne.symm edMdL, edMdR, Ne.symm edMdR, edMdJ, Ne.symm edMdJ, edLdR, Ne.symm edLdR, edLdJ, Ne.symm edLdJ, edRdJ, Ne.symm edRdJ, edPdX, Ne.symm edPdX, edQdX, Ne.symm edQdX, edMdX, Ne.symm edMdX, edLdX, Ne.symm edLdX, edRdX, Ne.symm edRdX, edPdY, Ne.symm edPdY, edQdY, Ne.symm edQdY, edMdY, Ne.symm edMdY, edLdY, Ne.symm edLdY, edRdY, Ne.symm edRdY]

theorem inlClose (f l r dP dQ dM dL dR dX dY : Nat)
    (h1 : dP < dQ) (h2 : dQ < dM) (h3 : dM < dL) (h4 : dL < dR) (h6 : dR < dX) (h7 : dR < dY) :
    closeLamRaw [pV dP,qV dQ,motV f dP dQ dM,lV f l dP dQ dM dL dX,rV f r dP dQ dM dR dY,.fvar dX (pV dP)]
      (.app (lV f l dP dQ dM dL dX) (.fvar dX (pV dP))) = inlRhsAt f l r := by
  have edPdQ : dP ≠ dQ := by omega
  have edPdM : dP ≠ dM := by omega
  have edPdL : dP ≠ dL := by omega
  have edPdR : dP ≠ dR := by omega
  have edQdM : dQ ≠ dM := by omega
  have edQdL : dQ ≠ dL := by omega
  have edQdR : dQ ≠ dR := by omega
  have edMdL : dM ≠ dL := by omega
  have edMdR : dM ≠ dR := by omega
  have edLdR : dL ≠ dR := by omega
  have edPdX : dP ≠ dX := by omega
  have edQdX : dQ ≠ dX := by omega
  have edMdX : dM ≠ dX := by omega
  have edLdX : dL ≠ dX := by omega
  have edRdX : dR ≠ dX := by omega
  have edPdY : dP ≠ dY := by omega
  have edQdY : dQ ≠ dY := by omega
  have edMdY : dM ≠ dY := by omega
  have edLdY : dL ≠ dY := by omega
  have edRdY : dR ≠ dY := by omega
  simp [closeLamRaw,closePiRaw,abstractLocal,pV,qV,motV,motTy,lV,rV,inlMinorTy,inrMinorTy,apps,orApp,
    inlRhsAt,motTAt,inlMinorTAt,inrMinorTAt,prop,edPdQ, Ne.symm edPdQ, edPdM, Ne.symm edPdM, edPdL, Ne.symm edPdL, edPdR, Ne.symm edPdR, edQdM, Ne.symm edQdM, edQdL, Ne.symm edQdL, edQdR, Ne.symm edQdR, edMdL, Ne.symm edMdL, edMdR, Ne.symm edMdR, edLdR, Ne.symm edLdR, edPdX, Ne.symm edPdX, edQdX, Ne.symm edQdX, edMdX, Ne.symm edMdX, edLdX, Ne.symm edLdX, edRdX, Ne.symm edRdX, edPdY, Ne.symm edPdY, edQdY, Ne.symm edQdY, edMdY, Ne.symm edMdY, edLdY, Ne.symm edLdY, edRdY, Ne.symm edRdY]

theorem inrClose (f l r dP dQ dM dL dR dX dY : Nat)
    (h1 : dP < dQ) (h2 : dQ < dM) (h3 : dM < dL) (h4 : dL < dR) (h6 : dR < dX) (h7 : dR < dY) :
    closeLamRaw [pV dP,qV dQ,motV f dP dQ dM,lV f l dP dQ dM dL dX,rV f r dP dQ dM dR dY,.fvar dY (qV dQ)]
      (.app (rV f r dP dQ dM dR dY) (.fvar dY (qV dQ))) = inrRhsAt f l r := by
  have edPdQ : dP ≠ dQ := by omega
  have edPdM : dP ≠ dM := by omega
  have edPdL : dP ≠ dL := by omega
  have edPdR : dP ≠ dR := by omega
  have edQdM : dQ ≠ dM := by omega
  have edQdL : dQ ≠ dL := by omega
  have edQdR : dQ ≠ dR := by omega
  have edMdL : dM ≠ dL := by omega
  have edMdR : dM ≠ dR := by omega
  have edLdR : dL ≠ dR := by omega
  have edPdX : dP ≠ dX := by omega
  have edQdX : dQ ≠ dX := by omega
  have edMdX : dM ≠ dX := by omega
  have edLdX : dL ≠ dX := by omega
  have edRdX : dR ≠ dX := by omega
  have edPdY : dP ≠ dY := by omega
  have edQdY : dQ ≠ dY := by omega
  have edMdY : dM ≠ dY := by omega
  have edLdY : dL ≠ dY := by omega
  have edRdY : dR ≠ dY := by omega
  simp [closeLamRaw,closePiRaw,abstractLocal,pV,qV,motV,motTy,lV,rV,inlMinorTy,inrMinorTy,apps,orApp,
    inrRhsAt,motTAt,inlMinorTAt,inrMinorTAt,prop,edPdQ, Ne.symm edPdQ, edPdM, Ne.symm edPdM, edPdL, Ne.symm edPdL, edPdR, Ne.symm edPdR, edQdM, Ne.symm edQdM, edQdL, Ne.symm edQdL, edQdR, Ne.symm edQdR, edMdL, Ne.symm edMdL, edMdR, Ne.symm edMdR, edLdR, Ne.symm edLdR, edPdX, Ne.symm edPdX, edQdX, Ne.symm edQdX, edMdX, Ne.symm edMdX, edLdX, Ne.symm edLdX, edRdX, Ne.symm edRdX, edPdY, Ne.symm edPdY, edQdY, Ne.symm edQdY, edMdY, Ne.symm edMdY, edLdY, Ne.symm edLdY, edRdY, Ne.symm edRdY]

/-! ## The shape theorem -/

open ReservedNatLeShape (PlainLevels linstId notPositiveOfZero) in
theorem formerPlain : PlainLevels formerType := by simp [formerType,prop,PlainLevels]
open ReservedNatLeShape (PlainLevels linstId notPositiveOfZero) in
theorem inlPlain (f : Nat) : PlainLevels (inlTypeAt f) := by simp [inlTypeAt,orApp,prop,PlainLevels]
open ReservedNatLeShape (PlainLevels linstId notPositiveOfZero) in
theorem inrPlain (f : Nat) : PlainLevels (inrTypeAt f) := by simp [inrTypeAt,orApp,prop,PlainLevels]

open ReservedNatLeShape (PlainLevels linstId notPositiveOfZero) in
theorem orShape {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block} {m : Member}
    {inl inr : Constructor} (family : IndexedMember roles ann before b m) (ident : OrIdentity b m inl inr) :
    b.large = false ∧ m.numIndices = 0 ∧ m.isK = false ∧ inl.numFields = 1 ∧ inr.numFields = 1 ∧
      m.recursor.type = recTypeAt m.former.index inl.index inr.index ∧
      inl.rhs = inlRhsAt m.former.index inl.index inr.index ∧
      inr.rhs = inrRhsAt m.former.index inl.index inr.index := by
  obtain ⟨result,l,ps,is,pds,ids,minors,motiveDepth,majorDepth,shifted,terminal,motiveType,erasure,
    opening,elim,nm,ne,constructors,rec⟩ := family.shape
  have uni : universes b.numUniverses b.large.toNat = [] := by simp [universes,ident.universes]
  have shift := opening.shift
  rw [ident.former,uni] at shift
  have shiftEq := linstId shift formerPlain
  have tele := opening.telescope
  rw [shiftEq] at tele
  obtain ⟨dP,dQ,hxs,_,hterm⟩ := opensFormer tele opening.resultSort
  have ps2 : ps.length = 2 := opening.paramCount.trans ident.params
  obtain ⟨p1,p2,rfl⟩ : ∃ a c, ps = [a,c] := by
    match ps, ps2 with
    | [a,c], _ => exact ⟨a,c,rfl⟩
  simp only [List.cons_append,List.nil_append,List.cons.injEq] at hxs
  obtain ⟨rfl,rfl,his⟩ := hxs
  subst his
  have numIdx : m.numIndices = 0 := opening.indexCount.symm
  have resultEq : result = .zero := by
    have r := opening.resultSort
    rw [hterm] at r
    rcases r with r | r
    · exact (Expr.sort.inj r).symm
    · exact (Core.Examples.Inversion.noSort r).elim
  have two : m.ctors.length = 2 := by rw [ident.ctors]; rfl
  have positive' : positive l = false := notPositiveOfZero (resultEq ▸ opening.sameLevel)
  have large : b.large = false := by
    rw [elim.large]; simp [positive',ident.ctors]
  have isK : m.isK = false := by
    rw [elim.isK]; simp [ident.ctors]
  have k : b.large.toNat = 0 := by simp [large]
  obtain ⟨mL,mR,rfl⟩ : ∃ a c, minors = [a,c] := by
    match minors, nm.trans two with
    | [a,c], _ => exact ⟨a,c,rfl⟩
  obtain ⟨eL,eR,rfl⟩ : ∃ a c, erasure = [a,c] := by
    match erasure, ne.trans two with
    | [a,c], _ => exact ⟨a,c,rfl⟩
  have certL := constructors 0 inl mL eL (by simp [ident.ctors]) rfl rfl
  have certR := constructors 1 inr mR eR (by simp [ident.ctors]) rfl rfl
  clear constructors
  -- inl
  obtain ⟨_,shL,fieldsL,pdsL,domsL,riL,minorDL,minorTL,sortsL,openL,fsL,minorL,_⟩ := certL
  have shiftL := openL.shift
  rw [ident.inlType,uni] at shiftL
  have shEqL := linstId shiftL (inlPlain m.former.index)
  have teleL := openL.telescope
  rw [shEqL,uni] at teleL
  obtain ⟨d1,X1,d2,X2,d3,hxsL,_,hzL⟩ := opensInl teleL (Core.Families.appsNotPi (by rfl) _)
  simp only [List.cons_append,List.nil_append,List.cons.injEq] at hxsL
  obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,hfL⟩ := hxsL
  subst hfL
  have inlFields : inl.numFields = 1 := openL.fieldCount.symm
  have riLeq : riL = [] := List.eq_nil_of_length_eq_zero (openL.indexCount.trans numIdx)
  subst riLeq
  have mnTypeL := NaturalGeneral.ClosePi.raw minorL.typeShape
  have rhsRawL := NaturalGeneral.CloseLam.raw minorL.equationBody
  have mEqL := minorL.localExpr
  subst mEqL
  -- inr
  obtain ⟨_,shR,fieldsR,pdsR,domsR,riR,minorDR,minorTR,sortsR,openR,fsR,minorR,_⟩ := certR
  have shiftR := openR.shift
  rw [ident.inrType,uni] at shiftR
  have shEqR := linstId shiftR (inrPlain m.former.index)
  have teleR := openR.telescope
  rw [shEqR,uni] at teleR
  obtain ⟨e1,Y1,e2,Y2,e3,hxsR,_,hzR⟩ := opensInr teleR (Core.Families.appsNotPi (by rfl) _)
  simp only [List.cons_append,List.nil_append,List.cons.injEq] at hxsR
  obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,hfR⟩ := hxsR
  subst hfR
  have inrFields : inr.numFields = 1 := openR.fieldCount.symm
  have riReq : riR = [] := List.eq_nil_of_length_eq_zero (openR.indexCount.trans numIdx)
  subst riReq
  have mnTypeR := NaturalGeneral.ClosePi.raw minorR.typeShape
  have rhsRawR := NaturalGeneral.CloseLam.raw minorR.equationBody
  have mEqR := minorR.localExpr
  subst mEqR
  have uni2 : universes (b.numUniverses + b.large.toNat) 0 = [] := by simp [universes,ident.universes,large]
  simp only [uni,uni2] at mnTypeL rhsRawL mnTypeR rhsRawR rec
  have order := rec.localOrder
  obtain ⟨_,_,e1,o1,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [_,_,_,_,_]) order
  obtain ⟨_,_,e2,o2,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [_,_,_,_]) order
  obtain ⟨_,_,e3,o3,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [_,_,_]) order
  obtain ⟨_,_,e4,o4,_,order⟩ := NaturalGeneral.LocalsAfter.snoc (p := [_,_]) order
  obtain ⟨_,_,e5,o5,_,_⟩ := NaturalGeneral.LocalsAfter.snoc (p := [_]) order
  obtain ⟨_,_,eL,oL,lL,_⟩ := NaturalGeneral.LocalsAfter.snoc (p := []) openL.fieldOrder
  obtain ⟨_,_,eR,oR,lR,_⟩ := NaturalGeneral.LocalsAfter.snoc (p := []) openR.fieldOrder
  cases e1; cases e2; cases e3; cases e4; cases e5; cases eL; cases eR
  simp only [arrayFvb,Expr.fvb,List.foldr_cons,List.foldr_nil,List.cons_append,List.nil_append,List.foldr_append] at o1 o2 o3 o4 o5 oL lL oR lR
  have h1 : dP < dQ := by omega
  have h2 : dQ < motiveDepth := by omega
  have h3 : motiveDepth < minorDL := by omega
  have h4 : minorDL < minorDR := by omega
  have h5 : minorDR < majorDepth := by omega
  have h6 : minorDR < d3 := by omega
  have h7 : minorDR < e3 := by omega
  have motEq : motiveType = motTy m.former.index dP dQ := by
    have h := NaturalGeneral.ClosePi.raw rec.motiveShape
    simp only [large] at h
    rw [h]
    simp [closePiRaw,apps,motTy,orApp,pV,qV,prop]
  subst motEq
  have mnL : minorTL = inlMinorTy m.former.index inl.index dP dQ motiveDepth d3 := by
    rw [mnTypeL]; simp [inlMinorTy,closePiRaw,apps,motV,pV,qV,prop]
  have mnR : minorTR = inrMinorTy m.former.index inr.index dP dQ motiveDepth e3 := by
    rw [mnTypeR]; simp [inrMinorTy,closePiRaw,apps,motV,pV,qV,prop]
  subst mnL; subst mnR
  refine ⟨large,numIdx,isK,inlFields,inrFields,?_,?_,?_⟩
  · have raw := NaturalGeneral.ClosePi.raw rec.typeShape
    rw [raw]
    exact recClose m.former.index inl.index inr.index dP dQ motiveDepth minorDL minorDR majorDepth d3 e3
      h1 h2 h3 h4 h5 h6 h7
  · rw [rhsRawL]
    exact inlClose m.former.index inl.index inr.index dP dQ motiveDepth minorDL minorDR d3 e3 h1 h2 h3 h4 h6 h7
  · rw [rhsRawR]
    exact inrClose m.former.index inl.index inr.index dP dQ motiveDepth minorDL minorDR d3 e3 h1 h2 h3 h4 h6 h7

/-! ## Nonrecursion: the fields are local propositions -/

theorem recFieldsLocal {ann : Nat → Option Nat} {ΓF : Context} {b : Block} {m : Member}
    {params : List Expr} {minDepth : Nat} {motive recApplied x : Expr} {a : Nat} {t : Expr}
    {hs cs ws rs : List Expr} {flag : Bool}
    (h : RecursiveFields ann ΓF b m params minDepth motive recApplied [x] [.fvar a t] hs cs ws rs flag) :
    flag = false := by
  generalize ef : [x] = fs at h
  generalize ed : [Expr.fvar a t] = ds at h
  cases h with
  | nil => simp at ef
  | plain fields domains hyps calls walked recursiveFields x' domain _ step absent =>
    obtain ⟨hf,_⟩ := snocInj (show fields ++ [x'] = [] ++ [x] from ef.symm)
    subst hf
    exact ReservedHEqShape.recursiveFieldsNil step
  | erased fields domains hyps calls walked recursiveFields args argumentDomains x' domain terminal cursor _ step view absent =>
    obtain ⟨_,hd⟩ := snocInj (show domains ++ [domain] = [] ++ [Expr.fvar a t] from ed.symm)
    subst hd
    exact (occursFvar view.occurs).elim
  | recursive fields domains hyps calls walked recursiveFields args argumentDomains indices
      x' domain terminal cursor hypType call hypDepth _ step view target _ hyp recur =>
    obtain ⟨_,hd⟩ := snocInj (show domains ++ [domain] = [] ++ [Expr.fvar a t] from ed.symm)
    subst hd
    exact (occursFvar view.occurs).elim

theorem dropParams {xs ys : List Expr} {zs : List Expr} {n : Nat} (len : xs.length = n)
    (h : xs ++ ys = zs) : ys = zs.drop n := by
  rw [← h]; exact (List.drop_left' len).symm

/-- A recursive family certificate cannot admit Or: neither field mentions the family. -/
theorem noRecursiveOr {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block} {m : Member}
    {inl inr : Constructor} (family : RecursiveMember roles ann before b m) (ident : OrIdentity b m inl inr) : False := by
  obtain ⟨result,l,ps,is,pds,ids,minors,motiveDepth,majorDepth,shifted,terminal,motiveType,erasure,recursion,
    opening,elim,nm,ne,nr,anyEq,constructors,rec⟩ := family.shape
  have uni : universes b.numUniverses b.large.toNat = [] := by simp [universes,ident.universes]
  have ps2 : ps.length = 2 := opening.paramCount.trans ident.params
  have two : m.ctors.length = 2 := by rw [ident.ctors]; rfl
  obtain ⟨mL,mR,rfl⟩ : ∃ a c, minors = [a,c] := by
    match minors, nm.trans two with
    | [a,c], _ => exact ⟨a,c,rfl⟩
  obtain ⟨eL,eR,rfl⟩ : ∃ a c, erasure = [a,c] := by
    match erasure, ne.trans two with
    | [a,c], _ => exact ⟨a,c,rfl⟩
  obtain ⟨rL,rR,rfl⟩ : ∃ a c, recursion = [a,c] := by
    match recursion, nr.trans two with
    | [a,c], _ => exact ⟨a,c,rfl⟩
  have certL := constructors 0 inl mL eL rL (by simp [ident.ctors]) rfl rfl rfl
  have certR := constructors 1 inr mR eR rR (by simp [ident.ctors]) rfl rfl rfl
  clear constructors
  obtain ⟨_,shL,fieldsL,pdsL,domsL,riL,hypsL,callsL,walkedL,rfL,minorDL,minorTL,sortsL,openL,_,fieldsRL,_,
    minorL,_⟩ := certL
  have shiftL := openL.shift
  rw [ident.inlType,uni] at shiftL
  have shEqL := ReservedNatLeShape.linstId shiftL (inlPlain m.former.index)
  have teleL := openL.telescope
  rw [shEqL,ps2] at teleL
  obtain ⟨d1,X1,d2,X2,d3,hxsL,hdsL,_⟩ := opensInl teleL (Core.Families.appsNotPi (by rfl) _)
  have fL : fieldsL = [.fvar d3 (.fvar d1 X1)] := by
    rw [dropParams ps2 hxsL]; rfl
  have dL : domsL = [.fvar d1 X1] := by
    rw [dropParams (openL.paramCount.trans ps2) hdsL]; rfl
  subst fL; subst dL
  have flagL := recFieldsLocal fieldsRL
  obtain ⟨_,shR,fieldsR,pdsR,domsR,riR,hypsR,callsR,walkedR,rfR,minorDR,minorTR,sortsR,openR,_,fieldsRR,_,
    minorR,_⟩ := certR
  have shiftR := openR.shift
  rw [ident.inrType,uni] at shiftR
  have shEqR := ReservedNatLeShape.linstId shiftR (inrPlain m.former.index)
  have teleR := openR.telescope
  rw [shEqR,ps2] at teleR
  obtain ⟨e1,Y1,e2,Y2,e3,hxsR,hdsR,_⟩ := opensInr teleR (Core.Families.appsNotPi (by rfl) _)
  have fR : fieldsR = [.fvar e3 (.fvar e2 Y2)] := by
    rw [dropParams ps2 hxsR]; rfl
  have dR : domsR = [.fvar e2 Y2] := by
    rw [dropParams (openR.paramCount.trans ps2) hdsR]; rfl
  subst fR; subst dR
  have flagR := recFieldsLocal fieldsRR
  have := family.recursive
  rw [anyEq,flagL,flagR] at this
  exact Bool.noConfusion this

/-! ## The translated shape -/

/-- Everything an admitted canonical Or fixes, with the recursor and both equations translated. -/
structure OrShape (b : Block) (m : Member) (inl inr : Constructor) (n : Names) (key : ConLeche.Name) : Prop where
  recursor : m.recursor.name = m.former.name.str "rec"
  recursive : b.recursive = false
  large : b.large = false
  indices : m.numIndices = 0
  isK : m.isK = false
  inlFields : inl.numFields = 1
  inrFields : inr.numFields = 1
  type : (m.recursor.translate n b.recFormals).type = recC key (n.constant inl.index) (n.constant inr.index)
  inlBody : term (declarationNames n b.recFormals) id inl.rhs =
    inlRuleC key (n.constant inl.index) (n.constant inr.index)
  inrBody : term (declarationNames n b.recFormals) id inr.rhs =
    inrRuleC key (n.constant inl.index) (n.constant inr.index)

theorem translateRec (ps : List ConLeche.Name) (n : Names) (f l r : Nat) :
    term (declarationNames n ps) id (recTypeAt f l r) = recC (n.constant f) (n.constant l) (n.constant r) ∧
    term (declarationNames n ps) id (inlRhsAt f l r) = inlRuleC (n.constant f) (n.constant l) (n.constant r) ∧
    term (declarationNames n ps) id (inrRhsAt f l r) = inrRuleC (n.constant f) (n.constant l) (n.constant r) := by
  refine ⟨?_,?_,?_⟩ <;>
    simp [recTypeAt,inlRhsAt,inrRhsAt,motTAt,inlMinorTAt,inrMinorTAt,orApp,prop,recC,inlRuleC,inrRuleC,
      motC,inlMinorC,inrMinorC,corApp,cprop,term,level,declarationNames]

theorem OrSource.finish {b m inl inr n key} (s : OrSource b m inl inr n key)
    (recName : m.recursor.name = m.former.name.str "rec") (recursive : b.recursive = false)
    {large : b.large = false} {indices : m.numIndices = 0} {isK : m.isK = false}
    {fl : inl.numFields = 1} {fr : inr.numFields = 1}
    (rt : m.recursor.type = recTypeAt m.former.index inl.index inr.index)
    (rl : inl.rhs = inlRhsAt m.former.index inl.index inr.index)
    (rr : inr.rhs = inrRhsAt m.former.index inl.index inr.index) : OrShape b m inl inr n key := by
  obtain ⟨t,il,ir⟩ := translateRec (declarationNames n b.recFormals |> fun _ => b.recFormals) n m.former.index inl.index inr.index
  rw [s.former] at t il ir
  refine ⟨recName,recursive,large,indices,isK,fl,fr,?_,?_,?_⟩
  · change term (declarationNames n b.recFormals) id m.recursor.type = _
    rw [rt]; exact t
  · rw [rl]; exact il
  · rw [rr]; exact ir

theorem orOfStep {roles : Roles} {ann : Nat → Option Nat} {before after : Context} {b : Block} {m : Member}
    {inl inr : Constructor} {n : Names} {key : ConLeche.Name}
    (step : FamilyStep roles ann before b after) (s : OrSource b m inl inr n key)
    (inj : Function.Injective n.constant) : OrShape b m inl inr n key := by
  have ident := s.identity inj
  cases step with
  | nonrecursive m' family _ _ recName _ _ =>
    have same : m' = m := List.singleton_inj.mp (family.single.symm.trans s.members)
    subst m'
    obtain ⟨large,indices,isK,fl,fr,rt,rl,rr⟩ := orShape family ident
    exact s.finish recName family.nonrecursive (large := large) (indices := indices) (isK := isK)
      (fl := fl) (fr := fr) rt rl rr
  | empty m' family _ _ _ _ =>
    have same : m' = m := List.singleton_inj.mp (family.single.symm.trans s.members)
    subst m'
    have h := family.noConstructors
    rw [s.ctors] at h
    contradiction
  | direct m' family _ _ _ _ =>
    have h := family.noParams
    rw [s.params] at h
    contradiction
  | directRecursive m' family _ _ _ _ =>
    have h := family.noParams
    rw [s.params] at h
    contradiction
  | «mutual» _ family _ _ _ _ _ =>
    have h := family.several
    rw [s.members] at h
    simp at h
  | recursive m' family _ _ _ _ _ =>
    have same : m' = m := List.singleton_inj.mp (family.single.symm.trans s.members)
    subst m'
    exact (noRecursiveOr family ident).elim

end VLean.TermAdmission.ReservedOrShape
