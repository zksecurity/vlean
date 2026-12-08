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

end VLean.TermAdmission.ReservedOrShape
