import Proof.EndToEnd.ModelTransfer.Constant
import Proof.EndToEnd.Context.Dependencies

/-! The two ways a dependency edge arises. A term writes the names of its
constants and of its projected structures. Its literals depend on names that
the term does not write. A renaming acts on the written names only. So a name
outside the image of the renaming cannot be written in a matched record. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open TermAdmission.PublicRename CoreSoundness
open ConLeche (Name Declaration ConstantInfo eqName quotMkName natName stringName
  stringOfListName listNilName listConsName charName charOfNatName)
open Encoder (Refers InfoRefers DependsOn)

/-- The term contains the name as a constant or as a projected structure. -/
def Writes (n : Name) : ConLeche.Expr → Prop
  | .const m _ => m = n
  | .proj m _ e => m = n ∨ Writes n e
  | .app a b | .lam a b | .forallE a b => Writes n a ∨ Writes n b
  | .letE t v b => Writes n t ∨ Writes n v ∨ Writes n b
  | _ => False

/-- The term contains a literal that depends on the name. -/
def Literal (n : Name) : ConLeche.Expr → Prop
  | .lit (.natVal _) => n = natName
  | .lit (.strVal _) => n ∈ [stringName, stringOfListName, listNilName, listConsName, charName,
      charOfNatName, natName]
  | .proj _ _ e => Literal n e
  | .app a b | .lam a b | .forallE a b => Literal n a ∨ Literal n b
  | .letE t v b => Literal n t ∨ Literal n v ∨ Literal n b
  | _ => False

theorem writes_or_literal {e : ConLeche.Expr} {n : Name} (h : Refers e n) :
    Writes n e ∨ Literal n e := by
  induction h with
  | strLit s mem => exact .inr mem
  | _ => simp only [Writes, Literal] at *; tauto

/-- A block record contains a literal that depends on the name. -/
def InfoLiteral (n : Name) (k : ConstantInfo) : Prop :=
  Literal n k.toConstantVal.type ∨
    ∃ cv major pre s rules, k = .recInfo cv major pre s rules ∧ ∃ r ∈ rules, Literal n r.rhs

/-- An edge to a name that the declaration does not write. It comes from a
literal, from the equality that each quotient constant needs, or from the
constructor that the lift needs. -/
def Implicit (n : Name) : Declaration → Prop
  | .axiomDecl cv | .thmDecl cv _ => Literal n cv.type
  | .defnDecl cv v _ | .opaqueDecl cv v => Literal n cv.type ∨ Literal n v
  | .quotDecl kind cv =>
    n = eqName ∨ (kind = .lift ∧ n = quotMkName) ∨ Literal n cv.type
  | .indDecl cs _ => n ∉ cs.map (·.name) ∧ ∃ k ∈ cs, InfoLiteral n k

/-- The names that an implicit edge can reach. -/
def implicitNames : List Name :=
  [eqName, quotMkName, natName, stringName, stringOfListName, listNilName, listConsName, charName,
    charOfNatName]

theorem Literal.listed {n : Name} {e : ConLeche.Expr} (h : Literal n e) : n ∈ implicitNames := by
  induction e with
  | lit l => cases l <;> simp only [Literal, implicitNames, List.mem_cons] at * <;> tauto
  | proj _ _ _ ih => exact ih h
  | app _ _ ia ib | lam _ _ ia ib | forallE _ _ ia ib => exact h.elim ia ib
  | letE _ _ _ it iv ib => exact h.elim it fun h => h.elim iv ib
  | _ => exact h.elim

theorem Implicit.listed {n : Name} {d : Declaration} (h : Implicit n d) : n ∈ implicitNames := by
  cases d with
  | axiomDecl | thmDecl => exact Literal.listed h
  | defnDecl | opaqueDecl => exact h.elim Literal.listed Literal.listed
  | quotDecl =>
    rcases h with rfl | ⟨_, rfl⟩ | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact h.listed
  | indDecl =>
    obtain ⟨_, _, _, h | ⟨_, _, _, _, _, _, _, _, h⟩⟩ := h <;> exact h.listed

variable {names levels : Name → Name} {n : Name}

theorem not_writes_term {N : Names} (off : ∀ i, N.constant i ≠ n) (e : VLean.Expr) :
    ¬ Writes n (term N id e) := by
  induction e <;> simp_all [term, Writes]

theorem not_writes_rename (off : ∀ m, names m ≠ n) (e : ConLeche.Expr) :
    ¬ Writes n (renameExpr names levels e) := by
  induction e <;> simp_all [renameExpr, Writes]

theorem writes_instantiate {ks : List Name} {us : List ConLeche.Level} {e : ConLeche.Expr} :
    Writes n (e.instantiateLevelParams ks us) ↔ Writes n e := by
  induction e <;> simp_all [ConLeche.Expr.instantiateLevelParams, Writes]

private theorem header_erase (k : ConstantInfo) :
    (eraseModelMetadata k).toConstantVal = k.toConstantVal := by cases k <;> rfl

private theorem header_rename (k : ConstantInfo) :
    (renameConstantInfo names levels k).toConstantVal =
      renameConstantVal names levels k.toConstantVal := by cases k <;> rfl

/-- The type of a matched record writes only names in the image of the renaming. -/
theorem not_writes_type {src k : ConstantInfo} (same : ConstantMatch names src k)
    (off : ∀ m, names m ≠ n) : ¬ Writes n k.toConstantVal.type := by
  have header := congrArg ConstantInfo.toConstantVal same.record
  rw [header_erase, header_erase, header_rename] at header
  rw [← header]
  exact not_writes_rename off _

/-- An edge out of a matched block record to a name outside the image of the
renaming comes from a literal. The rule list of a recursor is part of the
record, with the constructor and the right-hand side of each rule. -/
theorem infoLiteral_of_match {src k : ConstantInfo} (same : ConstantMatch names src k)
    (off : ∀ m, names m ≠ n) (refers : InfoRefers k n) : InfoLiteral n k := by
  have rule {cv major pre s rules} (eq : k = .recInfo cv major pre s rules)
      {r : ConLeche.RecRule} (mem : r ∈ rules) : r.ctor ≠ n ∧ ¬ Writes n r.rhs := by
    subst eq
    have record := same.record
    cases src <;> simp only [renameConstantInfo, eraseModelMetadata, reduceCtorEq] at record
    have list := (ConstantInfo.recInfo.inj record).2.2.2.2
    rw [← list] at mem
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨off _, not_writes_rename off _⟩
  cases refers with
  | type h => exact .inl ((writes_or_literal h).resolve_left (not_writes_type same off))
  | ruleCtor mem => exact ((rule rfl mem).1 rfl).elim
  | ruleRhs mem h =>
    exact .inr ⟨_, _, _, _, _, rfl, _, mem, (writes_or_literal h).resolve_left (rule rfl mem).2⟩

end VLean.EndToEnd.Selection
