import Proof.EndToEnd.Selection.Literal.Nested
import Proof.EndToEnd.Selection.Literal.Ordinary
import Proof.K.History.Reuse.Terms

/-! Every literal in a term that an admitted history stores has its slot
observations in the final context.

Each step pays for the literals of its own terms. The facts of a prefix agree
with those of the whole history, so they stay paid after later steps. A
matched record has the same literals as its source, since a renaming changes
only names and universe levels. The constants of the quotient package have no
literals. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Literal
open Core Core.Families Core.Admission TermAdmission TermAdmission.PublicRename
open Core.Families.Nested (PublicBlock)
open ConLeche (Name ConstantInfo)

variable {kept : List Declaration} {Δ : Context} {n : Name} {src k : ConstantInfo}
  {names levels : Name → Name}

/-! ### Stored terms -/

/-- The literals of the terms that a declaration stores are paid in `s`. -/
private def Stored (s : Environment) : Declaration → Prop
  | .point q => Safe s q.type ∧ ∀ v, q.value.body? = some v → Safe s v
  | .quotient _ => True
  | .family b => (∀ e ∈ b.entries, Safe s e.constant.type) ∧
      ∀ m ∈ b.members, ∀ c ∈ m.ctors, Safe s c.rhs
  | .nested p => (∀ c ∈ p.constants, Safe s c.type) ∧
      ∀ r ∈ p.recursors, ∀ row ∈ r.rules, Safe s row.rhs

private theorem Stored.map {s t : Environment} (move : ∀ e, Safe s e → Safe t e) {d : Declaration}
    (h : Stored s d) : Stored t d := by
  cases d with
  | point => exact ⟨move _ h.1, fun v hit => move _ (h.2 v hit)⟩
  | quotient => trivial
  | family => exact ⟨fun e mem => move _ (h.1 e mem), fun m mem c hc => move _ (h.2 m mem c hc)⟩
  | nested => exact ⟨fun c mem => move _ (h.1 c mem), fun r mem row hr => move _ (h.2 r mem row hr)⟩

private theorem stored (ok : Admits kept Δ) : ∀ d ∈ kept, Stored Δ.1 d := by
  have move {d : Declaration} {prior : List Declaration} {before after : Context}
      (old : Admits prior before) (new : Admits (d :: prior) after) (e : VLean.Expr) :
      Safe before.1 e → Safe after.1 e :=
    Safe.move (FamilyTransfer.forward old new fun _ => List.mem_cons_of_mem _)
  induction ok with
  | empty => simp
  | point prev fresh step ih =>
    have go := move prev (.point prev fresh step)
    refine List.forall_mem_cons.mpr ⟨?_, fun d mem => (ih d mem).map go⟩
    cases step with
    | admit _ _ closed _ formation body _ =>
      obtain ⟨_, check, _⟩ := formation
      refine ⟨go _ (of_check check closed.1), fun v hit => ?_⟩
      obtain ⟨shut, _, typed, _⟩ := body v hit
      exact go _ (of_check typed shut.1)
  | quotient prev fresh step ih =>
    exact List.forall_mem_cons.mpr
      ⟨trivial, fun d mem => (ih d mem).map (move prev (.quotient prev fresh step))⟩
  | family prev fresh new auth step ih =>
    exact List.forall_mem_cons.mpr
      ⟨family_safe step, fun d mem => (ih d mem).map (move prev (.family prev fresh new auth step))⟩
  | nested prev new unprotected step ih =>
    have go := move prev (.nested prev new unprotected step)
    exact List.forall_mem_cons.mpr
      ⟨Stored.map (d := .nested _) go (nested_safe step), fun d mem => (ih d mem).map go⟩

/-- The literals in the type and the body of an admitted point are paid in the
context of the whole history. -/
theorem point_safe {q : Point} (ok : Admits kept Δ) (mem : Declaration.point q ∈ kept) :
    Safe Δ.1 q.type ∧ ∀ v, q.value.body? = some v → Safe Δ.1 v :=
  stored ok _ mem

/-! ### Records without literals -/

private def clean : ConLeche.Expr → Bool
  | .lit _ => false
  | .proj _ _ e => clean e
  | .app a b | .lam a b | .forallE a b => clean a && clean b
  | .letE t v b => clean t && clean v && clean b
  | _ => true

private theorem not_literal {e : ConLeche.Expr} (h : clean e = true) : ¬ Literal n e := by
  induction e <;> simp_all [clean, Literal]

private theorem literal_instantiate {ks : List Name} {us : List ConLeche.Level} {e : ConLeche.Expr} :
    Literal n (e.instantiateLevelParams ks us) ↔ Literal n e := by
  induction e <;> simp_all [ConLeche.Expr.instantiateLevelParams, Literal]

private def cleanInfo : ConstantInfo → Bool
  | .recInfo cv _ _ _ rules => clean cv.type && rules.all fun r => clean r.rhs
  | k => clean k.toConstantVal.type

private theorem quotPin_clean (kind : ConLeche.QuotKind) :
    cleanInfo (ConLeche.quotPin kind) = true := by
  cases kind <;> decide

private theorem not_infoLiteral_quotAt {kind : ConLeche.QuotKind} {cv : ConLeche.ConstantVal} :
    ¬ InfoLiteral n (ConLeche.quotAt kind cv) := by
  have pin := quotPin_clean kind
  unfold ConLeche.quotAt
  generalize ConLeche.quotPin kind = p at pin
  rintro (type | ⟨_, _, _, _, _, eq, r, mem, rhs⟩)
  · cases p <;> simp only [cleanInfo, Bool.and_eq_true] at pin <;>
      first
      | exact not_literal pin (literal_instantiate.mp type)
      | exact not_literal pin.1 (literal_instantiate.mp type)
  · cases p <;> simp only [ConstantInfo.atLps, reduceCtorEq] at eq
    simp only [cleanInfo, Bool.and_eq_true, List.all_eq_true] at pin
    obtain ⟨_, _, _, _, rfl⟩ := ConstantInfo.recInfo.inj eq
    obtain ⟨r, old, rfl⟩ := List.mem_map.mp mem
    exact not_literal (pin.2 r old) (literal_instantiate.mp rhs)

/-! ### Matched records -/

private theorem literal_rename {e : ConLeche.Expr} :
    Literal n (renameExpr names levels e) ↔ Literal n e := by
  induction e <;> simp_all [renameExpr, Literal]

private theorem header_erase (k : ConstantInfo) :
    (eraseModelMetadata k).toConstantVal = k.toConstantVal := by cases k <;> rfl

private theorem header_rename (k : ConstantInfo) :
    (renameConstantInfo names levels k).toConstantVal =
      renameConstantVal names levels k.toConstantVal := by cases k <;> rfl

/-- A literal of a matched record is a literal of its source. -/
private theorem source_literal (matched : ConstantMatch names src k) (lit : InfoLiteral n k) :
    InfoLiteral n src := by
  rcases lit with type | ⟨cv, major, pre, s, rules, rfl, r, mem, rhs⟩
  · have header := congrArg ConstantInfo.toConstantVal matched.record
    rw [header_erase, header_erase, header_rename] at header
    rw [← header] at type
    exact .inl (literal_rename.mp type)
  · have record := matched.record
    cases src <;> simp only [renameConstantInfo, eraseModelMetadata, reduceCtorEq] at record
    have list := (ConstantInfo.recInfo.inj record).2.2.2.2
    rw [← list] at mem
    obtain ⟨r, old, rfl⟩ := List.mem_map.mp mem
    exact .inr ⟨_, _, _, _, _, rfl, r, old, literal_rename.mp rhs⟩

/-! ### Translated declarations -/

private theorem type_only (lit : InfoLiteral n k) (norec : ∀ cv a b s rs, k ≠ .recInfo cv a b s rs) :
    Literal n k.toConstantVal.type :=
  lit.resolve_right fun ⟨_, _, _, _, _, eq, _⟩ => norec _ _ _ _ _ eq

private theorem paid_point {N : CoreSoundness.Names} {q : Point} {s : Environment}
    (safe : Stored s (.point q)) (mem : src ∈ (inputPoint N q).constants) (lit : InfoLiteral n src) :
    Paid s n := by
  have type (h : Literal n (inputValue N q.name q.universes q.type).type) : Paid s n := safe.1.paid h
  unfold inputPoint at mem
  cases value : q.value <;> simp only [value, ConLeche.Declaration.constants] at mem
  · split at mem
    · obtain rfl := List.mem_singleton.mp mem
      exact (not_infoLiteral_quotAt lit).elim
    · split at mem
      · contradiction
      · obtain rfl := List.mem_singleton.mp mem
        exact type (type_only lit (by simp))
  · split at mem <;> obtain rfl := List.mem_singleton.mp mem <;> exact type (type_only lit (by simp))
  · obtain rfl := List.mem_singleton.mp mem
    exact type (type_only lit (by simp))
  · obtain rfl := List.mem_singleton.mp mem
    exact type (type_only lit (by simp))

private theorem paid_family {N : CoreSoundness.Names} {b : Families.Block} {s : Environment}
    (safe : Stored s (.family b)) (mem : src ∈ (inputFamily N b).constants) (lit : InfoLiteral n src) :
    Paid s n := by
  obtain ⟨types, rules⟩ := safe
  simp only [inputFamily, ConLeche.Declaration.constants, List.mem_append, List.mem_map,
    List.mem_flatMap] at mem
  rcases mem with (⟨m, hm, rfl⟩ | ⟨m, hm, c, hc, rfl⟩) | ⟨m, hm, rfl⟩
  · obtain ⟨e, he, eq⟩ := K.History.Closure.formerEntry hm
    exact (eq ▸ types e he).paid (type_only lit (by simp))
  · obtain ⟨e, he, eq⟩ := K.History.Closure.ctorEntry hm hc
    exact (eq ▸ types e he : Safe s c.toConstant.type).paid (type_only lit (by simp))
  · rcases lit with type | ⟨_, _, _, _, _, eq, r, mem, rhs⟩
    · obtain ⟨e, he, eq⟩ := K.History.Closure.recursorEntry hm
      exact (eq ▸ types e he).paid type
    · obtain ⟨_, _, _, _, rfl⟩ := ConstantInfo.recInfo.inj eq
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
      exact (rules m hm c hc).paid rhs

private theorem paid_nested {N : CoreSoundness.Names} {p : PublicBlock} {s : Environment}
    (safe : Stored s (.nested p)) (mem : src ∈ (inputNested N p).constants) (lit : InfoLiteral n src) :
    Paid s n := by
  obtain ⟨types, rules⟩ := safe
  have entry {e : Entry} (he : e ∈ p.original.entries) : Safe s e.constant.type :=
    types _ (List.mem_append_left _ (List.mem_map_of_mem he))
  simp only [inputNested, ConLeche.Declaration.constants, List.mem_append, List.mem_map,
    List.mem_flatMap] at mem
  rcases mem with (⟨m, hm, rfl⟩ | ⟨m, hm, c, hc, rfl⟩) | ⟨r, hr, rfl⟩
  · obtain ⟨e, he, eq⟩ := K.History.Closure.formerEntry hm
    exact (eq ▸ entry he).paid (type_only lit (by simp))
  · obtain ⟨e, he, eq⟩ := K.History.Closure.ctorEntry hm hc
    exact (eq ▸ entry he : Safe s c.toConstant.type).paid (type_only lit (by simp))
  · rcases lit with type | ⟨_, _, _, _, _, eq, row, mem, rhs⟩
    · exact (types _ (K.History.Reuse.recursor_constant hr)).paid type
    · obtain ⟨_, _, _, _, rfl⟩ := ConstantInfo.recInfo.inj eq
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp mem
      exact (rules r hr row hrow).paid rhs

/-- **The literals of a record that matches a constant of an admitted history
are paid in its context.** The record can have any kind. The body of a
definition is not part of `InfoLiteral`; `point_safe` covers it. -/
theorem of_match (ok : Admits kept Δ) (mem : src ∈ ConLeche.constantsOf (translate kept))
    (matched : ConstantMatch names src k) (lit : InfoLiteral n k) : Paid Δ.1 n := by
  have lit := source_literal matched lit
  obtain ⟨_, stream, inside⟩ := List.mem_flatMap.mp mem
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp stream
  have safe := stored ok d (List.mem_reverse.mp hd)
  cases d with
  | point => exact paid_point safe inside lit
  | quotient =>
    obtain rfl := List.mem_singleton.mp inside
    exact (not_infoLiteral_quotAt lit).elim
  | family => exact paid_family safe inside lit
  | nested => exact paid_nested safe inside lit

end VLean.EndToEnd.Selection.Literal

#print axioms VLean.EndToEnd.Selection.Literal.point_safe
#print axioms VLean.EndToEnd.Selection.Literal.of_match
