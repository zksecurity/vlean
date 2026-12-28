import Proof.EndToEnd.PointHistory
import Proof.EndToEnd.Context.Dependencies
import Proof.TermAdmission.PublicPointModel

/-! Match an ordinary declaration of an admitted history with a consumer
constant. The two sides agree on the name, up to the renaming, on the
universe arity, on the type and on the committed bodies. The public reader
gives `sorryAx` a special meaning. It drops an axiom of that name, and it
reads a definition that mentions the name as an axiom. This is the only
case in which the kinds alone do not determine the records. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Core Core.Admission TermAdmission TermAdmission.PublicRename CoreSoundness
open ConLeche (Name sorryAxName)

/-- An internal label `sorryAx` is harmless if the renaming fixes it. In a
history without that label the condition is empty. -/
def SorryFixed (history : List Declaration) (names : Name → Name) : Prop :=
  ∀ i, (i, sorryAxName) ∈ historyEntries history → names sorryAxName = sorryAxName

structure PointAgrees (history : List Declaration) (names : Name → Name) (q : Point)
    (cv : ConLeche.ConstantVal) : Prop where
  label : names q.name = cv.name
  distinct : cv.levelParams.Nodup
  count : q.universes = cv.levelParams.length
  closed : Families.Closed q.universes q.type
  type : term (declarationNames (consumerNames history names) cv.levelParams) id q.type = cv.type

variable {history : List Declaration} {names : Name → Name} {q : Point}
  {cv : ConLeche.ConstantVal} {Γ : Families.Context}

def sourceValue (history : List Declaration) (q : Point) : ConLeche.ConstantVal :=
  inputValue (inputNames history) q.name q.universes q.type

private theorem renamed (count : q.universes = cv.levelParams.length) (e : VLean.Expr) :
    renameExpr names (renameParams (universeNames q.universes) cv.levelParams)
      (term (declarationNames (inputNames history) (universeNames q.universes)) id e) =
    term (declarationNames (consumerNames history names) cv.levelParams) id e := by
  have references : References (fun _ => True) e := by
    induction e <;> simp_all only [References, and_true]
  exact renameTranslatedTerm (fun _ _ => rfl)
    (renameLevelParamAt (inputNames history) (consumerNames history names) q.universes _
      count.symm) id references

private theorem PointAgrees.header (h : PointAgrees history names q cv) :
    renameConstantVal names (renameParams (sourceValue history q).levelParams cv.levelParams)
      (sourceValue history q) = cv := by
  change (⟨names q.name, (universeNames q.universes).map (renameParams (universeNames q.universes)
    cv.levelParams), renameExpr names (renameParams (universeNames q.universes) cv.levelParams)
      (term (declarationNames (inputNames history) (universeNames q.universes)) id q.type)⟩ :
      ConLeche.ConstantVal) = cv
  rw [h.label, renameParams_map (universeNames_nodup _) ((universeNames_length _).trans h.count),
    renamed h.count, h.type]

private theorem PointAgrees.levels (h : PointAgrees history names q cv) :
    (sourceValue history q).type.allLevelParamsDefined (sourceValue history q).levelParams = true :=
  termLevelsDefined _ _ _ (h.closed.2.2.trans_eq (universeNames_length _).symm)

theorem PointAgrees.axiomInfo (h : PointAgrees history names q cv) :
    ConstantMatch names (.axiomInfo (sourceValue history q)) (.axiomInfo cv) :=
  ⟨h.levels, universeNames_nodup _, h.distinct, (universeNames_length _).trans h.count,
    congrArg ConLeche.ConstantInfo.axiomInfo h.header⟩

theorem PointAgrees.thmInfo (h : PointAgrees history names q cv) :
    ConstantMatch names (.thmInfo (sourceValue history q)) (.thmInfo cv) :=
  ⟨h.levels, universeNames_nodup _, h.distinct, (universeNames_length _).trans h.count,
    congrArg ConLeche.ConstantInfo.thmInfo h.header⟩

theorem PointAgrees.defnInfo (h : PointAgrees history names q cv) {body : VLean.Expr}
    {value : ConLeche.Expr} {hint hint' : ConLeche.ReducibilityHint}
    (closed : Families.Closed q.universes body)
    (translated : term (declarationNames (consumerNames history names) cv.levelParams) id body =
      value) :
    ConstantMatch names (.defnInfo (sourceValue history q)
      (term (declarationNames (inputNames history) (universeNames q.universes)) id body) hint)
      (.defnInfo cv value hint') :=
  ⟨⟨h.levels, termLevelsDefined _ _ _ (closed.2.2.trans_eq (universeNames_length _).symm)⟩,
    universeNames_nodup _, h.distinct, (universeNames_length _).trans h.count,
    congrArg₂ (fun a b => ConLeche.ConstantInfo.defnInfo a b .abbrev) h.header
      ((renamed h.count body).trans translated)⟩

private theorem mentions_term {P : Nat → Prop} {n : Names} {bad : Name} {e : VLean.Expr}
    (ref : References P e) (off : ∀ i, P i → n.constant i ≠ bad) :
    (term n id e).mentionsAnyConst [bad] = false := by
  induction e <;> simp_all [term, ConLeche.Expr.mentionsAnyConst, References]

private theorem mentions_rename {bad : Name} {levels : Name → Name} {e : ConLeche.Expr}
    (fixed : names bad = bad) (h : e.mentionsAnyConst [bad] = true) :
    (renameExpr names levels e).mentionsAnyConst [bad] = true := by
  induction e <;> simp_all [renameExpr, ConLeche.Expr.mentionsAnyConst] <;> grind

/-- A closed term has no free variables, so the resolver inspects every
constant that it mentions. -/
theorem refers_of_mentions {n : Names} {bad : Name} {e : VLean.Expr} (closed : e.fvb = 0)
    (h : (term n id e).mentionsAnyConst [bad] = true) : Encoder.Refers (term n id e) bad := by
  induction e <;> simp_all [term, ConLeche.Expr.mentionsAnyConst, VLean.Expr.fvb]
  case const => exact .const _ _
  case app f a hf ha => exact h.elim (fun x => .appFn (hf x)) (fun x => .appArg (ha x))
  case lam f a hf ha => exact h.elim (fun x => .lamType (hf x)) (fun x => .lamBody (ha x))
  case pi f a hf ha => exact h.elim (fun x => .piType (hf x)) (fun x => .piBody (ha x))
  case letE t v b ht hv hb =>
    rcases h with (h | h) | h
    · exact .letType (ht h)
    · exact .letValue (hv h)
    · exact .letBody (hb h)
  case proj i k e he =>
    rcases h with h | h
    · exact h ▸ .projStruct _ _ _
    · exact .projBody (he h)

/-- If the renamed body avoids `sorryAx`, so does the body in the history. -/
theorem PointAgrees.body_total (h : PointAgrees history names q cv) (history_ : Admits history Γ)
    (fixed : SorryFixed history names) {body : VLean.Expr}
    (refs : References (fun i => ∃ n, (i, n) ∈ historyEntries history) body)
    (avoids : ConLeche.usesSorry
      (term (declarationNames (consumerNames history names) cv.levelParams) id body) = false) :
    ConLeche.usesSorry
      (term (declarationNames (inputNames history) (universeNames q.universes)) id body) =
        false := by
  by_contra present
  have uses := Bool.eq_true_of_not_eq_false present
  have labelled : ∃ i, (i, sorryAxName) ∈ historyEntries history := by
    by_contra none
    refine present (mentions_term refs ?_)
    rintro i ⟨n, mem⟩ eq
    exact none ⟨i, ((inputNameAt history_ mem).symm.trans eq) ▸ mem⟩
  obtain ⟨i, mem⟩ := labelled
  have after := mentions_rename (levels := renameParams (universeNames q.universes) cv.levelParams)
    (fixed i mem) uses
  rw [renamed h.count] at after
  exact Bool.false_ne_true (avoids.symm.trans after)

theorem point_constants (mem : Declaration.point q ∈ history) {c : ConLeche.ConstantInfo}
    (has : c ∈ (inputPoint (inputNames history) q).constants) :
    c ∈ ConLeche.constantsOf (translate history) :=
  List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨.point q, List.mem_reverse.mpr mem, rfl⟩, has⟩

/-- An axiom appears as such under any name except `sorryAx`. The record
at `Quot.sound` is the quotient pin, which the history authenticates. -/
theorem axiom_source (run : Admits history Γ) (mem : Declaration.point q ∈ history)
    (kind : q.value = .axiomDecl) (off : q.name ≠ sorryAxName) :
    .axiomInfo (sourceValue history q) ∈ ConLeche.constantsOf (translate history) := by
  apply point_constants mem
  have form : inputPoint (inputNames history) q = .axiomDecl (sourceValue history q) := by
    unfold inputPoint
    rw [kind]
    rfl
  rw [form, ConLeche.Declaration.constants]
  by_cases sound : q.name = ConLeche.quotSoundName
  · rw [ite_eq_left (show (sourceValue history q).name = _ from sound)]
    exact List.mem_singleton.mpr
      (congrArg ConLeche.ConstantInfo.axiomInfo (quotientSoundInputPinned run mem sound)).symm
  · rw [ite_eq_right (show (sourceValue history q).name ≠ _ from sound),
      ite_eq_right (show (sourceValue history q).name ≠ _ from off)]
    exact List.mem_singleton_self _

theorem opaque_source (mem : Declaration.point q ∈ history) {body : VLean.Expr}
    (kind : q.value = .opaqueDecl body) :
    .axiomInfo (sourceValue history q) ∈ ConLeche.constantsOf (translate history) := by
  apply point_constants mem
  unfold inputPoint
  rw [kind]
  exact List.mem_singleton_self _

theorem theorem_source (mem : Declaration.point q ∈ history) {body : VLean.Expr}
    (kind : q.value = .theoremDecl body) :
    .thmInfo (sourceValue history q) ∈ ConLeche.constantsOf (translate history) := by
  apply point_constants mem
  unfold inputPoint
  rw [kind]
  exact List.mem_singleton_self _

theorem definition_source (mem : Declaration.point q ∈ history) {body : VLean.Expr}
    (kind : q.value = .definition body)
    (avoids : ConLeche.usesSorry
      (term (declarationNames (inputNames history) (universeNames q.universes)) id body) = false) :
    .defnInfo (sourceValue history q)
      (term (declarationNames (inputNames history) (universeNames q.universes)) id body) .abbrev ∈
        ConLeche.constantsOf (translate history) := by
  apply point_constants mem
  have form : inputPoint (inputNames history) q = .defnDecl (sourceValue history q)
      (term (declarationNames (inputNames history) (universeNames q.universes)) id body)
      .abbrev := by
    unfold inputPoint
    rw [kind]
    rfl
  rw [form, ConLeche.Declaration.constants, avoids]
  exact List.mem_singleton_self _

end VLean.EndToEnd
