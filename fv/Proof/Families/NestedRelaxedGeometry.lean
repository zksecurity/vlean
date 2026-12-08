import Spec.Rules.Families.NestedPublicRelaxedCertificate
import Spec.Rules.Families.NestedPublicSites

/-!
# The geometric fields of the relaxed certificate, decided

Boolean decision functions, with soundness, for the relaxed certificate's raw geometry: the stored-term
bounds, the literal readings of the formers, constructors, originals' majors and auxiliary recursors
(`PiTail` and `Spine` readings), the recursive flag, names and rule keys. Each reads only the public
records; the source context enters as the callback `ctorDataB` (positive, with `before.2.ctorData`).
No checker operation is evaluated.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRelaxedGeometry
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Families.Nested.PublicCheck

deriving instance DecidableEq for VLean.Level
deriving instance DecidableEq for VLean.Expr

instance syntaxDecidable (n : Nat) (e : Expr) : Decidable (Syntax n e) :=
  inferInstanceAs (Decidable (e.lbr = 0 ∧ e.fvb = 0 ∧ exprLpb e ≤ n))

/-! ## `PiTail` and `Spine` -/

def piTailOf : Expr → Nat → Option Expr
  | t, 0 => some t
  | .pi _ b, k + 1 => piTailOf b k
  | _, _ + 1 => none

theorem piTailOf_sound : ∀ (t : Expr) (k : Nat) (body : Expr), piTailOf t k = some body → PiTail t k body
  | t, 0, body, h => by
    simp only [piTailOf, Option.some.injEq] at h; subst h; exact .pi_tail_nil t
  | .pi a b, k + 1, body, h => .pi_tail_step a b body k (piTailOf_sound b k body h)
  | .bvar _, k + 1, _, h | .fvar _ _, k + 1, _, h | .sort _, k + 1, _, h | .const _ _, k + 1, _, h
  | .app _ _, k + 1, _, h | .lam _ _, k + 1, _, h | .letE _ _ _, k + 1, _, h | .proj _ _ _, k + 1, _, h
  | .natLit _, k + 1, _, h | .strLit _, k + 1, _, h => by simp [piTailOf] at h

def spineOf : Expr → Expr × List Expr
  | .app f a => ((spineOf f).1, (spineOf f).2 ++ [a])
  | e => (e, [])

theorem spineOf_spine : ∀ e : Expr, Spine e (spineOf e).1 (spineOf e).2
  | .app f a => by
    simp only [spineOf]
    exact .spine_app f a _ _ (spineOf_spine f)
  | .bvar i => .spine_head _ (fun _ _ => by simp)
  | .fvar _ _ => .spine_head _ (fun _ _ => by simp)
  | .sort _ => .spine_head _ (fun _ _ => by simp)
  | .const _ _ => .spine_head _ (fun _ _ => by simp)
  | .lam _ _ => .spine_head _ (fun _ _ => by simp)
  | .pi _ _ => .spine_head _ (fun _ _ => by simp)
  | .letE _ _ _ => .spine_head _ (fun _ _ => by simp)
  | .proj _ _ _ => .spine_head _ (fun _ _ => by simp)
  | .natLit _ => .spine_head _ (fun _ _ => by simp)
  | .strLit _ => .spine_head _ (fun _ _ => by simp)

/-! ## The fields -/

def boundsB (p : PublicBlock) : Bool :=
  (p.original.formers ++ p.original.constructors).all
      (fun e => decide (Syntax p.original.numUniverses e.constant.type)) &&
    p.recursors.all fun r =>
      decide (Syntax (p.original.numUniverses + p.original.large.toNat) r.constant.type) &&
        r.rules.all fun row => decide (Syntax (p.original.numUniverses + p.original.large.toNat) row.rhs)

theorem boundsB_sound {p : PublicBlock} (h : boundsB p = true) :
    (∀ e ∈ p.original.formers ++ p.original.constructors,
      Syntax p.original.numUniverses e.constant.type) ∧
    ∀ r ∈ p.recursors, Syntax (p.original.numUniverses + p.original.large.toNat) r.constant.type ∧
      ∀ row ∈ r.rules, Syntax (p.original.numUniverses + p.original.large.toNat) row.rhs := by
  simp only [boundsB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, fun r hr => ⟨(by simpa using (h.2 r hr).1), fun row hrow => by simpa using (h.2 r hr).2 row hrow⟩⟩

def formerTelescopesB (p : PublicBlock) : Bool :=
  p.original.members.all fun m =>
    match fieldPiSpine m.former.type with
    | (ds, .sort _) => ds.length == p.original.numParams + m.numIndices
    | _ => false

theorem formerTelescopesB_sound {p : PublicBlock} (h : formerTelescopesB p = true) :
    ∀ m ∈ p.original.members, ∃ ds u,
      fieldPiSpine m.former.type = (ds, .sort u) ∧ ds.length = p.original.numParams + m.numIndices := by
  intro m hm
  have := List.all_eq_true.mp h m hm
  cases hf : fieldPiSpine m.former.type with
  | mk ds r =>
    cases r <;> simp only [hf] at this <;> try (simp at this; done)
    case sort u => exact ⟨ds, u, rfl, by simpa using this⟩

def recursiveFlagB (p : PublicBlock) : Bool := p.original.recursive == syntacticRecursive p.original

theorem recursiveFlagB_sound {p : PublicBlock} (h : recursiveFlagB p = true) :
    p.original.recursive = syntacticRecursive p.original := by simpa [recursiveFlagB] using h

def ctorHeadsB (p : PublicBlock) : Bool :=
  p.original.members.all fun m => m.ctors.all fun k =>
    match piTailOf k.type (p.original.numParams + k.numFields) with
    | some body =>
      match (spineOf body).1 with
      | .const i us => i == m.former.index && decide (us = universes p.original.numUniverses 0)
      | _ => false
    | none => false

theorem ctorHeadsB_sound {p : PublicBlock} (h : ctorHeadsB p = true) :
    ∀ m ∈ p.original.members, ∀ k ∈ m.ctors, ∃ body args,
      PiTail k.type (p.original.numParams + k.numFields) body ∧
      Spine body (.const m.former.index (universes p.original.numUniverses 0)) args := by
  intro m hm k hk
  have := List.all_eq_true.mp (List.all_eq_true.mp h m hm) k hk
  cases ht : piTailOf k.type (p.original.numParams + k.numFields) with
  | none => simp [ht] at this
  | some body =>
    simp only [ht] at this
    cases hs : (spineOf body).1 with
    | const i us =>
      simp only [hs, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      refine ⟨body, (spineOf body).2, piTailOf_sound _ _ _ ht, ?_⟩
      have sp := spineOf_spine body
      rw [hs] at sp
      rw [← this.1, ← this.2]; exact sp
    | _ => simp [hs] at this

def originalMajorsB (p : PublicBlock) : Bool :=
  p.original.members.all fun m =>
    match piTailOf m.recursor.type (p.recPrefix + m.numIndices) with
    | some (.pi dom _) =>
      match spineOf dom with
      | (.const i us, args) =>
        i == m.former.index && decide (us = universes p.original.numUniverses p.original.large.toNat) &&
          decide (args.take p.original.numParams = leadingParams p.original.numParams (p.recPrefix + m.numIndices))
      | _ => false
    | _ => false

theorem originalMajorsB_sound {p : PublicBlock} (h : originalMajorsB p = true) :
    ∀ m ∈ p.original.members, ∃ dom body args,
      PiTail m.recursor.type (p.recPrefix + m.numIndices) (.pi dom body) ∧
      Spine dom (.const m.former.index (universes p.original.numUniverses p.original.large.toNat)) args ∧
      args.take p.original.numParams = leadingParams p.original.numParams (p.recPrefix + m.numIndices) := by
  intro m hm
  have := List.all_eq_true.mp h m hm
  cases ht : piTailOf m.recursor.type (p.recPrefix + m.numIndices) with
  | none => simp [ht] at this
  | some t =>
    cases t with
    | pi dom body =>
      simp only [ht] at this
      cases hs : spineOf dom with
      | mk hd args =>
        cases hd with
        | const i us =>
          simp only [hs, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
          refine ⟨dom, body, args, piTailOf_sound _ _ _ ht, ?_, this.2⟩
          have sp := spineOf_spine dom
          rw [hs] at sp
          rw [← this.1.1, ← this.1.2]; exact sp
        | _ => simp [hs] at this
    | _ => simp [ht] at this

/-! ## Names, flags and the auxiliary recursors -/

def structureB (p : PublicBlock) : Bool := !p.original.members.isEmpty && !p.auxiliary.isEmpty

theorem structureB_sound {p : PublicBlock} (h : structureB p = true) :
    p.original.members ≠ [] ∧ p.auxiliary ≠ [] := by
  simp only [structureB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  exact h

def indexNodupB (p : PublicBlock) : Bool := decide ((p.constants.map (·.index)).Nodup)

def namesB (p : PublicBlock) : Bool := decide ((p.constants.map (·.name)).Nodup)

def originalNamesB (p : PublicBlock) : Bool :=
  p.original.members.all fun m => m.recursor.name == m.former.name.str "rec" && !m.isK

theorem originalNamesB_sound {p : PublicBlock} (h : originalNamesB p = true) :
    ∀ m ∈ p.original.members, m.recursor.name = m.former.name.str "rec" ∧ m.isK = false := by
  intro m hm
  have := List.all_eq_true.mp h m hm
  simpa using this

def auxNamesB (p : PublicBlock) : Bool :=
  match p.original.members.head? with
  | some first => p.auxiliary.zipIdx.all fun (a, i) =>
      a.constant.name == first.former.name.str ("rec_" ++ toString (i + 1))
  | none => true

theorem auxNamesB_sound {p : PublicBlock} (h : auxNamesB p = true) :
    ∀ (i : Nat) a first, p.auxiliary[i]? = some a → p.original.members.head? = some first →
      a.constant.name = first.former.name.str ("rec_" ++ toString (i + 1)) := by
  intro i a first hi hf
  simp only [auxNamesB, hf] at h
  have mem : (a, i) ∈ p.auxiliary.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hi
  simpa using List.all_eq_true.mp h (a, i) mem

def ruleKeysB (p : PublicBlock) : Bool := p.recursors.all fun r => decide ((r.rules.map (·.ctor)).Nodup)

theorem ruleKeysB_sound {p : PublicBlock} (h : ruleKeysB p = true) :
    ∀ r ∈ p.recursors, (r.rules.map (·.ctor)).Nodup := by
  intro r hr; simpa using List.all_eq_true.mp h r hr

/-- One auxiliary recursor read at one source member. -/
def auxMatchB (p : PublicBlock) (cd : Nat → Nat → Nat → Bool) (g : SourceGroup) (m : SourceMember)
    (a : RecursorRecord) : Bool :=
  (match piTailOf a.constant.type (p.recPrefix + a.numIndices) with
    | some (.pi dom _) =>
      match (spineOf dom).1 with
      | .const i _ => i == m.former.index
      | _ => false
    | _ => false) &&
  !((p.original.members.map (·.former.index)).contains m.former.index) &&
  decide (a.rules.map (·.ctor) = m.ctors.map (·.index)) &&
  a.rules.zipIdx.all fun (row, j) =>
    match m.ctors[j]? with
    | some k => cd k.index g.numParams row.numFields
    | none => false

def auxRulesB (p : PublicBlock) (groups : List SourceGroup) (cd : Nat → Nat → Nat → Bool) : Bool :=
  p.auxiliary.all fun a => groups.any fun g => g.members.any fun m => auxMatchB p cd g m a

theorem auxRulesB_sound {before : Context} {p : PublicBlock} {groups : List SourceGroup}
    {cd : Nat → Nat → Nat → Bool}
    (hcd : ∀ i np nf, cd i np nf = true → ∃ q, before.2.ctorData i np nf q)
    (h : auxRulesB p groups cd = true) :
    ∀ a ∈ p.auxiliary, ∃ g ∈ groups, ∃ m ∈ g.members, ∃ dom body us args,
      PiTail a.constant.type (p.recPrefix + a.numIndices) (.pi dom body) ∧
      Spine dom (.const m.former.index us) args ∧
      m.former.index ∉ p.original.members.map (·.former.index) ∧
      a.rules.map (·.ctor) = m.ctors.map (·.index) ∧
      ∀ (j : Nat) row k, a.rules[j]? = some row → m.ctors[j]? = some k →
        ∃ q, before.2.ctorData k.index g.numParams row.numFields q := by
  intro a ha
  obtain ⟨g, hg, hgm⟩ := List.any_eq_true.mp (List.all_eq_true.mp h a ha)
  obtain ⟨m, hm, hmm⟩ := List.any_eq_true.mp hgm
  refine ⟨g, hg, m, hm, ?_⟩
  simp only [auxMatchB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmm
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hmm
  cases ht : piTailOf a.constant.type (p.recPrefix + a.numIndices) with
  | none => simp [ht] at c1
  | some t =>
    cases t with
    | pi dom body =>
      simp only [ht] at c1
      cases hs : (spineOf dom).1 with
      | const i us =>
        simp only [hs, beq_iff_eq] at c1
        refine ⟨dom, body, us, (spineOf dom).2, piTailOf_sound _ _ _ ht, ?_, ?_, c3, ?_⟩
        · have sp := spineOf_spine dom
          rw [hs] at sp
          rw [← c1]; exact sp
        · simpa using c2
        · intro j row k hrow hk
          have mem : (row, j) ∈ a.rules.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hrow
          have := List.all_eq_true.mp c4 (row, j) mem
          simp only [hk] at this
          exact hcd _ _ _ this
      | _ => simp [hs] at c1
    | _ => simp [ht] at c1

end VLean.FamilySoundness.NestedRelaxedGeometry
