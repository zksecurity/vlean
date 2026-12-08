import Spec.Rules.Families.NestedPublicRelaxedCertificate
import Proof.Families.NestedDecodeView
import Proof.Families.NestedViewCertificate

/-!
# The finite validation of the sources, the stage head support and the literal basis

The public rule reads every term at one of six fixed stage bundles built from the preceding
context `before` and a list of `SourceEntry`s (`Sources before groups`). Spec's `SourceEntry.valid`
reads only finitely many facts of `before`: stored types and values, slot kinds, `natOpClass` and
`eliminator` columns, `indData`, `ctorOf` and `ctorData` rows, and the list `groups`. This module
decides it.

**The conditional context assumption.** `Fact` lists the finitely many facts of `before` the
validation reads, and `Holds before F` says each holds. Nothing here proves that a given prefix
establishes the facts; that is the admission history's job. Every conclusion is conditional on
`Holds before F`, and the assumption is satisfiable (`Fact.context` is a model when the columns are
functional, `holds_context`). The facts a numeric run lists are read from the prerequisite
metadata; `Holds` is the exact statement that the real context contains them.

* `entryValidB`/`sourcesB` decide `SourceEntry.valid` and the `Sources` structure (distinct indices,
  every constructor of a former present) from `F` and `groups`.
* `headSupport_*` show `HeadSupport` at each of the six fixed bundles from `Sources` alone: every
  entry of a view carries a type fact, a stored source entry by validity and an extension by the
  stage's typed entries, so no `isInd` assumption is read.
* `natEntryB` and `stringEntryB` produce the literal basis entries (`NatEntry`, `StringEntry`) from
  the facts, including the support slots.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicSourceCertificate
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Families.Nested.PublicCheck
  VLean.FamilySoundness.NestedDecodeView VLean.FamilySoundness.NestedViewCertificate

deriving instance DecidableEq for VLean.Level
deriving instance DecidableEq for VLean.Expr
deriving instance DecidableEq for VLean.Core.Families.Constant
deriving instance DecidableEq for VLean.Core.Families.Nested.SourceMember
deriving instance DecidableEq for VLean.Core.Families.Nested.SourceGroup
deriving instance DecidableEq for VLean.Core.Families.Nested.PublicCheck.SourceEntry
deriving instance DecidableEq for VLean.Core.SlotKind
deriving instance DecidableEq for VLean.Core.StringPin

/-! ## The facts of the preceding context -/

/-- A fact of the preceding context. -/
inductive Fact where
  | type (index arity : Nat) (t : Expr) (provider : Nat)
  | value (index : Nat) (body : Expr) (provider : Nat)
  | kind (index : Nat) (k : SlotKind)
  | natOp (index n : Nat)
  | elim (index : Nat) (b : Bool)
  | slotType (index : Nat) (t : Expr)
  | indData (index np nIdx nCtors recursive : Nat)
  | ctorOf (ctor ind j : Nat)
  | ctorData (ctor np nFields provider : Nat)
  | natAddr (index : Nat)
  | natCtor (index : Nat) (succ : Bool)
  | strAddr (index : Nat) (pin : StringPin)
  | isInd (index : Nat)
  deriving DecidableEq

/-- The slot a fact concerns. -/
def Fact.slot : Fact → Nat
  | .type i .. => i
  | .value i .. => i
  | .kind i _ => i
  | .natOp i _ => i
  | .elim i _ => i
  | .slotType i _ => i
  | .indData i .. => i
  | .ctorOf k .. => k
  | .ctorData k .. => k
  | .natAddr i => i
  | .natCtor i _ => i
  | .strAddr i _ => i
  | .isInd i => i

def Fact.holds (before : Context) : Fact → Prop
  | .type i a t p => before.1.constType i a t p
  | .value i b p => before.1.constValue i b p
  | .kind i k => before.1.kind i = k
  | .natOp i n => before.1.natOpClass i = n
  | .elim i b => before.1.eliminator i = b
  | .slotType i t => before.1.slotType i = t
  | .indData i a b c r => before.2.indData i a b c r
  | .ctorOf k c j => before.2.ctorOf k c j
  | .ctorData k a b q => before.2.ctorData k a b q
  | .natAddr i => before.1.natAddress i = true
  | .natCtor i s => before.1.natCtorAddress i = some s
  | .strAddr i p => before.1.stringAddress i = some p
  | .isInd i => before.2.isInd i = true

/-- **The conditional context assumption**: the preceding context contains these facts. -/
def Holds (before : Context) (F : List Fact) : Prop := ∀ f ∈ F, f.holds before


/-! ## The assumption is satisfiable

`Fact.context F` is the least context containing the facts, its columns read from the first fact at
each slot. When the facts never give one column two values at a slot (`Functional`), it satisfies
`Holds`, so the conditional assumption is consistent and the conclusions above are not vacuous. -/

/-- The first value a column fact gives at a slot. -/
def column {α : Type} (F : List Fact) (ext : Fact → Option α) (default : α) : α :=
  (F.findSome? ext).getD default

def Fact.context (F : List Fact) : Context :=
  ({ kind := fun i => column F (fun | .kind j k => if j == i then some k else none | _ => none) .other
     natOpClass := fun i => column F (fun | .natOp j n => if j == i then some n else none | _ => none) 0
     eliminator := fun i => column F (fun | .elim j b => if j == i then some b else none | _ => none) false
     eagerReduce := fun _ => false
     constType := fun i a t q => Fact.type i a t q ∈ F
     constValue := fun i b q => Fact.value i b q ∈ F
     natAddress := fun i => F.any fun | .natAddr j => j == i | _ => false
     natCtorAddress := fun i => column F (fun | .natCtor j s => if j == i then some (some s) else none | _ => none) none
     boolCtorAddress := fun _ => none
     stringAddress := fun i => column F (fun | .strAddr j p => if j == i then some (some p) else none | _ => none) none
     quotAddress := fun _ => none
     slotType := fun i => column F (fun | .slotType j t => if j == i then some t else none | _ => none) (.sort .zero)
     slotPrivate := fun _ => false
     recData := fun _ _ _ _ => False },
   { universeCount := fun _ => 0
     ctorOf := fun k c j => Fact.ctorOf k c j ∈ F
     indData := fun i a b c r => Fact.indData i a b c r ∈ F
     ctorData := fun k a b q => Fact.ctorData k a b q ∈ F
     isInd := fun i => F.any fun | .isInd j => j == i | _ => false
     exprPrivate := fun _ => false
     recK := fun _ _ _ => False
     recItem := fun _ _ _ _ _ => False })

/-- No column takes two values at a slot. -/
def Fact.agree : Fact → Fact → Prop
  | .kind i k, .kind j l => i = j → k = l
  | .natOp i n, .natOp j m => i = j → n = m
  | .elim i b, .elim j c => i = j → b = c
  | .slotType i t, .slotType j u => i = j → t = u
  | .natCtor i s, .natCtor j r => i = j → s = r
  | .strAddr i p, .strAddr j r => i = j → p = r
  | _, _ => True

def Functional (F : List Fact) : Prop := ∀ f ∈ F, ∀ g ∈ F, f.agree g

theorem column_of_mem {α : Type} {F : List Fact} {ext : Fact → Option α} {d a : α} {f : Fact}
    (hf : f ∈ F) (h : ext f = some a) (uniq : ∀ g ∈ F, ∀ b, ext g = some b → b = a) :
    column F ext d = a := by
  unfold column
  cases hc : F.findSome? ext with
  | none =>
    have := List.findSome?_eq_none_iff.mp hc f hf
    rw [h] at this
    cases this
  | some b =>
    obtain ⟨l₁, g, l₂, hl, hg, -⟩ := List.findSome?_eq_some_iff.mp hc
    have hgF : g ∈ F := by rw [hl]; simp
    simp [uniq g hgF b hg]


def Fact.agreeB : Fact → Fact → Bool
  | .kind i k, .kind j l => i != j || decide (k = l)
  | .natOp i n, .natOp j m => i != j || n == m
  | .elim i b, .elim j c => i != j || b == c
  | .slotType i t, .slotType j u => i != j || decide (t = u)
  | .natCtor i s, .natCtor j r => i != j || s == r
  | .strAddr i p, .strAddr j r => i != j || decide (p = r)
  | _, _ => true

theorem Fact.agreeB_sound {f g : Fact} (h : f.agreeB g = true) : f.agree g := by
  cases f <;> cases g <;>
    first
    | exact trivial
    | (simp only [Fact.agreeB, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at h
       intro e
       rcases h with h | h
       · exact absurd e h
       · exact h)

/-- The facts' functionality, decided. -/
def functionalB (F : List Fact) : Bool := F.all fun f => F.all fun g => f.agreeB g

theorem functionalB_sound {F : List Fact} (h : functionalB F = true) : Functional F :=
  fun f hf g hg => Fact.agreeB_sound (List.all_eq_true.mp (List.all_eq_true.mp h f hf) g hg)

theorem holds_context {F : List Fact} (fn : Functional F) : Holds (Fact.context F) F := by
  intro f hf
  cases f with
  | type i a t p => exact hf
  | value i b p => exact hf
  | kind i k =>
    refine column_of_mem (f := .kind i k) hf (by simp) ?_
    intro g hg b hgb
    cases g <;> simp at hgb
    rename_i j l
    obtain ⟨rfl, rfl⟩ := hgb
    exact (fn _ hg _ hf rfl)
  | natOp i n =>
    refine column_of_mem (f := .natOp i n) hf (by simp) ?_
    intro g hg b hgb
    cases g <;> simp at hgb
    rename_i j m
    obtain ⟨rfl, rfl⟩ := hgb
    exact (fn _ hg _ hf rfl)
  | elim i b =>
    refine column_of_mem (f := .elim i b) hf (by simp) ?_
    intro g hg c hgb
    cases g <;> simp at hgb
    rename_i j m
    obtain ⟨rfl, rfl⟩ := hgb
    exact (fn _ hg _ hf rfl)
  | slotType i t =>
    refine column_of_mem (f := .slotType i t) hf (by simp) ?_
    intro g hg c hgb
    cases g <;> simp at hgb
    rename_i j m
    obtain ⟨rfl, rfl⟩ := hgb
    exact (fn _ hg _ hf rfl)
  | indData i a b c r => exact hf
  | ctorOf k c j => exact hf
  | ctorData k a b q => exact hf
  | natAddr i => simp only [Fact.holds, Fact.context]; exact List.any_eq_true.mpr ⟨_, hf, by simp⟩
  | natCtor i s =>
    refine column_of_mem (f := .natCtor i s) hf (by simp) ?_
    intro g hg c hgb
    cases g <;> simp at hgb
    rename_i j m
    obtain ⟨rfl, rfl⟩ := hgb
    rw [fn _ hg _ hf rfl]
  | strAddr i p =>
    refine column_of_mem (f := .strAddr i p) hf (by simp) ?_
    intro g hg c hgb
    cases g <;> simp at hgb
    rename_i j m
    obtain ⟨rfl, rfl⟩ := hgb
    rw [fn _ hg _ hf rfl]
  | isInd i => simp only [Fact.holds, Fact.context]; exact List.any_eq_true.mpr ⟨_, hf, by simp⟩

/-! ## Reading the facts -/

def hasType (F : List Fact) (i a : Nat) (t : Expr) : Bool :=
  F.any fun | .type i' a' t' _ => i' == i && a' == a && decide (t' = t) | _ => false

theorem hasType_sound {before : Context} {F : List Fact} (hold : Holds before F) {i a : Nat} {t : Expr}
    (h : hasType F i a t = true) : ∃ q, before.1.constType i a t q := by
  unfold hasType at h
  obtain ⟨f, hf, hh⟩ := List.any_eq_true.mp h
  cases f <;> simp at hh
  rename_i i' a' t' p
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
  exact ⟨p, hold _ hf⟩

/-- A type fact and a value fact of the same provider. -/
def hasTypeValue (F : List Fact) (i a : Nat) (t body : Expr) : Bool :=
  F.any fun
    | .type i' a' t' q => i' == i && a' == a && decide (t' = t) &&
        F.any fun | .value i'' b q' => i'' == i && decide (b = body) && q' == q | _ => false
    | _ => false

theorem hasTypeValue_sound {before : Context} {F : List Fact} (hold : Holds before F) {i a : Nat}
    {t body : Expr} (h : hasTypeValue F i a t body = true) :
    ∃ q, before.1.constType i a t q ∧ before.1.constValue i body q := by
  unfold hasTypeValue at h
  obtain ⟨f, hf, hh⟩ := List.any_eq_true.mp h
  cases f <;> simp only [Bool.false_eq_true] at hh
  rename_i i' a' t' q
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hv⟩ := hh
  obtain ⟨g, hg, hgg⟩ := List.any_eq_true.mp hv
  cases g <;> simp only [Bool.false_eq_true] at hgg
  rename_i i'' b q'
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgg
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hgg
  exact ⟨q', hold _ hf, hold _ hg⟩

def hasKind (F : List Fact) (i : Nat) (k : SlotKind) : Bool :=
  F.any fun | .kind i' k' => i' == i && decide (k' = k) | _ => false

theorem hasKind_sound {before : Context} {F : List Fact} (hold : Holds before F) {i : Nat} {k : SlotKind}
    (h : hasKind F i k = true) : before.1.kind i = k := by
  unfold hasKind at h
  obtain ⟨f, hf, hh⟩ := List.any_eq_true.mp h
  cases f <;> simp at hh
  rename_i i' k'
  obtain ⟨rfl, rfl⟩ := hh
  exact hold _ hf

def hasNatOp (F : List Fact) (i n : Nat) : Bool :=
  F.any fun | .natOp i' n' => i' == i && n' == n | _ => false

theorem hasNatOp_sound {before : Context} {F : List Fact} (hold : Holds before F) {i n : Nat}
    (h : hasNatOp F i n = true) : before.1.natOpClass i = n := by
  unfold hasNatOp at h
  obtain ⟨f, hf, hh⟩ := List.any_eq_true.mp h
  cases f <;> simp at hh
  rename_i i' n'
  obtain ⟨rfl, rfl⟩ := hh
  exact hold _ hf

def hasElim (F : List Fact) (i : Nat) (b : Bool) : Bool :=
  F.any fun | .elim i' b' => i' == i && b' == b | _ => false

theorem hasElim_sound {before : Context} {F : List Fact} (hold : Holds before F) {i : Nat} {b : Bool}
    (h : hasElim F i b = true) : before.1.eliminator i = b := by
  unfold hasElim at h
  obtain ⟨f, hf, hh⟩ := List.any_eq_true.mp h
  cases f <;> simp at hh
  rename_i i' b'
  obtain ⟨rfl, rfl⟩ := hh
  exact hold _ hf

def hasIndData (F : List Fact) (i np ni nc r : Nat) : Bool :=
  F.any fun | .indData i' a b c d => i' == i && a == np && b == ni && c == nc && d == r | _ => false

theorem hasIndData_sound {before : Context} {F : List Fact} (hold : Holds before F) {i np ni nc r : Nat}
    (h : hasIndData F i np ni nc r = true) : before.2.indData i np ni nc r := by
  unfold hasIndData at h
  obtain ⟨f, hf, hh⟩ := List.any_eq_true.mp h
  cases f <;> simp at hh
  rename_i i' a b c d
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hh
  exact hold _ hf

def hasCtorOf (F : List Fact) (k c j : Nat) : Bool :=
  F.any fun | .ctorOf k' c' j' => k' == k && c' == c && j' == j | _ => false

theorem hasCtorOf_sound {before : Context} {F : List Fact} (hold : Holds before F) {k c j : Nat}
    (h : hasCtorOf F k c j = true) : before.2.ctorOf k c j := by
  unfold hasCtorOf at h
  obtain ⟨f, hf, hh⟩ := List.any_eq_true.mp h
  cases f <;> simp at hh
  rename_i k' c' j'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
  exact hold _ hf

def hasCtorData (F : List Fact) (k np nf : Nat) : Bool :=
  F.any fun | .ctorData k' a b _ => k' == k && a == np && b == nf | _ => false

theorem hasCtorData_sound {before : Context} {F : List Fact} (hold : Holds before F) {k np nf : Nat}
    (h : hasCtorData F k np nf = true) : ∃ q, before.2.ctorData k np nf q := by
  unfold hasCtorData at h
  obtain ⟨f, hf, hh⟩ := List.any_eq_true.mp h
  cases f <;> simp at hh
  rename_i k' a b q
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
  exact ⟨q, hold _ hf⟩

/-! ## The sources -/

instance (arity : Nat) (e : Expr) : Decidable (Syntax arity e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **`SourceEntry.valid`, decided** from the facts and the public groups. -/
def entryValidB (F : List Fact) (groups : List SourceGroup) (e : SourceEntry) : Bool :=
  hasType F e.index e.arity e.type && decide (Syntax e.arity e.type) &&
    match e with
    | .typeOnly _ _ _ => true
    | .former g m => decide (g ∈ groups) && decide (m ∈ g.members) &&
        hasIndData F m.former.index g.numParams m.numIndices m.ctors.length g.recursive.toNat
    | .ctor g m c j nf => decide (g ∈ groups) && decide (m ∈ g.members) && decide (m.ctors[j]? = some c) &&
        hasCtorOf F c.index m.former.index j && hasCtorData F c.index g.numParams nf
    | .alias i target _ => hasKind F i .definition && hasNatOp F i 0 && hasElim F i false &&
        hasTypeValue F i 0 e.type (.const target [])
    | .definition i arity type body => decide (Syntax arity body) && hasKind F i .definition &&
        hasNatOp F i 0 && hasElim F i false && hasTypeValue F i arity type body

theorem entryValidB_sound {before : Context} {F : List Fact} (hold : Holds before F)
    {groups : List SourceGroup} {e : SourceEntry} (h : entryValidB F groups e = true) :
    e.valid before groups := by
  unfold entryValidB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨hasType_sound hold h1, h2, ?_⟩
  cases e with
  | typeOnly i a t => trivial
  | former g m =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    exact ⟨h3.1.1, h3.1.2, hasIndData_sound hold h3.2⟩
  | ctor g m c j nf =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    obtain ⟨⟨⟨⟨hg, hm⟩, hc⟩, ho⟩, hd⟩ := h3
    exact ⟨hg, hm, hc, hasCtorOf_sound hold ho, hasCtorData_sound hold hd⟩
  | alias i target s =>
    simp only [Bool.and_eq_true] at h3
    obtain ⟨⟨⟨hk, hn⟩, he⟩, ht⟩ := h3
    exact ⟨hasKind_sound hold hk, hasNatOp_sound hold hn, hasElim_sound hold he,
      hasTypeValue_sound hold ht⟩
  | definition i arity type body =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    obtain ⟨⟨⟨⟨hs, hk⟩, hn⟩, he⟩, ht⟩ := h3
    exact ⟨hs, hasKind_sound hold hk, hasNatOp_sound hold hn, hasElim_sound hold he,
      hasTypeValue_sound hold ht⟩

/-- Every constructor of a former entry is present as an entry. -/
def completeB (entries : List SourceEntry) : Bool :=
  entries.all fun e =>
    match e with
    | .former g m => (m.ctors.zipIdx).all fun (c, j) =>
        entries.any fun x =>
          match x with
          | .ctor g' m' c' j' _ => decide (g' = g) && decide (m' = m) && decide (c' = c) && j' == j
          | _ => false
    | _ => true

/-- **The `Sources` structure, decided.** -/
def sourcesB (F : List Fact) (groups : List SourceGroup) (entries : List SourceEntry) : Bool :=
  decide ((entries.map SourceEntry.index).Nodup) && entries.all (entryValidB F groups) && completeB entries

theorem completeB_sound {entries : List SourceEntry} (h : completeB entries = true) :
    ∀ e ∈ entries, ∀ g m, e = .former g m → ∀ j c, m.ctors[j]? = some c →
      ∃ nf, SourceEntry.ctor g m c j nf ∈ entries := by
  intro e he g m hge j c hc
  subst hge
  unfold completeB at h
  have := (List.all_eq_true.mp h) _ he
  simp only at this
  have hj : j < m.ctors.length := by
    rcases Nat.lt_or_ge j m.ctors.length with hlt | hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at hc
      simp at hc
  have hmem : (c, j) ∈ m.ctors.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simpa using hc
  have := (List.all_eq_true.mp this) _ hmem
  obtain ⟨x, hx, hxx⟩ := List.any_eq_true.mp this
  cases x <;> simp at hxx
  rename_i g' m' c' j' nf
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hxx
  exact ⟨nf, hx⟩

/-- **A decided source list is a `Sources`** over the facts' context. -/
def sourcesOf {before : Context} {F : List Fact} (hold : Holds before F) {groups : List SourceGroup}
    {entries : List SourceEntry} (h : sourcesB F groups entries = true) : Sources before groups where
  entries := entries
  distinct := by
    unfold sourcesB at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1
  valid := by
    unfold sourcesB at h
    simp only [Bool.and_eq_true] at h
    intro e he
    exact entryValidB_sound hold (List.all_eq_true.mp h.1.2 e he)
  complete := by
    unfold sourcesB at h
    simp only [Bool.and_eq_true] at h
    exact completeB_sound h.2

theorem sourcesOf_environment {before : Context} {F : List Fact} (hold : Holds before F)
    {groups : List SourceGroup} {entries : List SourceEntry} (h : sourcesB F groups entries = true) :
    (sourcesOf hold h).environment = ⟨entries.map SourceEntry.record, []⟩ := rfl

/-! ## Head support at the six fixed bundles -/

theorem record_name (e : SourceEntry) : e.record.name = indexNames.constant e.index := by
  cases e <;> rfl

theorem indexNames_constant_inj {i j : Nat} (h : indexNames.constant i = indexNames.constant j) : i = j := by
  simpa [indexNames] using h

/-- Every stored source entry has a type fact in `before`. -/
theorem sources_lookup {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    {i : Nat} {ci : ConLeche.ConstantInfo} (h : src.environment.find? (indexNames.constant i) = some ci) :
    ∃ a t q, before.1.constType i a t q := by
  unfold ConLeche.Env.find? at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Sources.environment, List.mem_map] at hm
  obtain ⟨e, he, rfl⟩ := hm
  rw [beq_iff_eq, record_name] at hp
  have := indexNames_constant_inj hp
  subst this
  obtain ⟨⟨q, hq⟩, -⟩ := src.valid e he
  exact ⟨e.arity, e.type, q, hq⟩

/-- **Head support at the preceding view.** -/
theorem headSupport_before {before : Context} {groups : List SourceGroup} (src : Sources before groups) :
    HeadSupport before src.environment := by
  intro i ci _ h
  exact sources_lookup src h

/-- Every stored constant named by a slot has a type fact at the stage. -/
def Lookup (stage : Context) (view : ConLeche.Env) : Prop :=
  ∀ i ci, view.find? (indexNames.constant i) = some ci → ∃ a t q, stage.1.constType i a t q

theorem Lookup.headSupport {stage : Context} {view : ConLeche.Env} (h : Lookup stage view) :
    HeadSupport stage view := fun i ci _ hci => h i ci hci

theorem lookup_append {stage : Context} {view : ConLeche.Env} {extra : List ConLeche.ConstantInfo}
    (hbase : Lookup stage view)
    (hextra : ∀ ci ∈ extra, ∀ i, ci.name = indexNames.constant i →
      ∃ a t q, stage.1.constType i a t q) :
    Lookup stage ⟨view.consts ++ extra, view.tables⟩ := by
  intro i ci h
  unfold ConLeche.Env.find? at h
  rw [List.find?_append] at h
  cases hb : List.find? (fun x => x.name == indexNames.constant i) view.consts with
  | some c =>
    rw [hb] at h
    simp only [Option.some_or, Option.some.injEq] at h
    subst h
    exact hbase i c (by unfold ConLeche.Env.find?; exact hb)
  | none =>
    rw [hb] at h
    simp only [Option.none_or] at h
    have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    exact hextra ci hm i (by simpa using hp)

theorem lookup_extendView {stage : Context} {view : ConLeche.Env} {ps : List ConLeche.Name}
    {cs : List Constant} (hbase : Lookup stage view)
    (hcs : ∀ c ∈ cs, ∃ a t q, stage.1.constType c.index a t q) :
    Lookup stage (extendView view ps cs) := by
  apply lookup_append hbase
  intro ci hci i hn
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hci
  have := indexNames_constant_inj hn
  subst this
  exact hcs c hc

/-- The staged constant types contain the preceding ones. -/
def Mono (s s' : Context) : Prop := ∀ i a t q, s.1.constType i a t q → s'.1.constType i a t q

theorem lookup_mono {s s' : Context} {view : ConLeche.Env} (hm : Mono s s') (h : Lookup s view) :
    Lookup s' view := fun i ci hci =>
  let ⟨a, t, q, hq⟩ := h i ci hci
  ⟨a, t, q, hm i a t q hq⟩

theorem lookup_sources {before : Context} {groups : List SourceGroup} (src : Sources before groups) :
    Lookup before src.environment := fun _ _ h => sources_lookup src h

theorem mono_withTypes (base : Context) (b : Block) (roles : Roles) (entries : List Entry) :
    Mono base (withTypes base b roles entries) := fun _ _ _ _ h => Or.inl h

theorem withTypes_type (base : Context) (b : Block) (roles : Roles) {entries : List Entry} {e : Entry}
    (he : e ∈ entries) :
    ∃ a t q, (withTypes base b roles entries).1.constType e.constant.index a t q :=
  ⟨e.universes, e.constant.type, 0, Or.inr ⟨e, he, rfl, rfl, rfl⟩⟩

theorem mono_auxTypes (p : PublicBlock) (Γ : Context) (typed : Bool) : Mono Γ (p.auxTypes Γ typed) :=
  fun _ _ _ _ h => Or.inl h

/-- The constants of a typed list of entries have type facts at their stage. -/
theorem typed_constants (base : Context) (b : Block) (roles : Roles) {entries : List Entry} :
    ∀ c ∈ entries.map (·.constant), ∃ a t q, (withTypes base b roles entries).1.constType c.index a t q := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  exact withTypes_type base b roles he

section Bundles
variable {before : Context} {groups : List SourceGroup} (roles : Roles) (src : Sources before groups)
  (p : PublicBlock)

theorem lookup_formerView :
    Lookup (formerStage before p roles) (formerView src p) :=
  lookup_extendView (lookup_mono (mono_withTypes before p.original roles p.original.formers)
    (lookup_sources src)) (typed_constants before p.original roles)

theorem lookup_ctorView :
    Lookup (ctorStage before p roles) (ctorView src p) :=
  lookup_extendView (lookup_mono (mono_withTypes before p.original roles _)
    (lookup_sources src)) (typed_constants before p.original roles)

/-- **Head support at the preceding bundle.** -/
theorem headSupport_beforeBundle : HeadSupport (beforeBundle src p).stage (beforeBundle src p).view :=
  (lookup_sources src).headSupport

/-- **Head support at the formers' bundle.** -/
theorem headSupport_formerBundle :
    HeadSupport (formerBundle roles src p).stage (formerBundle roles src p).view :=
  (lookup_formerView roles src p).headSupport

/-- **Head support at the constructor-row bundle.** -/
theorem headSupport_ctorRowBundle :
    HeadSupport (ctorRowBundle roles src p).stage (ctorRowBundle roles src p).view :=
  (lookup_ctorView roles src p).headSupport

/-- **Head support at the constructor-recursor bundle.** -/
theorem headSupport_ctorRecBundle :
    HeadSupport (ctorRecBundle roles src p).stage (ctorRecBundle roles src p).view :=
  (lookup_ctorView roles src p).headSupport

theorem generatedConsts_named (recs : List ConLeche.RecShape) (gtys : List ConLeche.Expr)
    (hr : ∀ r ∈ recs, ∃ x ∈ p.recursors, r.cvR.name = indexNames.constant x.constant.index) :
    ∀ cv ∈ generatedConsts recs gtys, ∃ x ∈ p.recursors, cv.name = indexNames.constant x.constant.index := by
  intro cv hcv
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hcv
  obtain ⟨x, hx, hxn⟩ := hr q.1 (List.of_mem_zip hq).1
  exact ⟨x, hx, hxn⟩

theorem shape_recs_named (sort : ConLeche.Level) :
    ∀ r ∈ (shape p sort).recs, ∃ x ∈ p.recursors, r.cvR.name = indexNames.constant x.constant.index := by
  intro r hr
  simp only [shape] at hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  exact ⟨q.1, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hq), rfl⟩

/-- A recursor record of the public block has a type fact at the rules' stage. -/
theorem recursor_typed (x : RecursorRecord) (hx : x ∈ p.recursors) :
    ∃ a t q, (ruleStage before p roles).1.constType x.constant.index a t q := by
  unfold PublicBlock.recursors at hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨a, t, q, hq⟩ := withTypes_type before p.original roles
      (entries := p.original.entries)
      (e := ⟨m.recursor, .recursor j, p.original.numUniverses + p.original.large.toNat⟩)
      (by
        unfold Block.entries Block.recursors
        simp only [List.mem_append, List.mem_map]
        exact Or.inr ⟨(m, j), List.mem_zipIdx_iff_getElem?.mpr hj, rfl⟩)
    exact ⟨a, t, q, mono_auxTypes p _ true _ _ _ _ hq⟩
  · exact ⟨_, _, 0, Or.inr ⟨rfl, x, h, rfl, rfl, rfl⟩⟩

/-- **Head support at the generated-rules bundle.** The generated constants are named by the recursors
of the block, whose types the stage publishes (the originals' by `withTypes`, the auxiliaries' by the
typed staging). -/
theorem headSupport_rulesBundle (w : RelaxedWitness) :
    HeadSupport (rulesBundle roles src p w).stage (rulesBundle roles src p w).view := by
  have hctor : Lookup (ruleStage before p roles) (ctorView src p) := by
    refine lookup_extendView (lookup_mono ?_ (lookup_sources src)) ?_
    · exact fun i a t q h =>
        mono_auxTypes p _ true i a t q (mono_withTypes before p.original roles _ i a t q h)
    · intro c hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      obtain ⟨a, t, q, hq⟩ := withTypes_type before p.original roles
        (entries := p.original.entries) (e := e) (by
          unfold Block.entries
          simp only [List.mem_append]
          rcases List.mem_append.mp he with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h))
      exact ⟨a, t, q, mono_auxTypes p _ true _ _ _ _ hq⟩
  refine (lookup_append (stage := ruleStage before p roles) (view := ctorView src p) hctor ?_).headSupport
  intro ci hci i hn
  obtain ⟨cv, hcv, rfl⟩ := List.mem_map.mp hci
  obtain ⟨x, hx, hxn⟩ := generatedConsts_named p _ _ (shape_recs_named p w.sort) cv hcv
  have := indexNames_constant_inj (hn.symm.trans hxn)
  subst this
  exact recursor_typed roles p x hx

/-- **Head support at the stream bundle** (the rules' bundle). -/
theorem headSupport_streamBundle (w : RelaxedWitness) :
    HeadSupport (streamBundle roles src p w).stage (streamBundle roles src p w).view :=
  headSupport_rulesBundle roles src p w

end Bundles

/-! ## The literal basis -/

def hasTypeAt (F : List Fact) (i a : Nat) : Bool :=
  F.any fun | .type i' a' _ _ => i' == i && a' == a | _ => false

theorem hasTypeAt_sound {before : Context} {F : List Fact} (hold : Holds before F) {i a : Nat}
    (h : hasTypeAt F i a = true) : ∃ t q, before.1.constType i a t q := by
  unfold hasTypeAt at h
  obtain ⟨f, hf, hh⟩ := List.any_eq_true.mp h
  cases f <;> simp at hh
  rename_i i' a' t p
  obtain ⟨rfl, rfl⟩ := hh
  exact ⟨t, p, hold _ hf⟩

def hasNatAddr (F : List Fact) (i : Nat) : Bool :=
  F.any fun | .natAddr i' => i' == i | _ => false

def natCtorB (F : List Fact) (succ : Bool) : Bool :=
  F.any fun | .natCtor c s => s == succ && hasTypeAt F c 0 | _ => false

def natSlotsB (F : List Fact) : Bool := natCtorB F false && natCtorB F true

theorem natSlots_sound {before : Context} {F : List Fact} (hold : Holds before F)
    (h : natSlotsB F = true) : NatSlots before.1 := by
  have one : ∀ succ, natCtorB F succ = true → NatCtorSlot before.1 succ := by
    intro succ h
    obtain ⟨f, hf, hh⟩ := List.any_eq_true.mp h
    cases f <;> simp at hh
    rename_i c s
    obtain ⟨rfl, ht⟩ := hh
    obtain ⟨t, p, hq⟩ := hasTypeAt_sound hold ht
    exact ⟨c, p, t, hold _ hf, hq⟩
  simp only [natSlotsB, Bool.and_eq_true] at h
  exact ⟨one _ h.1, one _ h.2⟩

/-- **A `Nat` literal slot's entry**, from the facts: the address, the stored type and the constructors'
support. -/
def natEntryB (F : List Fact) (slot : Nat) : Bool :=
  hasNatAddr F slot && hasTypeAt F slot 0 && natSlotsB F

theorem natEntry_of_B {before : Context} {F : List Fact} (hold : Holds before F) {slot : Nat}
    (h : natEntryB F slot = true) : ∃ x : NatEntry before.1, x.slot = slot := by
  unfold natEntryB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, ht⟩, hs⟩ := h
  obtain ⟨t, p, hq⟩ := hasTypeAt_sound hold ht
  obtain ⟨f, hf, hh⟩ := List.any_eq_true.mp ha
  cases f <;> simp at hh
  rename_i i'
  have hs' : i' = slot := hh
  subst hs'
  exact ⟨⟨i', p, t, hold _ hf, hq, natSlots_sound hold hs⟩, rfl⟩

/-- A string package member: a pin at a slot whose stored type is the slot type, at the arity. -/
def strConstB (F : List Fact) (pin : StringPin) (arity : Nat) : Bool :=
  F.any fun
    | .strAddr c p => p == pin &&
        F.any fun
          | .slotType c' t => c' == c &&
              F.any fun | .type c'' a t' _ => c'' == c && a == arity && decide (t' = t) | _ => false
          | _ => false
    | _ => false

theorem strConst_sound {before : Context} {F : List Fact} (hold : Holds before F) {pin : StringPin}
    {arity : Nat} (h : strConstB F pin arity = true) : StringSlot before.1 pin arity := by
  unfold strConstB at h
  obtain ⟨f, hf, hh⟩ := List.any_eq_true.mp h
  cases f <;> simp only [Bool.false_eq_true] at hh
  rename_i c p
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨hp, hs⟩ := hh
  obtain ⟨g, hg, hgg⟩ := List.any_eq_true.mp hs
  cases g <;> simp only [Bool.false_eq_true] at hgg
  rename_i c' t
  simp only [Bool.and_eq_true, beq_iff_eq] at hgg
  obtain ⟨hc, hq⟩ := hgg
  obtain ⟨k, hk, hkk⟩ := List.any_eq_true.mp hq
  cases k <;> simp at hkk
  rename_i c'' a t' p'
  obtain ⟨⟨hc2, ha⟩, ht⟩ := hkk
  have h1 : before.1.stringAddress c = some pin := by rw [← hp]; exact hold _ hf
  have h2 : before.1.slotType c = t := by have := hold _ hg; rw [hc] at this; exact this
  have h3 : before.1.constType c arity t p' := by
    have h := hold _ hk
    simp only [Fact.holds] at h
    rw [hc2, ha, ht] at h
    exact h
  exact ⟨c, p', h1, by rw [h2]; exact h3⟩

def hasStrAddr (F : List Fact) (i : Nat) (pin : StringPin) : Bool :=
  F.any fun | .strAddr i' p => i' == i && p == pin | _ => false

/-- **A `String` literal slot's entry**, from the facts. -/
def stringEntryB (F : List Fact) (slot : Nat) : Bool :=
  hasStrAddr F slot .stringType && hasTypeAt F slot 0 && natSlotsB F && strConstB F .ofList 0 &&
    strConstB F .listNil 1 && strConstB F .listCons 1 && strConstB F .charOfNat 0

theorem stringEntry_of_B {before : Context} {F : List Fact} (hold : Holds before F) {slot : Nat}
    (h : stringEntryB F slot = true) : ∃ x : StringEntry before.1, x.slot = slot := by
  unfold stringEntryB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨ha, ht⟩, hn⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨t, p, hq⟩ := hasTypeAt_sound hold ht
  obtain ⟨f, hf, hh⟩ := List.any_eq_true.mp ha
  cases f <;> simp at hh
  rename_i i' pin
  obtain ⟨rfl, rfl⟩ := hh
  exact ⟨⟨i', p, t, hold _ hf, hq, ⟨natSlots_sound hold hn, strConst_sound hold h1,
    strConst_sound hold h2, strConst_sound hold h3, strConst_sound hold h4⟩⟩, rfl⟩


/-! ## Freshness and constructor-data lookups over the constructed context -/

/-- No type fact is listed at slot `i`. -/
def typeFreeB (F : List Fact) (i : Nat) : Bool :=
  !(F.any fun | .type j _ _ _ => j == i | _ => false)

theorem typeFreeB_sound {F : List Fact} {i : Nat} (h : typeFreeB F i = true) :
    ∀ a t q, Fact.type i a t q ∉ F := by
  intro a t q hm
  unfold typeFreeB at h
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, not_exists, not_and] at h
  exact h _ hm (by simp)

/-- The slots of a public block carry no type fact. -/
def blockFreeB (F : List Fact) (p : PublicBlock) : Bool := p.constants.all fun c => typeFreeB F c.index

/-- **Freshness over the constructed context**, exact: its type relation is membership. -/
theorem fresh_context {F : List Fact} {i : Nat} (h : typeFreeB F i = true) :
    (Fact.context F).1.slotPrivate i = false ∧ ∀ u t q, ¬ (Fact.context F).1.constType i u t q :=
  ⟨rfl, fun u t q hq => typeFreeB_sound h u t q hq⟩

theorem blockFresh_context {F : List Fact} {p : PublicBlock} (h : blockFreeB F p = true) :
    ∀ c ∈ p.constants, (Fact.context F).1.slotPrivate c.index = false ∧
      ∀ u t q, ¬ (Fact.context F).1.constType c.index u t q :=
  fun c hc => fresh_context (List.all_eq_true.mp h c hc)

/-- **A constructor-data lookup over the constructed context.** -/
theorem ctorData_context {F : List Fact} {i np nf : Nat} (h : hasCtorData F i np nf = true) :
    ∃ q, (Fact.context F).2.ctorData i np nf q := by
  unfold hasCtorData at h
  obtain ⟨f, hf, hh⟩ := List.any_eq_true.mp h
  cases f <;> simp at hh
  rename_i k' a b q
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
  exact ⟨q, hf⟩

end VLean.FamilySoundness.NestedPublicSourceCertificate
