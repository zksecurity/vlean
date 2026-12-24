import Spec.TermAdmission.Admitted
import Proof.Families.NestedPublicSourceCertificate

/-!
# The facts an admission history publishes

`NestedPublicSourceCertificate.Holds before F` assumes the finitely many facts `F` of the preceding
context. This module derives them from the admission history. `foldFacts decls` lists the facts the
Spec's publication operations (`publishPoint`, `publishQuotient`, `Families.published`,
`PublicBlock.published`, with the roles `Reserved.roles (canonical prior)`) put into the context, and
`admits_holds` shows that every context `Γ` reached by `Admits decls Γ` satisfies `Holds Γ (foldFacts decls)`.

Each step publishes at fresh slots only (`Fresh`, and the nested certificate's `fresh`), and every fact
of the history sits at a slot that is typed, so a later step never overwrites an earlier fact. The
remaining premise is the history itself, `Admits decls Γ`; no fact is read from a name.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicContextFold
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Admission
open VLean.FamilySoundness.NestedPublicSourceCertificate (Fact Holds)

/-- **The invariant**: the facts hold and each sits at a typed slot. -/
def Inv (Γ : Context) (F : List Fact) : Prop :=
  Holds Γ F ∧ ∀ f ∈ F, ∃ a t q, Γ.1.constType f.slot a t q

/-- A step only changes the observations of the slots in `S`. -/
def Preserves (Γ Γ' : Context) (S : List Nat) : Prop :=
  ∀ f : Fact, f.slot ∉ S → f.holds Γ → f.holds Γ'

/-- A step only adds types. -/
def TypeMono (Γ Γ' : Context) : Prop := ∀ i a t q, Γ.1.constType i a t q → Γ'.1.constType i a t q

theorem typed_apart {Γ : Context} {F : List Fact} (h : Inv Γ F) {S : List Nat}
    (fresh : ∀ i ∈ S, Fresh Γ i) : ∀ f ∈ F, f.slot ∉ S := by
  intro f hf hs
  obtain ⟨a, t, q, hq⟩ := h.2 f hf
  exact fresh _ hs a t q hq

theorem inv_step {Γ Γ' : Context} {F G : List Fact} {S : List Nat} (h : Inv Γ F)
    (fresh : ∀ i ∈ S, Fresh Γ i) (pres : Preserves Γ Γ' S) (mono : TypeMono Γ Γ')
    (newHolds : ∀ f ∈ G, f.holds Γ') (newTyped : ∀ f ∈ G, ∃ a t q, Γ'.1.constType f.slot a t q) :
    Inv Γ' (G ++ F) := by
  have apart := typed_apart h fresh
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rcases List.mem_append.mp hf with hf | hf
    · exact newHolds f hf
    · exact pres f (apart f hf) (h.1 f hf)
  · rcases List.mem_append.mp hf with hf | hf
    · exact newTyped f hf
    · obtain ⟨a, t, q, hq⟩ := h.2 f hf
      exact ⟨a, t, q, mono _ _ _ _ hq⟩

/-! ## Points and quotient parts: `publish` -/

/-- The facts `publish` puts at slot `i`. -/
def publishFacts (i n : Nat) (type : Expr) (value : Option Expr) (kind : SlotKind) (primitive : Nat)
    (elim : Bool) (stringPin : Option StringPin) : List Fact :=
  [.type i n type 0, .kind i kind, .natOp i primitive, .elim i elim, .slotType i type] ++
    (value.map fun v => Fact.value i v 0).toList ++ (stringPin.map fun p => Fact.strAddr i p).toList

theorem publish_preserves (Γ : Context) (i n : Nat) (type : Expr) (value : Option Expr) (kind : SlotKind)
    (primitive : Nat) (eager elim : Bool) (stringPin : Option StringPin) (quotPin : Option QuotPin) :
    Preserves Γ (publish Γ i n type value kind primitive eager elim stringPin quotPin) [i] := by
  intro f hf h
  have hne : f.slot ≠ i := fun e => hf (by simp [e])
  cases f <;> simp only [Fact.holds, Fact.slot] at h hne ⊢ <;>
    first
    | exact Or.inl h
    | (simp [publish, hne, h])
    | exact h

theorem publish_mono (Γ : Context) (i n : Nat) (type : Expr) (value : Option Expr) (kind : SlotKind)
    (primitive : Nat) (eager elim : Bool) (stringPin : Option StringPin) (quotPin : Option QuotPin) :
    TypeMono Γ (publish Γ i n type value kind primitive eager elim stringPin quotPin) :=
  fun _ _ _ _ h => Or.inl h

theorem publish_new (Γ : Context) (i n : Nat) (type : Expr) (value : Option Expr) (kind : SlotKind)
    (primitive : Nat) (eager elim : Bool) (stringPin : Option StringPin) (quotPin : Option QuotPin) :
    ∀ f ∈ publishFacts i n type value kind primitive elim stringPin,
      f.holds (publish Γ i n type value kind primitive eager elim stringPin quotPin) := by
  intro f hf
  cases value <;> cases stringPin <;>
    simp [publishFacts, publish, Fact.holds] at hf ⊢ <;>
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [publish, Fact.holds]


/-! ## Family blocks: `withTypes` and `published` -/

def isRecursorPos : Position → Bool
  | .recursor _ => true
  | _ => false

/-- The facts `withTypes` puts at one entry's slot. -/
def entryFacts (roles : Roles) (b : Block) (e : Entry) : List Fact :=
  let i := e.constant.index
  let r := roles b e.position
  [.type i e.universes e.constant.type 0, .kind i e.kind, .slotType i e.constant.type,
    .elim i (isRecursorPos e.position), .natOp i ((r.map (·.natOpClass)).getD 0)] ++
    (if (r.map (·.natAddress)).getD false then [Fact.natAddr i] else []) ++
    ((r.bind (·.natCtorAddress)).map fun s => Fact.natCtor i s).toList ++
    ((r.bind (·.stringAddress)).map fun p => Fact.strAddr i p).toList ++
    (match e.position with | .former _ => [Fact.isInd i] | _ => [])

/-- The facts `published` puts for the members and constructors. -/
def blockFacts (b : Block) : List Fact :=
  b.members.flatMap fun m =>
    Fact.indData m.former.index b.numParams m.numIndices m.ctors.length b.recursive.toNat ::
      m.ctors.zipIdx.flatMap fun (d, j) =>
        [Fact.ctorOf d.index m.former.index j, Fact.ctorData d.index b.numParams d.numFields 0]

def familyFacts (roles : Roles) (b : Block) : List Fact :=
  b.entries.flatMap (entryFacts roles b) ++ blockFacts b

theorem find_of_nodup {α : Type} (idx : α → Nat) : ∀ {l : List α}, (l.map idx).Nodup →
    ∀ {e : α}, e ∈ l → l.find? (fun x => idx x == idx e) = some e
  | [], _, e, he => absurd he (by simp)
  | a :: l, nd, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · have hne : idx a ≠ idx e := fun h =>
        (List.nodup_cons.mp nd).1 (h ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
      simp [List.find?_cons, hne, find_of_nodup idx (List.nodup_cons.mp nd).2 he]

theorem withTypes_preserves (base : Context) (b : Block) (roles : Roles) (entries : List Entry) :
    Preserves base (withTypes base b roles entries) (b.entries.map (·.constant.index)) := by
  intro f hf h
  have hnone : b.entries.find? (fun e => e.constant.index == f.slot) = none := by
    simp only [List.find?_eq_none, beq_iff_eq]
    intro e he heq
    exact hf (List.mem_map.mpr ⟨e, he, heq⟩)
  cases f <;> simp only [Fact.slot] at hnone hf <;> simp [Fact.holds, withTypes, hnone, h] at h ⊢ <;>
    first | exact Or.inl h | exact h


theorem withTypes_new (base : Context) (b : Block) (roles : Roles) (entries : List Entry)
    (hnd : (b.entries.map (·.constant.index)).Nodup) {e : Entry} (he : e ∈ b.entries) (hee : e ∈ entries) :
    ∀ f ∈ entryFacts roles b e, f.holds (withTypes base b roles entries) := by
  intro f hf
  have hfind := find_of_nodup (fun x : Entry => x.constant.index) hnd he
  simp only [entryFacts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with ((((h | h | h | h | h) | h) | h) | h) | h
  · subst h; exact Or.inr ⟨e, hee, rfl, rfl, rfl⟩
  · subst h; simp [Fact.holds, withTypes, hfind]
  · subst h; simp [Fact.holds, withTypes, hfind]
  · subst h; cases hp : e.position <;> simp [Fact.holds, withTypes, hfind, hp, isRecursorPos]
  · subst h; simp [Fact.holds, withTypes, hfind]
  · split at h
    · rename_i hc
      simp only [List.mem_singleton] at h
      subst h
      simpa [Fact.holds, withTypes, hfind] using hc
    · simp at h
  · cases hb : (roles b e.position).bind (·.natCtorAddress) with
    | none => simp [hb] at h
    | some s =>
      simp only [hb, Option.map_some, Option.toList_some, List.mem_singleton] at h
      subst h
      simp [Fact.holds, withTypes, hfind, hb]
  · cases hb : (roles b e.position).bind (·.stringAddress) with
    | none => simp [hb] at h
    | some s =>
      simp only [hb, Option.map_some, Option.toList_some, List.mem_singleton] at h
      subst h
      simp [Fact.holds, withTypes, hfind, hb]
  · cases hp : e.position <;> simp [hp] at h <;> subst h <;> simp [Fact.holds, withTypes, hfind, hp]


theorem published_preserves (base : Context) (b : Block) (roles : Roles) :
    Preserves base (published roles base b) (b.entries.map (·.constant.index)) := by
  intro f hf h
  have hw := withTypes_preserves base b roles b.entries f hf h
  cases f <;> first | exact hw | exact Or.inl h

theorem published_mono (base : Context) (b : Block) (roles : Roles) :
    TypeMono base (published roles base b) := fun _ _ _ _ h => Or.inl h

theorem published_new (base : Context) (b : Block) (roles : Roles)
    (hnd : (b.entries.map (·.constant.index)).Nodup) :
    ∀ f ∈ familyFacts roles b, f.holds (published roles base b) := by
  intro f hf
  simp only [familyFacts, List.mem_append, List.mem_flatMap] at hf
  rcases hf with ⟨e, he, hf⟩ | hf
  · have hw := withTypes_new base b roles b.entries hnd he he f hf
    cases f <;> first | exact hw | exact Or.inl hw
  · simp only [blockFacts, List.mem_flatMap, List.mem_cons, List.mem_append] at hf
    obtain ⟨m, hm, hf⟩ := hf
    rcases hf with rfl | ⟨⟨d, j⟩, hdj, hf⟩
    · exact Or.inr ⟨m, hm, rfl, rfl, rfl, rfl, rfl⟩
    · have hj : m.ctors[j]? = some d := List.mem_zipIdx_iff_getElem?.mp hdj
      have hd : d ∈ m.ctors := List.mem_of_getElem? hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact Or.inr ⟨m, hm, d, hj, rfl, rfl⟩
      · exact Or.inr ⟨m, hm, d, hd, rfl, rfl, rfl⟩

theorem entries_typed (base : Context) (b : Block) (roles : Roles) {e : Entry} (he : e ∈ b.entries) :
    ∃ a t q, (published roles base b).1.constType e.constant.index a t q :=
  ⟨e.universes, e.constant.type, 0, Or.inr ⟨e, he, rfl, rfl, rfl⟩⟩


/-! ## The family step -/

theorem entryFacts_slot (roles : Roles) (b : Block) (e : Entry) :
    ∀ f ∈ entryFacts roles b e, f.slot = e.constant.index := by
  intro f hf
  simp only [entryFacts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with ((((h | h | h | h | h) | h) | h) | h) | h
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl
  · split at h
    · simp only [List.mem_singleton] at h; subst h; rfl
    · simp at h
  · cases hb : (roles b e.position).bind (·.natCtorAddress) with
    | none => simp [hb] at h
    | some s => simp only [hb, Option.map_some, Option.toList_some, List.mem_singleton] at h; subst h; rfl
  · cases hb : (roles b e.position).bind (·.stringAddress) with
    | none => simp [hb] at h
    | some s => simp only [hb, Option.map_some, Option.toList_some, List.mem_singleton] at h; subst h; rfl
  · cases hp : e.position <;> simp [hp] at h <;> subst h <;> rfl

theorem blockFacts_typed (b : Block) :
    ∀ f ∈ blockFacts b, ∃ e ∈ b.entries, e.constant.index = f.slot := by
  intro f hf
  simp only [blockFacts, List.mem_flatMap, List.mem_cons] at hf
  obtain ⟨m, hm, hf⟩ := hf
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  rcases hf with rfl | ⟨⟨d, j⟩, hdj, hf⟩
  · refine ⟨⟨m.former, .former i, b.numUniverses⟩, ?_, rfl⟩
    unfold Block.entries Block.formers
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl ⟨(m, i), List.mem_zipIdx_iff_getElem?.mpr hi, rfl⟩)
  · have hj : m.ctors[j]? = some d := List.mem_zipIdx_iff_getElem?.mp hdj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    refine ⟨⟨d.toConstant, .ctor i j, b.numUniverses⟩, ?_, ?_⟩
    · unfold Block.entries Block.constructors
      simp only [List.mem_append, List.mem_flatMap, List.mem_map]
      refine Or.inl (Or.inr ⟨(m, i), List.mem_zipIdx_iff_getElem?.mpr hi, (d, j), ?_, rfl⟩)
      exact List.mem_zipIdx_iff_getElem?.mpr hj
    · rcases hf with rfl | rfl <;> rfl

theorem fresh_published {base : Context} {b : Block} {roles : Roles} {i : Nat} (h : Fresh base i)
    (hn : i ∉ b.entries.map (·.constant.index)) : Fresh (published roles base b) i := by
  intro n t q hq
  rcases hq with hq | ⟨e, he, hi, -, -⟩
  · exact h n t q hq
  · exact hn (List.mem_map.mpr ⟨e, he, hi⟩)

theorem inv_family {before : Context} {F : List Fact} (h : Inv before F) (roles : Roles) (b : Block)
    (hnd : (b.entries.map (·.constant.index)).Nodup)
    (fresh : ∀ e ∈ b.entries, Fresh before e.constant.index) :
    Inv (published roles before b) (familyFacts roles b ++ F) := by
  refine inv_step h (S := b.entries.map (·.constant.index)) ?_ (published_preserves before b roles)
    (published_mono before b roles) (published_new before b roles hnd) ?_
  · intro i hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
    exact fresh e he
  · intro f hf
    simp only [familyFacts, List.mem_append, List.mem_flatMap] at hf
    rcases hf with ⟨e, he, hf⟩ | hf
    · have := entryFacts_slot roles b e f hf
      rw [this]
      exact entries_typed before b roles he
    · obtain ⟨e, he, hs⟩ := blockFacts_typed b f hf
      rw [← hs]
      exact entries_typed before b roles he


/-! ## The nested step -/

/-- The facts `auxTypes` puts at the auxiliary recursors' slots. -/
def auxFacts (p : PublicBlock) : List Fact :=
  p.auxiliary.flatMap fun a =>
    let i := a.constant.index
    [.type i (p.original.numUniverses + p.original.large.toNat) a.constant.type 0, .kind i .recursorSlot,
      .slotType i a.constant.type, .elim i true, .natOp i 0]

def nestedFacts (roles : Roles) (p : PublicBlock) : List Fact :=
  auxFacts p ++ familyFacts roles p.original

theorem auxTypes_preserves (p : PublicBlock) (Γ : Context) (typed : Bool) :
    Preserves Γ (p.auxTypes Γ typed) (p.auxiliary.map (·.constant.index)) := by
  intro f hf h
  have hnone : p.auxiliary.find? (fun r => r.constant.index == f.slot) = none := by
    simp only [List.find?_eq_none, beq_iff_eq]
    intro e he heq
    exact hf (List.mem_map.mpr ⟨e, he, heq⟩)
  cases f <;> simp only [Fact.slot] at hnone hf <;>
    simp [Fact.holds, PublicBlock.auxTypes, hnone, h] at h ⊢ <;>
    first | exact Or.inl h | exact h

theorem auxTypes_mono (p : PublicBlock) (Γ : Context) (typed : Bool) : TypeMono Γ (p.auxTypes Γ typed) :=
  fun _ _ _ _ h => Or.inl h

theorem auxTypes_new (p : PublicBlock) (Γ : Context)
    (hnd : (p.auxiliary.map (·.constant.index)).Nodup) :
    ∀ f ∈ auxFacts p, f.holds (p.auxTypes Γ true) := by
  intro f hf
  simp only [auxFacts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hf
  obtain ⟨a, ha, hf⟩ := hf
  have hfind := find_of_nodup (fun r : RecursorRecord => r.constant.index) hnd ha
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨rfl, a, ha, rfl, rfl, rfl⟩
  · simp [Fact.holds, PublicBlock.auxTypes, hfind]
  · simp [Fact.holds, PublicBlock.auxTypes, hfind]
  · simp [Fact.holds, PublicBlock.auxTypes, hfind]
  · simp [Fact.holds, PublicBlock.auxTypes, hfind]

theorem auxFacts_typed (p : PublicBlock) (Γ : Context) :
    ∀ f ∈ auxFacts p, ∃ a t q, (p.auxTypes Γ true).1.constType f.slot a t q := by
  intro f hf
  simp only [auxFacts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hf
  obtain ⟨a, ha, hf⟩ := hf
  have : f.slot = a.constant.index := by rcases hf with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [this]
  exact ⟨_, _, 0, Or.inr ⟨rfl, a, ha, rfl, rfl, rfl⟩⟩

theorem fresh_auxTypes {Γ : Context} (p : PublicBlock) {i : Nat} (h : Fresh Γ i)
    (hn : i ∉ p.auxiliary.map (·.constant.index)) : Fresh (p.auxTypes Γ true) i := by
  intro n t q hq
  rcases hq with hq | ⟨-, a, ha, hi, -, -⟩
  · exact h n t q hq
  · exact hn (List.mem_map.mpr ⟨a, ha, hi⟩)

theorem inv_recData {Γ : Context} {F : List Fact} (h : Inv Γ F) (r : Nat → Nat → Nat → Nat → Prop)
    (ri : Nat → Nat → Nat → Nat → Expr → Prop) :
    Inv ({ Γ.1 with recData := r }, { Γ.2 with recItem := ri }) F := by
  refine ⟨fun f hf => ?_, fun f hf => h.2 f hf⟩
  have := h.1 f hf
  cases f <;> exact this

theorem inv_nested {before : Context} {F : List Fact} (h : Inv before F) (roles : Roles) (p : PublicBlock)
    (hnd : ((p.original.entries.map (·.constant.index)) ++ (p.auxiliary.map (·.constant.index))).Nodup)
    (fresh : ∀ i ∈ (p.original.entries.map (·.constant.index)) ++ (p.auxiliary.map (·.constant.index)),
      Fresh before i) :
    Inv (p.published before roles) (nestedFacts roles p ++ F) := by
  have hnd' := List.nodup_append.mp hnd
  have h1 := inv_family h roles p.original hnd'.1 (fun e he => fresh _ (List.mem_append.mpr
    (Or.inl (List.mem_map.mpr ⟨e, he, rfl⟩))))
  have h2 := inv_step h1 (S := p.auxiliary.map (·.constant.index))
    (fun i hi => fresh_published (fresh i (List.mem_append.mpr (Or.inr hi)))
      (fun hio => hnd'.2.2 i hio i hi rfl))
    (auxTypes_preserves p _ true) (auxTypes_mono p _ true) (auxTypes_new p _ hnd'.2.1)
    (auxFacts_typed p _)
  have h3 := inv_recData h2 (fun i pre ni q => before.1.recData i pre ni q ∨
      ∃ r ∈ p.recursors, r.constant.index = i ∧ pre = p.recPrefix ∧ ni = r.numIndices)
    (fun i j nf k rhs => before.2.recItem i j nf k rhs ∨
      ∃ r ∈ p.recursors, ∃ item, r.rules[j]? = some item ∧
        r.constant.index = i ∧ nf = item.numFields ∧ k = item.ctor ∧ rhs = item.rhs)
  simpa [nestedFacts, PublicBlock.published, List.append_assoc] using h3


/-! ## Points and quotient parts -/

def pointFacts (d : Point) : List Fact :=
  publishFacts d.index d.universes d.type d.value.published? d.value.kind
    (((binaryNames.idxOf? d.name).map (· + 1)).getD 0) false
    (if d.name = ConLeche.stringOfListName then some StringPin.ofList
      else if d.name = ConLeche.charOfNatName then some StringPin.charOfNat else none)

def quotFacts (d : QuotientEntry) : List Fact :=
  let t := QuotientPackage.template d.eqIndex d.former d.ctor d.part
  match d.part with
  | .former => publishFacts d.index 1 t none .other 0 false none
  | .ctor => publishFacts d.index 1 t none .quotMkSlot 0 false none
  | .lift => publishFacts d.index 2 t none .quotLiftSlot 0 true none
  | .ind => publishFacts d.index 1 t none .quotIndSlot 0 true none

theorem publishFacts_slot (i n : Nat) (type : Expr) (value : Option Expr) (kind : SlotKind) (primitive : Nat)
    (elim : Bool) (stringPin : Option StringPin) : ∀ f ∈ publishFacts i n type value kind primitive elim stringPin,
      f.slot = i := by
  intro f hf
  cases value <;> cases stringPin <;> simp [publishFacts] at hf <;>
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem inv_publish {Γ : Context} {F : List Fact} (h : Inv Γ F) (i n : Nat) (type : Expr)
    (value : Option Expr) (kind : SlotKind) (primitive : Nat) (eager elim : Bool)
    (stringPin : Option StringPin) (quotPin : Option QuotPin) (fresh : Fresh Γ i) :
    Inv (publish Γ i n type value kind primitive eager elim stringPin quotPin)
      (publishFacts i n type value kind primitive elim stringPin ++ F) := by
  refine inv_step h (S := [i]) (fun j hj => by simp at hj; subst hj; exact fresh)
    (publish_preserves Γ i n type value kind primitive eager elim stringPin quotPin)
    (publish_mono Γ i n type value kind primitive eager elim stringPin quotPin)
    (publish_new Γ i n type value kind primitive eager elim stringPin quotPin) ?_
  intro f hf
  rw [publishFacts_slot i n type value kind primitive elim stringPin f hf]
  exact ⟨n, type, 0, Or.inr ⟨rfl, rfl, rfl⟩⟩

theorem inv_point {before : Context} {F : List Fact} (h : Inv before F) (d : Point)
    (fresh : Fresh before d.index) : Inv (publishPoint before d) (pointFacts d ++ F) :=
  inv_publish h _ _ _ _ _ _ _ _ _ _ fresh

theorem inv_quotient {before : Context} {F : List Fact} (h : Inv before F) (d : QuotientEntry)
    (fresh : Fresh before d.index) : Inv (publishQuotient before d) (quotFacts d ++ F) := by
  unfold publishQuotient quotFacts
  cases d.part <;> exact inv_publish h _ _ _ _ _ _ _ _ _ _ fresh


/-! ## The history -/

theorem familyStep_published {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block}
    {after : Context} (h : FamilyStep roles ann before b after) :
    after = published roles before b ∧ (b.entries.map (·.constant.index)).Nodup := by
  cases h <;> exact ⟨rfl, by assumption⟩

def declFacts (roles : Roles) : Declaration → List Fact
  | .point d => pointFacts d
  | .quotient d => quotFacts d
  | .family b => familyFacts roles b
  | .nested p => nestedFacts roles p

/-- **The facts a history publishes**, newest first. -/
def foldFacts : List Declaration → List Fact
  | [] => []
  | d :: prior => declFacts (Reserved.roles (canonical prior)) d ++ foldFacts prior

/-- Whether a declaration matches its reserved identity. -/
def matchedOf (prior : List PublicBlock) (h : Reserved.History) (d : Declaration) : Bool :=
  match d with
  | .point p => Reserved.pointMatchesWithAutoParam prior h p
  | .quotient _ => true
  | .family b => Reserved.blockMatches h b
  | .nested _ => false

/-- The canonical history as a table of data, newest first: each declaration's matched flag is decided
once and stored, so a lookup never re-runs a declaration's identity check (the closure `canonical`
builds re-decides it at every lookup, once per later declaration). -/
abbrev HistTab := List (Nat × Option ConLeche.Name)

def HistTab.hist (t : HistTab) : Reserved.History := fun i => (t.lookup i).getD none

def tabStep (prior : List PublicBlock) (t : HistTab) (d : Declaration) : HistTab :=
  let m := matchedOf prior t.hist d
  d.constants.map (fun c => (c.1, if m then some c.2 else none)) ++ t

theorem lookup_map_pair {α : Type} (cs : List (Nat × ConLeche.Name)) (f : ConLeche.Name → Option α) (i : Nat) :
    (cs.map fun c => (c.1, f c.2)).lookup i = (cs.lookup i).map f := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨k, n⟩ := c
    simp only [List.map_cons, List.lookup]
    cases h : (i == k) <;> simp [ih]

theorem lookup_append' {α : Type} (a b : List (Nat × α)) (i : Nat) :
    (a ++ b).lookup i = (a.lookup i).or (b.lookup i) := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    obtain ⟨k, n⟩ := c
    simp only [List.cons_append, List.lookup]
    cases h : (i == k) <;> simp [ih]

theorem tabStep_hist (prior : List PublicBlock) (t : HistTab) (d : Declaration) :
    (tabStep prior t d).hist = fun i => match d.constants.lookup i with
      | some n => if matchedOf prior t.hist d then some n else none
      | none => t.hist i := by
  funext i
  have hm := lookup_map_pair d.constants (fun n => if matchedOf prior t.hist d then some n else none) i
  unfold tabStep HistTab.hist
  rw [lookup_append']
  unfold HistTab.hist at hm
  rw [hm]
  cases d.constants.lookup i <;> simp [HistTab.hist]

theorem canonical_cons' (d : Declaration) (prior : List Declaration) :
    canonical (d :: prior) = fun i => match d.constants.lookup i with
      | some n => if matchedOf (nestedBlocks prior) (canonical prior) d then some n else none
      | none => canonical prior i := by
  funext i
  cases d <;> rfl

/-- `foldFacts` with the canonical history carried as a table, decided once per declaration; the third
component lists each declaration's identity-match flag, newest first. -/
def foldFactsTab : List Declaration → HistTab × List Fact × List Bool
  | [] => ([], [], [])
  | d :: prior =>
    let r := foldFactsTab prior
    let m := matchedOf (nestedBlocks prior) r.1.hist d
    (d.constants.map (fun c => (c.1, if m then some c.2 else none)) ++ r.1,
      declFacts (Reserved.roles r.1.hist) d ++ r.2.1, m :: r.2.2)

theorem foldFactsTab_eq : ∀ decls : List Declaration,
    (foldFactsTab decls).1.hist = canonical decls ∧ (foldFactsTab decls).2.1 = foldFacts decls
  | [] => ⟨rfl, rfl⟩
  | d :: prior => by
    obtain ⟨h1, h2⟩ := foldFactsTab_eq prior
    refine ⟨?_, ?_⟩
    · have := tabStep_hist (nestedBlocks prior) (foldFactsTab prior).1 d
      simp only [foldFactsTab]
      unfold tabStep at this
      rw [this, canonical_cons', h1]
    · simp only [foldFactsTab, foldFacts, h1, h2]

theorem inv_markPrivate {Γ : Context} {F : List Fact} (h : Inv Γ F) (hidden : List Nat) :
    Inv (markPrivate Γ hidden) F := by
  refine ⟨fun f hf => ?_, fun f hf => h.2 f hf⟩
  have := h.1 f hf
  cases f <;> exact this

/-- **Every context an admission history reaches satisfies the facts the history publishes.** -/
theorem admits_inv : ∀ {decls : List Declaration} {Γ : Context}, Admits decls Γ → Inv Γ (foldFacts decls)
  | _, _, .empty => ⟨fun f hf => by simp [foldFacts] at hf, fun f hf => by simp [foldFacts] at hf⟩
  | _, _, .point previous names step => by
    cases step with
    | admit fresh authentic closed u formation body prop =>
      exact inv_point (admits_inv previous) _ fresh
  | _, _, .quotient previous names step => by
    cases step with
    | admit fresh =>
      exact inv_quotient (admits_inv previous) _ fresh
  | _, _, .family previous fresh names authentic step => by
    obtain ⟨rfl, hnd⟩ := familyStep_published step
    exact inv_family (admits_inv previous) _ _ hnd fresh
  | _, _, @Admits.nested prior before after p src w previous names unprotected step => by
    have hpub := step.publication
    subst hpub
    have hnd : (p.original.entries.map (·.constant.index) ++ p.auxiliary.map (·.constant.index)).Nodup := by
      simpa only [PublicBlock.constants,List.map_append,List.map_map,Function.comp_def] using step.fresh.1
    exact inv_nested (admits_inv previous) _ p hnd (by
      intro i hi
      rcases List.mem_append.mp hi with orig | aux
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp orig
        exact (step.fresh.2 e.constant (List.mem_append_left _ (List.mem_map_of_mem he))).2
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp aux
        exact (step.fresh.2 a.constant (List.mem_append_right _ (List.mem_map_of_mem ha))).2)



/-! ## Absence of other rows: the published type relation is exact -/

/-- Every type of a reached context is a published type fact. -/
def TypeExact (Γ : Context) (F : List Fact) : Prop :=
  ∀ i a t q, Γ.1.constType i a t q → Fact.type i a t 0 ∈ F

theorem typeExact_mono {Γ : Context} {F G : List Fact} (h : TypeExact Γ F) (hs : ∀ f ∈ F, f ∈ G) :
    TypeExact Γ G := fun i a t q hq => hs _ (h i a t q hq)

/-- Each publication records both the type judgment and the slot column
read by subsequent rules, including for auxiliary recursors. -/
theorem admits_typeFields : ∀ {decls : List Declaration} {Γ : Context}, Admits decls Γ →
    ∀ i a t q, Γ.1.constType i a t q → ∀ f,
      f = Fact.type i a t 0 ∨ f = Fact.slotType i t → f ∈ foldFacts decls
  | _, _, .empty => fun i a t q h => h.elim
  | _, _, .point previous names step => by
    cases step with
    | admit fresh authentic closed u formation body prop =>
      intro i a t q h f field
      rcases h with h | ⟨rfl, rfl, rfl⟩
      · exact List.mem_append_right _ (admits_typeFields previous i a t q h f field)
      · refine List.mem_append_left _ ?_
        rcases field with rfl | rfl <;> simp [declFacts, pointFacts, publishFacts]
  | _, _, @Admits.quotient prior before after d previous names step => by
    cases step with
    | admit fresh inductiveType eqName eqTypeRead former ctor typeChecks liftCtor =>
      intro i a t q h f field
      cases hp : d.part <;> simp only [publishQuotient, hp, publish] at h <;>
        rcases h with h | ⟨rfl, rfl, rfl⟩ <;>
        first
        | exact List.mem_append_right _ (admits_typeFields previous i a t q h f field)
        | (refine List.mem_append_left _ ?_; rcases field with rfl | rfl <;> simp [declFacts, quotFacts, hp, publishFacts])
  | _, _, .family previous fresh names authentic step => by
    obtain ⟨rfl, hnd⟩ := familyStep_published step
    intro i a t q h f field
    rcases h with h | ⟨e, he, rfl, rfl, rfl⟩
    · exact List.mem_append_right _ (admits_typeFields previous i a t q h f field)
    · refine List.mem_append_left _ ?_
      simp only [declFacts, familyFacts, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨e, he, by rcases field with rfl | rfl <;> simp [entryFacts]⟩
  | _, _, @Admits.nested prior before after p src w previous names unprotected step => by
    have hpub := step.publication
    subst hpub
    intro i a t q h f field
    rcases h with (h | ⟨e, he, rfl, rfl, rfl⟩) | ⟨-, a', ha, rfl, rfl, rfl⟩
    · exact List.mem_append_right _ (admits_typeFields previous i a t q h f field)
    · refine List.mem_append_left _ ?_
      simp only [declFacts, nestedFacts, List.mem_append]
      refine Or.inr ?_
      simp only [familyFacts, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨e, he, by rcases field with rfl | rfl <;> simp [entryFacts]⟩
    · refine List.mem_append_left _ ?_
      simp only [declFacts, nestedFacts, auxFacts, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨a', ha, by rcases field with rfl | rfl <;> simp⟩

theorem admits_typeExact {decls : List Declaration} {Γ : Context} (run : Admits decls Γ) :
    TypeExact Γ (foldFacts decls) :=
  fun i a t q h => admits_typeFields run i a t q h _ (.inl rfl)

/-- Reading a published type through its slot returns exactly that type. -/
theorem admits_slotType {decls : List Declaration} {Γ : Context} (run : Admits decls Γ)
    (i a : Nat) (t : Expr) (q : Nat) (h : Γ.1.constType i a t q) : Γ.1.slotType i = t :=
  (admits_inv run).1 _ (admits_typeFields run i a t q h _ (.inr rfl))

open VLean.FamilySoundness.NestedPublicSourceCertificate in
theorem fresh_of_admits {decls : List Declaration} {Γ : Context} (h : Admits decls Γ) {i : Nat}
    (hi : typeFreeB (foldFacts decls) i = true) : ∀ u t q, ¬ Γ.1.constType i u t q :=
  fun u t q hq => typeFreeB_sound hi u t 0 (admits_typeExact h i u t q hq)

open VLean.FamilySoundness.NestedPublicSourceCertificate in
/-- **Freshness of a public block's slots over an admission history.** The type relation is exact, so
absence from the published type facts gives `¬ constType`. The private marking is the one part the
public history does not determine: the hidden slots of prior nested steps live in their certificates,
so `slotPrivate = false` at the block's slots stays the explicit premise `hpriv`. -/
theorem blockFresh_of_admits {decls : List Declaration} {Γ : Context} (h : Admits decls Γ)
    {p : PublicBlock} (hb : blockFreeB (foldFacts decls) p = true)
    (hpriv : ∀ c ∈ p.constants, Γ.1.slotPrivate c.index = false) :
    ∀ c ∈ p.constants, Γ.1.slotPrivate c.index = false ∧ ∀ u t q, ¬ Γ.1.constType c.index u t q :=
  fun c hc => ⟨hpriv c hc, fresh_of_admits h (List.all_eq_true.mp hb c hc)⟩

open VLean.FamilySoundness.NestedPublicSourceCertificate in
/-- **A constructor-data lookup over an admission history** (positive only). -/
theorem ctorData_of_admits {decls : List Declaration} {Γ : Context} (h : Admits decls Γ) {i np nf : Nat}
    (hc : hasCtorData (foldFacts decls) i np nf = true) : ∃ q, Γ.2.ctorData i np nf q :=
  hasCtorData_sound (admits_inv h).1 hc

open VLean.Core.Families.Nested.PublicCheck (SourceEntry Sources)
open VLean.FamilySoundness.NestedPublicSourceCertificate in
/-- **The sources, unconditionally over an admission history.** The entries are valid against the facts
the history publishes and the groups the history's own `sourceGroups` returns. -/
def sourcesOfAdmits {decls : List Declaration} {Γ : Context} (h : Admits decls Γ)
    {entries : List SourceEntry} (hs : sourcesB (foldFacts decls) (sourceGroups decls) entries = true) :
    Sources Γ (sourceGroups decls) :=
  sourcesOf (admits_inv h).1 hs

open VLean.FamilySoundness.NestedPublicSourceCertificate in
theorem natEntry_of_admits {decls : List Declaration} {Γ : Context} (h : Admits decls Γ) {slot : Nat}
    (hs : natEntryB (foldFacts decls) slot = true) :
    ∃ x : VLean.FamilySoundness.NestedViewCertificate.NatEntry Γ.1, x.slot = slot :=
  natEntry_of_B (admits_inv h).1 hs

open VLean.FamilySoundness.NestedPublicSourceCertificate in
theorem stringEntry_of_admits {decls : List Declaration} {Γ : Context} (h : Admits decls Γ) {slot : Nat}
    (hs : stringEntryB (foldFacts decls) slot = true) :
    ∃ x : VLean.FamilySoundness.NestedViewCertificate.StringEntry Γ.1, x.slot = slot :=
  stringEntry_of_B (admits_inv h).1 hs

end VLean.FamilySoundness.NestedPublicContextFold
