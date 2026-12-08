import Proof.TermAdmission.HistoryModel
import Proof.TermAdmission.ReservedTelescope

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families CoreSoundness
open ConLeche.Model ConLeche.Sem

def positionalNames (n : Names) : Names :=
  { n with levelParam := ConLeche.Name.num .anonymous }

def identityView (n : Names) (b : Block) :=
  let decl (c : Constant) := (n.constant c.index, term (positionalNames n) id c.type)
  (b.numUniverses, b.numParams, b.members.map fun m =>
    (decl m.former, m.ctors.map (fun c => decl c.toConstant)))

def recursorView (n : Names) (b : Block) :=
  let tr := term (positionalNames n) id
  (b.large, b.members.map fun m =>
    (n.constant m.recursor.index, m.numIndices, m.isK, tr m.recursor.type,
      m.ctors.map fun c => (n.constant c.index, c.numFields, tr c.rhs)))

/-- The comparison does not fix allocation indices or level parameter names.
The classifier must strip exactly the same wrappers in the common naming. -/
def ReservedFamilyDeterminism : Prop :=
  ∀ {roles roles' : Roles} {ann ann' : Nat → Option Nat} {Γ Γ' Δ Δ' : Context}
      {b b' : Block} {n n' : Names},
    FamilyStep roles ann Γ b Δ → FamilyStep roles' ann' Γ' b' Δ' →
    (∀ m ∈ b.members, FormerSpine m.former.type) →
    (∀ m ∈ b'.members, FormerSpine m.former.type) →
    Function.Injective n.constant → Function.Injective n'.constant →
    (∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name) →
    (∀ e ∈ b'.entries, n'.constant e.constant.index = e.constant.name) →
    identityView n b = identityView n' b' →
    (∀ i j, n.constant i = n'.constant j → ann i = ann' j) →
    recursorView n b = recursorView n' b'

/-- The matching identity supplies the equal input to the syntactic opening
calculation. This leaves aligning the stripped variables, not a second
normalisation proof for the raw former. -/
theorem alignedReservedFormer {Γ Δ : Context} {ann ann' : Nat → Option Nat} {p q : Nat}
    {b b' : Block} {m m' : Member} {z z' : Expr} {xs ys ds es : List Expr}
    (n n' : Names) (r r' : Nat → Nat) (i : Nat)
    (member : b.members[i]? = some m) (member' : b'.members[i]? = some m')
    (identity : identityView n b = identityView n' b')
    (ht : FormerSpine m.former.type) (ht' : FormerSpine m'.former.type)
    (closed : m.former.type.fvb = 0) (closed' : m'.former.type.fvb = 0)
    (left : Opens ann Γ false p m.former.type xs ds z)
    (right : Opens ann' Δ false q m'.former.type ys es z')
    (args : xs.map (term (positionalNames n) r) = ys.map (term (positionalNames n') r')) :
    term (positionalNames n) r z = term (positionalNames n') r' z' ∧
      ds.map (term (positionalNames n) r) = es.map (term (positionalNames n') r') := by
  have same := congrArg (fun v => v.2.2[i]?) identity
  simp only [identityView, List.getElem?_map, member, member', Option.map_some, Option.some.injEq] at same
  have ty := congrArg (fun v => v.1.2) same
  have noIndex (ns : Names) (idx : Nat → Nat) (t : Expr) (h : t.fvb = 0) :
      term ns idx t = term ns id t := by
    induction t <;> simp_all [Expr.fvb,term]
  exact alignedFormerOpenings _ _ r r' ht ht' left right
    ((noIndex _ _ _ closed).trans (ty.trans (noIndex _ _ _ closed').symm)) args

private theorem lookupDeclared {l : List (Nat × ConLeche.Name)} {i k}
    (nd : (l.map Prod.fst).Nodup) (mem : (i,k) ∈ l) : l.lookup i = some k := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    obtain ⟨index,name⟩ := p
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with eq | earlier
    · cases eq
      exact List.lookup_cons_self
    · have off : i ≠ index := by
        intro same
        exact nd.1 (same ▸ List.mem_map_of_mem (f := Prod.fst) earlier)
      have ne : (i == index) = false := Bool.eq_false_iff.mpr (fun h => off (beq_iff_eq.mp h))
      simpa only [List.lookup_cons,ne] using ih nd.2 earlier

/-- If the auxiliary model has the records of an authenticated block,
the common history naming keeps every member's name, including the
former and recursor names that do not themselves carry a reserved role. -/
theorem reservedFamilyNames {xs prior final Γ Δ b}
    (history : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (base : ConLeche.Env)
    (present : ∀ e ∈ b.entries, (base.find? e.constant.name).isSome = true) :
    ∀ e ∈ b.entries, (historyNames xs (base.consts.map (·.name))).constant e.constant.index = e.constant.name := by
  have distinct : (b.entries.map (·.constant.index)).Nodup := by cases step <;> assumption
  have keys : ((Declaration.family b).constants.map Prod.fst).Nodup := by
    simpa [Declaration.constants,List.map_map,Function.comp_def] using distinct
  intro e mem
  have found := lookupDeclared keys (List.mem_map_of_mem
    (f := fun x : Entry => (x.constant.index,x.constant.name)) mem)
  have here : canonical (.family b :: prior) e.constant.index = some e.constant.name := by
    simp only [canonical,found,matched,ite_true]
  exact historyNamesAtStored history suffix base here (present e mem)

/-- A replay of the family installer, using the actual source indices.
The replay may install into a different environment, but must keep all
previous typed lookups and all of the new records must already be present
in the real environment. The equality is of full installed records:
in particular it includes the recursor's computed firing comparands. -/
structure FamilyReplay (Γ Δ : Context) (b : Block) (n : Names) (actual : ConLeche.Env) where
  replay : ConLeche.Env
  agreements : CoreSoundness.Agreements Δ.1 Δ.2 n replay
  stores : StoresFamily n replay b
  old : ∀ i, HasType Γ i →
    actual.find? (n.constant i) = replay.find? (n.constant i) ∧
    actual.findTable? (n.constant i) = replay.findTable? (n.constant i)
  pins : ∀ e ∈ b.entries, let k := n.constant e.constant.index
    actual.find? k = replay.find? k ∧ actual.findTable? k = replay.findTable? k

/-- The basis compatibility input: after comparing identity and recursor
data, a certified replay provides the same installed records and projection
tables as the pinned environment. In particular, syntax alone is not being
used as a certificate of the computed firing comparands. -/
abbrev ReservedFamilyReplay (Γ Δ : Context) (b : Block) (n : Names) (E : ConLeche.Env)
    (b' : Block) (n' : Names) : Prop :=
  identityView n b = identityView n' b' → recursorView n b = recursorView n' b' →
  StoresFamily n' E b' → Nonempty (FamilyReplay Γ Δ b n E)

theorem HistoryModel.reuseFamilyExtension {V : Type _} [ConLeche.SetTheory V]
    {xs Γ Δ b n a auxiliary}
    (s : HistoryModel V xs Γ n a auxiliary) (history : Admits xs Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (names : NewNames xs (.family b))
    (auth : ∀ e ∈ b.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches (canonical xs) b = true)
    (step : FamilyStep (Reserved.roles (canonical xs)) (Reserved.annotations (canonical xs)) Γ b Δ)
    (replay : FamilyReplay Γ Δ b n s.env) (pinned : PinnedNames (.family b :: xs) n) :
    Nonempty (s.Extension (.family b :: xs) Δ) := by
  have reached := Admits.family history fresh names auth step
  have matchLookup (i : Nat) (h : HasType Δ i) :
      s.env.find? (n.constant i) = replay.replay.find? (n.constant i) ∧
      s.env.findTable? (n.constant i) = replay.replay.findTable? (n.constant i) := by
    obtain ⟨u,t,q,hit⟩ := h
    rw [familyResult step] at hit
    rcases hit with old | ⟨e,mem,eq,_,_⟩
    · exact replay.old i ⟨u,t,q,old⟩
    · exact eq ▸ replay.pins e mem
  have ag := preserveAgreements replay.agreements (owned reached).1
    (fun i hit => (matchLookup i hit).1) (fun i hit => (matchLookup i hit).2)
  have family : StoresFamily n s.env b := by
    intro e mem
    rw [(replay.pins e mem).1]
    exact replay.stores e mem
  have unpublished (i : Nat) (vacant : Fresh Δ i) : Fresh Γ i ∧ s.env.find? (n.constant i) = s.env.find? (n.constant i) := by
    refine ⟨?_,rfl⟩
    intro u t q ht
    rw [familyResult step] at vacant
    exact vacant u t q (.inl ht)
  obtain ⟨ex,_,_⟩ := s.familyExtension s.model (fun _ _ h => h) (fun _ _ => rfl) (fun _ _ => rfl)
    s.cover ag family unpublished pinned
  exact ⟨ex⟩

theorem HistoryModel.reuseFamily {V : Type _} [ConLeche.SetTheory V]
    {xs Γ Δ b n a auxiliary}
    (s : HistoryModel V xs Γ n a auxiliary) (history : Admits xs Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (names : NewNames xs (.family b))
    (auth : ∀ e ∈ b.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches (canonical xs) b = true)
    (step : FamilyStep (Reserved.roles (canonical xs)) (Reserved.annotations (canonical xs)) Γ b Δ)
    (replay : FamilyReplay Γ Δ b n s.env) (pinned : PinnedNames (.family b :: xs) n) :
    Nonempty (HistoryModel V (.family b :: xs) Δ n a auxiliary) :=
  HistoryModel.Extension.nonemptyAfter (s.reuseFamilyExtension history fresh names auth step replay pinned)

/-- Reuse does not change the current interpretation or its fixed-point
coverage. The only open comparisons are the deterministic recursor and the
generic installer's compatibility with the pinned records. -/
theorem reuseAlignedReservedFamily {V : Type _} [ConLeche.SetTheory V]
    {xs Γ Δ b n a auxiliary roles' ann' Γ' Δ' b' n'}
    (s : HistoryModel V xs Γ n a auxiliary) (history : Admits xs Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (names : NewNames xs (.family b))
    (auth : ∀ e ∈ b.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches (canonical xs) b = true)
    (step : FamilyStep (Reserved.roles (canonical xs)) (Reserved.annotations (canonical xs)) Γ b Δ)
    (refStep : FamilyStep roles' ann' Γ' b' Δ')
    (spines : ∀ m ∈ b.members, FormerSpine m.former.type)
    (refSpines : ∀ m ∈ b'.members, FormerSpine m.former.type)
    (refInj : Function.Injective n'.constant)
    (actualNames : ∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name)
    (referenceNames : ∀ e ∈ b'.entries, n'.constant e.constant.index = e.constant.name)
    (identity : identityView n b = identityView n' b')
    (ann : ∀ i j, n.constant i = n'.constant j → Reserved.annotations (canonical xs) i = ann' j)
    (determinism : ReservedFamilyDeterminism)
    (basis : ReservedFamilyReplay Γ Δ b n s.env b' n')
    (stored : StoresFamily n' s.env b') (pinned : PinnedNames (.family b :: xs) n) :
    Nonempty (HistoryModel V (.family b :: xs) Δ n a auxiliary) := by
  have inj : Function.Injective n.constant := fun _ _ => s.interprets.2.1 _ _
  have recursion := determinism step refStep spines refSpines inj refInj actualNames referenceNames identity ann
  obtain ⟨replay⟩ := basis identity recursion stored
  exact s.reuseFamily history fresh names auth step replay pinned

end VLean.TermAdmission
