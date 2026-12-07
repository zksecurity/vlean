import Spec.Rules.Families.Nested

/-!
Readback of `Certificate.compiled`. For the final auxiliary list `aux` of a nested certificate,

* every auxiliary at absolute index `k` has an `Origin`: the `Expand.discover` step that created
  it, with the whole `CopyGroup` it was created in, its position in that group, the discovery
  site, the recipe and key shape, and the freshness of its key against every earlier auxiliary;
* every auxiliary at index `k` has a `Visit`: the `ScanCopies.next` step at index `k`, with the
  list seen by the visit, the list it leaves, the `ScanConstructors` evidence, and the rest of
  the scan; both lists are prefixes of `aux`, so what the visit saw is never changed.

The proofs go through `Grows`: a scan stage only appends, and everything appended by a stage
has an origin in the stage's output list.
-/

set_option autoImplicit false
namespace VLean.Core.Families.Nested

/-- The auxiliary `a` sits at position `j` of the copies `copies` made together, after the
auxiliaries `pre`; the copy at position `i₀` was the one the discovery asked for. -/
def Provenance (c : Compiler) (pre copies : List Auxiliary) (j : Nat) (a : Auxiliary) : Prop :=
  ∃ (group : SourceGroup) (levels : List Level) (args params : List Expr) (s member : SourceMember)
    (i₀ : Nat) (e recipe : Expr) (tail : List Expr),
    CopyGroup c group levels args params copies ∧
    group.members[j]? = some s ∧ copies[j]? = some a ∧
    group.members[i₀]? = some member ∧
    (∃ a₀, copies[i₀]? = some a₀ ∧ (∀ x ∈ pre, x.key ≠ a₀.key) ∧ LamTail recipe params.length a₀.key) ∧
    Site c e member.former.index levels args tail ∧
    CloseLam Abs (apps (.const member.former.index levels) args) params recipe

/-- `a` is at index `k` of `L`, created by a discovery whose output list was `pre ++ copies`. -/
def Origin (c : Compiler) (L : List Auxiliary) (k : Nat) (a : Auxiliary) : Prop :=
  ∃ (pre copies post : List Auxiliary) (j : Nat), L = pre ++ copies ++ post ∧ pre.length + j = k ∧
    Provenance c pre copies j a

theorem prefix_getElem? {α : Type} {l₁ l₂ : List α} (p : l₁ <+: l₂) {k : Nat} {a : α}
    (h : l₁[k]? = some a) : l₂[k]? = some a := by
  obtain ⟨t,rfl⟩ := p
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

theorem Origin.extend {c : Compiler} {L L' : List Auxiliary} {k : Nat} {a : Auxiliary}
    (h : Origin c L k a) (p : L <+: L') : Origin c L' k a := by
  obtain ⟨pre,copies,post,j,rfl,hk,prov⟩ := h
  obtain ⟨t,rfl⟩ := p
  exact ⟨pre,copies,post ++ t,j,by simp,hk,prov⟩

/-- Every auxiliary at index `k` of `s₁` was already at `k` in `s₀` or has an origin in `s₁`. -/
def Grows (c : Compiler) (s₀ s₁ : List Auxiliary) : Prop :=
  ∀ (k : Nat) (a : Auxiliary), s₁[k]? = some a → s₀[k]? = some a ∨ Origin c s₁ k a

theorem Grows.refl (c : Compiler) (s : List Auxiliary) : Grows c s s := fun _ _ h => .inl h

theorem Grows.trans {c : Compiler} {s₀ s₁ s₂ : List Auxiliary} (h₁ : Grows c s₀ s₁)
    (h₂ : Grows c s₁ s₂) (p : s₁ <+: s₂) : Grows c s₀ s₂ := by
  intro k a h
  rcases h₂ k a h with seen | origin
  · rcases h₁ k a seen with old | made
    · exact .inl old
    · exact .inr (made.extend p)
  · exact .inr origin

/-! ## Prefix preservation and growth of each scan -/

theorem Expand.prefix_grows {c : Compiler} {params : List Expr} {s : List Auxiliary} {e e' : Expr}
    {o : List Auxiliary} (h : Expand c params s e e' o) : s <+: o ∧ Grows c s o := by
  induction h with
  | leaf _ _ _ => exact ⟨List.prefix_refl _,Grows.refl _ _⟩
  | constant _ _ _ => exact ⟨List.prefix_refl _,Grows.refl _ _⟩
  | reuse _ _ _ _ _ _ _ _ _ _ _ _ => exact ⟨List.prefix_refl _,Grows.refl _ _⟩
  | app s₀ s₁ s₂ a b a' b' miss first second ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1,ih₁.2.trans ih₂.2 ih₂.1⟩
  | lam s₀ s₁ s₂ a b a' b' first second ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1,ih₁.2.trans ih₂.2 ih₂.1⟩
  | pi s₀ s₁ s₂ a b a' b' first second ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1,ih₁.2.trans ih₂.2 ih₂.1⟩
  | letE s₀ s₁ s₂ s₃ t v b t' v' b' first second third ih₁ ih₂ ih₃ =>
    exact ⟨ih₁.1.trans (ih₂.1.trans ih₃.1),
      (ih₁.2.trans ih₂.2 ih₂.1).trans ih₃.2 ih₃.1⟩
  | proj s₀ s₁ owner j t t' target ih => exact ih
  | discover seen copies e recipe key slot i us args tail group member a site abstracted keyShape fresh
      copied sourceAt sourceSlot copyAt copyKey =>
    subst sourceSlot copyKey
    refine ⟨List.prefix_append _ _,?_⟩
    intro k a' h
    by_cases lt : k < seen.length
    · left
      rwa [List.getElem?_append_left lt] at h
    · right
      have ge : seen.length ≤ k := Nat.le_of_not_lt lt
      rw [List.getElem?_append_right ge] at h
      have jIn : k - seen.length < group.members.length := by
        rw [← copied.count]; exact (List.getElem?_eq_some_iff.mp h).1
      obtain ⟨s,hs⟩ : ∃ s, group.members[k - seen.length]? = some s :=
        ⟨_,List.getElem?_eq_getElem jIn⟩
      exact ⟨seen,copies,[],k - seen.length,by simp,by omega,
        group,us,args,params,s,member,i,e,recipe,tail,copied,hs,h,sourceAt,
        ⟨a,copyAt,fresh,keyShape⟩,site,abstracted⟩

theorem ScanConstructors.prefix_grows {c : Compiler} {original : Bool} {raws : List Expr}
    {ctors : List Constructor} {s o : List Auxiliary} (h : ScanConstructors c original raws ctors s o) :
    s <+: o ∧ Grows c s o := by
  induction h with
  | nil _ => exact ⟨List.prefix_refl _,Grows.refl _ _⟩
  | cons raw opened rewritten ctor raws ctors params seen found done count order openRaw publicSyntax
      uniform expansion closeShadow rest ih =>
    have e := expansion.prefix_grows
    exact ⟨e.1.trans ih.1,e.2.trans ih.2 ih.1⟩

theorem ScanOriginals.prefix_grows {c : Compiler} {ms ss : List Member} {s o : List Auxiliary}
    (h : ScanOriginals c ms ss s o) : s <+: o ∧ Grows c s o := by
  induction h with
  | nil _ => exact ⟨List.prefix_refl _,Grows.refl _ _⟩
  | cons m s' ms ss seen found done former ctors rest ih =>
    have e := ctors.prefix_grows
    exact ⟨e.1.trans ih.1,e.2.trans ih.2 ih.1⟩

theorem ScanCopies.prefix_grows {c : Compiler} {i : Nat} {s o : List Auxiliary}
    (h : ScanCopies c i s o) : s <+: o ∧ Grows c s o := by
  induction h with
  | done _ => exact ⟨List.prefix_refl _,Grows.refl _ _⟩
  | next i a seen found done selected specialized ctors rest ih =>
    have e := ctors.prefix_grows
    exact ⟨e.1.trans ih.1,e.2.trans ih.2 ih.1⟩

/-! ## Visits -/

/-- The data a copy visit reads: the closed recipe at specialization levels, arguments and
parameters, and a `Specialize` of each source constructor type to the raw constructor. -/
def Specialized (a : Auxiliary) : Prop :=
  ∃ (levels : List Level) (args params : List Expr),
    CloseLam Abs (apps (.const a.source.former.index levels) args) params a.recipe ∧
    LocalsAfter params 0 ∧
    ∀ (j : Nat) old raw, a.source.ctors[j]? = some old → a.rawCtors[j]? = some raw →
      Specialize old.type levels args params raw

/-- The visit of the auxiliary at index `k` of `done`: the list it saw and the one it left are
prefixes of `done`, and the scan resumes at `k + 1` from the list it left. -/
def Visit (c : Compiler) (done : List Auxiliary) (k : Nat) (a : Auxiliary) : Prop :=
  ∃ seen found : List Auxiliary, seen <+: done ∧ found <+: done ∧ seen[k]? = some a ∧
    Specialized a ∧ ScanConstructors c false a.rawCtors a.shadow.ctors seen found ∧
    ScanCopies c (k + 1) found done

theorem ScanCopies.visit {c : Compiler} {i : Nat} {s o : List Auxiliary} (h : ScanCopies c i s o) :
    ∀ k, i ≤ k → k < o.length → ∃ a, o[k]? = some a ∧ Visit c o k a := by
  induction h with
  | done seen =>
    intro k hk hlt
    omega
  | next i a seen found done selected specialized ctors rest ih =>
    intro k hk hlt
    by_cases same : k = i
    · subst same
      have fin := rest.prefix_grows
      have pre : seen <+: done := ctors.prefix_grows.1.trans fin.1
      exact ⟨a,prefix_getElem? pre selected,seen,found,pre,fin.1,selected,specialized,ctors,rest⟩
    · exact ih k (by omega) hlt


theorem ScanConstructors.length_eq {c : Compiler} {original : Bool} {raws : List Expr}
    {ctors : List Constructor} {s o : List Auxiliary} (h : ScanConstructors c original raws ctors s o) :
    raws.length = ctors.length := by
  induction h with
  | nil _ => rfl
  | cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => simp [ih]

/-! ## The original shadows -/

theorem ScanOriginals.length_eq {c : Compiler} {ms ss : List Member} {s o : List Auxiliary}
    (h : ScanOriginals c ms ss s o) : ms.length = ss.length := by
  induction h with
  | nil _ => rfl
  | cons _ _ _ _ _ _ _ _ _ _ ih => simp [ih]

/-- Each original member is paired with the shadow at its position: the same former type, and
its constructors scanned against the shadow's. -/
theorem ScanOriginals.pairs {c : Compiler} {ms ss : List Member} {s o : List Auxiliary}
    (h : ScanOriginals c ms ss s o) :
    ∀ (i : Nat) (m t : Member), ms[i]? = some m → ss[i]? = some t →
      m.former.type = t.former.type ∧ m.ctors.length = t.ctors.length ∧
      ∃ seen found, seen <+: o ∧ ScanConstructors c true (m.ctors.map (·.type)) t.ctors seen found := by
  induction h with
  | nil _ => intro i m t hm; simp at hm
  | cons m' t' ms' ss' seen found done former ctors rest ih =>
    intro i m t hm ht
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hm
      obtain rfl := Option.some.inj ht
      have n := ctors.length_eq
      simp only [List.length_map] at n
      exact ⟨former,n,seen,found,ctors.prefix_grows.1.trans rest.prefix_grows.1,ctors⟩
    | succ i =>
      obtain ⟨a,b,seen',found',ps,sc⟩ := ih i m t hm ht
      exact ⟨a,b,seen',found',ps,sc⟩

/-! ## The compiled scan of a certificate -/

/-- The shape of `Certificate.compiled`. -/
def Compiled (c : Compiler) (aux : List Auxiliary) : Prop :=
  ∃ seen, ScanOriginals c c.publicBlock.members c.originalShadows [] seen ∧ ScanCopies c 0 seen aux

/-- Every final auxiliary has the origin and the visit at its absolute index. Its origin is
a `CopyGroup` in the final list, and the lists seen and left by its visit are prefixes of it. -/
theorem Compiled.auxiliary {c : Compiler} {aux : List Auxiliary} (h : Compiled c aux)
    (k : Nat) (a : Auxiliary) (at_ : aux[k]? = some a) : Origin c aux k a ∧ Visit c aux k a := by
  obtain ⟨seen,orig,copies⟩ := h
  have o := orig.prefix_grows
  have g := copies.prefix_grows
  have grows : Grows c [] aux := o.2.trans g.2 g.1
  refine ⟨(grows k a at_).resolve_left (by simp),?_⟩
  obtain ⟨a',ha',visit⟩ := copies.visit k (Nat.zero_le _) (List.getElem?_eq_some_iff.mp at_).1
  obtain rfl := Option.some.inj (ha'.symm.trans at_)
  exact visit

theorem Compiled.origin {c : Compiler} {aux : List Auxiliary} (h : Compiled c aux)
    {k : Nat} {a : Auxiliary} (at_ : aux[k]? = some a) : Origin c aux k a :=
  (h.auxiliary k a at_).1

theorem Compiled.visit {c : Compiler} {aux : List Auxiliary} (h : Compiled c aux)
    {k : Nat} {a : Auxiliary} (at_ : aux[k]? = some a) : Visit c aux k a :=
  (h.auxiliary k a at_).2

/-- The copy group an auxiliary was made in, read out of its origin: the group lies in the
earlier sources and is available, and the auxiliary is the copy of its own group member. -/
theorem Origin.copyGroup {c : Compiler} {L : List Auxiliary} {k : Nat} {a : Auxiliary}
    (h : Origin c L k a) :
    ∃ (group : SourceGroup) (levels : List Level) (args params : List Expr)
      (copies pre post : List Auxiliary) (j : Nat) (s : SourceMember),
      L = pre ++ copies ++ post ∧ pre.length + j = k ∧
      group ∈ c.sources ∧ SourceAvailable c.before group ∧
      levels.length = group.numUniverses ∧ args.length = group.numParams ∧
      LocalsAfter params 0 ∧ copies.length = group.members.length ∧
      group.members[j]? = some s ∧ copies[j]? = some a ∧ CopyOne c s levels args params a := by
  obtain ⟨pre,copies,post,j,eq,hk,group,levels,args,params,s,member,i₀,e,recipe,tail,copied,hs,hc,_⟩ := h
  exact ⟨group,levels,args,params,copies,pre,post,j,s,eq,hk,copied.prior,copied.available,
    copied.arities.1,copied.arities.2,copied.locals,copied.count,hs,hc,copied.members j s a hs hc⟩

/-- The discovery that made the auxiliary: its site, the closed recipe and key shape of the
requested copy, and the freshness of that copy's key against every earlier auxiliary. -/
theorem Origin.discovery {c : Compiler} {L : List Auxiliary} {k : Nat} {a : Auxiliary}
    (h : Origin c L k a) :
    ∃ (group : SourceGroup) (levels : List Level) (args params : List Expr)
      (copies pre post : List Auxiliary) (j i₀ : Nat) (member : SourceMember) (a₀ : Auxiliary)
      (e recipe : Expr) (tail : List Expr),
      L = pre ++ copies ++ post ∧ pre.length + j = k ∧
      CopyGroup c group levels args params copies ∧
      group.members[i₀]? = some member ∧ copies[i₀]? = some a₀ ∧
      (∀ x ∈ pre, x.key ≠ a₀.key) ∧ LamTail recipe params.length a₀.key ∧
      Site c e member.former.index levels args tail ∧
      CloseLam Abs (apps (.const member.former.index levels) args) params recipe := by
  obtain ⟨pre,copies,post,j,eq,hk,group,levels,args,params,s,member,i₀,e,recipe,tail,copied,_,_,hm,⟨a₀,ha₀,fresh,keyShape⟩,site,abstracted⟩ := h
  exact ⟨group,levels,args,params,copies,pre,post,j,i₀,member,a₀,e,recipe,tail,eq,hk,copied,hm,ha₀,
    fresh,keyShape,site,abstracted⟩

/-- A visit's list contains the auxiliaries it saw, unchanged in the final list. -/
theorem Visit.seen {c : Compiler} {done : List Auxiliary} {k : Nat} {a : Auxiliary}
    (h : Visit c done k a) :
    ∃ seen found : List Auxiliary, seen <+: done ∧ found <+: done ∧ seen <+: found ∧ k < seen.length ∧
      seen[k]? = some a ∧ a.rawCtors.length = a.shadow.ctors.length := by
  obtain ⟨seen,found,ps,pf,hk,_,ctors,_⟩ := h
  exact ⟨seen,found,ps,pf,ctors.prefix_grows.1,(List.getElem?_eq_some_iff.mp hk).1,hk,ctors.length_eq⟩

theorem Certificate.compiledAuxiliary {roles : Roles} {ann : Nat → Option Nat} {c : Compiler}
    {p : PublicBlock} {shadow : Block} {layout : MutualLayout} {aux : List Auxiliary} {after : Context}
    (cert : Certificate roles ann c p shadow layout aux after)
    (k : Nat) (a : Auxiliary) (at_ : aux[k]? = some a) : Origin c aux k a ∧ Visit c aux k a :=
  Compiled.auxiliary cert.compiled k a at_

end VLean.Core.Families.Nested
