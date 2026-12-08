import Proof.Families.NestedCheckedInstall

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicLookups
open Core Core.Families Core.Families.Nested CoreSoundness
open VLean.TermAdmission (StoredNested)

theorem published_constType (p : PublicBlock) (before : Context) (roles : Roles) (c n : Nat) (t : Expr) (q : Nat) :
    (p.published before roles).1.constType c n t q ↔
      before.1.constType c n t q ∨
      (∃ e ∈ p.original.entries, e.constant.index = c ∧ e.universes = n ∧ e.constant.type = t) ∨
      (∃ a ∈ p.auxiliary, a.constant.index = c ∧ n = p.original.numUniverses + p.original.large.toNat ∧
        t = a.constant.type) := by
  unfold PublicBlock.published PublicBlock.auxTypes Families.published withTypes
  simp only [true_and]
  constructor
  · rintro ((h | h) | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (h | h | h)
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr h

theorem published_recItem (p : PublicBlock) (before : Context) (roles : Roles) (i j nf k : Nat) (rhs : Expr) :
    (p.published before roles).2.recItem i j nf k rhs ↔
      before.2.recItem i j nf k rhs ∨
      ∃ r ∈ p.recursors, ∃ item, r.rules[j]? = some item ∧ r.constant.index = i ∧ nf = item.numFields ∧
        k = item.ctor ∧ rhs = item.rhs := Iff.rfl


/-- The stored entry of a constant published by the block, at its published arity and type. -/
def StoredAt (n : Names) (F : ConLeche.Env) (c arity : Nat) (t : Expr) : Prop :=
  ∃ ci, F.find? (n.constant c) = some ci ∧ ci.toConstantVal.levelParams.length = arity ∧
    ci.toConstantVal.levelParams.Nodup ∧
    ci.toConstantVal.type = term (declarationNames n ci.toConstantVal.levelParams) id t

theorem recursor_mem (p : PublicBlock) {m : Member} (hm : m ∈ p.original.members) :
    (⟨m.recursor,m.numIndices,m.ctors.map fun d => ⟨d.index,d.numFields,d.rhs⟩⟩ : RecursorRecord) ∈
      p.recursors :=
  List.mem_append_left _ (List.mem_map.mpr ⟨m,hm,rfl⟩)

/-- Every new published type fact is stored. -/
theorem storedAt_new {n : Names} {F : ConLeche.Env} {p : PublicBlock} (stored : StoredNested n F p)
    {c arity : Nat} {t : Expr}
    (h : (∃ e ∈ p.original.entries, e.constant.index = c ∧ e.universes = arity ∧ e.constant.type = t) ∨
      (∃ a ∈ p.auxiliary, a.constant.index = c ∧ arity = p.original.numUniverses + p.original.large.toNat ∧
        t = a.constant.type)) :
    StoredAt n F c arity t := by
  rcases h with ⟨e,he,rfl,rfl,rfl⟩ | ⟨a,ha,rfl,rfl,rfl⟩
  · unfold Block.entries at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · -- a former
        obtain ⟨⟨m,i⟩,hmi,rfl⟩ := List.mem_map.mp he
        have hi := List.mk_mem_zipIdx_iff_getElem?.mp hmi
        obtain ⟨cv,caps,hit,nd,len,ty,_⟩ := stored.formers i m hi
        exact ⟨.indInfo cv caps,hit,len,nd,ty⟩
      · -- a constructor
        obtain ⟨⟨m,i⟩,hmi,hc⟩ := List.mem_flatMap.mp he
        obtain ⟨⟨d,j⟩,hdj,rfl⟩ := List.mem_map.mp hc
        have hi := List.mk_mem_zipIdx_iff_getElem?.mp hmi
        have hj := List.mk_mem_zipIdx_iff_getElem?.mp hdj
        obtain ⟨cv,np,nf,parent,hit,nd,len,ty,_⟩ := stored.constructors i j m d hi hj
        exact ⟨.ctorInfo cv np nf parent,hit,len,nd,ty⟩
    · -- a recursor
      obtain ⟨⟨m,i⟩,hmi,rfl⟩ := List.mem_map.mp he
      have hm : m ∈ p.original.members := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hmi)
      obtain ⟨cv,major,pre,k,rs,hit,nd,len,ty,_⟩ := stored.recursors _ (recursor_mem p hm)
      exact ⟨.recInfo cv major pre k rs,hit,len,nd,ty⟩
  · obtain ⟨cv,major,pre,k,rs,hit,nd,len,ty,_⟩ :=
      stored.recursors a (List.mem_append_right _ ha)
    exact ⟨.recInfo cv major pre k rs,hit,len,nd,ty⟩


theorem StoredAt.keep {n : Names} {E F : ConLeche.Env} {c arity : Nat} {t : Expr}
    (h : StoredAt n E c arity t) (keep : VLean.TermAdmission.Keeps E F) : StoredAt n F c arity t := by
  obtain ⟨ci,hit,rest⟩ := h
  exact ⟨ci,keep _ _ hit,rest⟩

/-- **Type lookups of the published context.** Old type facts are stored as before, new ones as
the block stores them. -/
theorem published_typeLookup {n : Names} {E F : ConLeche.Env} {p : PublicBlock} {before : Context}
    {roles : Roles} (keep : VLean.TermAdmission.Keeps E F) (stored : StoredNested n F p)
    (old : ∀ c m q t, before.1.constType c m t q → StoredAt n E c m t) :
    ∀ c m q t, (p.published before roles).1.constType c m t q → StoredAt n F c m t := by
  intro c m q t h
  rcases (published_constType p before roles c m t q).mp h with h | h
  · exact (old c m q t h).keep keep
  · exact storedAt_new stored h

theorem published_recData (p : PublicBlock) (before : Context) (roles : Roles) (r pre i q : Nat) :
    (p.published before roles).1.recData r pre i q ↔
      before.1.recData r pre i q ∨
      ∃ x ∈ p.recursors, x.constant.index = r ∧ pre = p.recPrefix ∧ i = x.numIndices := Iff.rfl

/-- A new published recursor fact is a stored recursor with that prefix and index count. -/
theorem recData_new {n : Names} {F : ConLeche.Env} {p : PublicBlock} (stored : StoredNested n F p)
    {r pre i : Nat} (h : ∃ x ∈ p.recursors, x.constant.index = r ∧ pre = p.recPrefix ∧ i = x.numIndices) :
    ∃ cv isK rules, F.find? (n.constant r) = some (.recInfo cv (pre + i) pre isK rules) := by
  obtain ⟨x,hx,rfl,rfl,rfl⟩ := h
  obtain ⟨cv,major,pre,k,rs,hit,-,-,-,preEq,majorEq,-,-⟩ := stored.recursors x hx
  subst preEq
  exact ⟨cv,k,rs,by rw [majorEq] at hit; exact hit⟩

theorem published_ctorOf (p : PublicBlock) (before : Context) (roles : Roles) (k c j : Nat) :
    (p.published before roles).2.ctorOf k c j ↔
      before.2.ctorOf k c j ∨
      ∃ m ∈ p.original.members, ∃ d, m.ctors[j]? = some d ∧ m.former.index = c ∧ d.index = k := Iff.rfl

theorem published_ctorData (p : PublicBlock) (before : Context) (roles : Roles) (k np nf q : Nat) :
    (p.published before roles).2.ctorData k np nf q ↔
      before.2.ctorData k np nf q ∨
      ∃ m ∈ p.original.members, ∃ d ∈ m.ctors, d.index = k ∧ np = p.original.numParams ∧ nf = d.numFields :=
  Iff.rfl

/-- A new published constructor link with new constructor data is a stored constructor of its
family, provided constructor indices are unique in the block. -/
theorem ctor_new {n : Names} {F : ConLeche.Env} {p : PublicBlock} (stored : StoredNested n F p)
    (unique : ∀ m ∈ p.original.members, ∀ d ∈ m.ctors, ∀ m' ∈ p.original.members, ∀ d' ∈ m'.ctors,
      d.index = d'.index → d = d')
    {k c j np nf : Nat}
    (link : ∃ m ∈ p.original.members, ∃ d, m.ctors[j]? = some d ∧ m.former.index = c ∧ d.index = k)
    (data : ∃ m ∈ p.original.members, ∃ d ∈ m.ctors, d.index = k ∧ np = p.original.numParams ∧
      nf = d.numFields) :
    ∃ cv, F.find? (n.constant k) = some (.ctorInfo cv np nf (n.constant c)) := by
  obtain ⟨m,hm,d,hd,rfl,rfl⟩ := link
  obtain ⟨m',hm',d',hd',hk,rfl,rfl⟩ := data
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hm
  obtain ⟨cv,np',nf',parent,hit,-,-,-,-,hnp,hnf,hpar⟩ := stored.constructors i j m d hi hd
  obtain rfl := unique m' hm' d' hd' m hm d (List.mem_of_getElem? hd) hk
  subst hnp hnf hpar
  exact ⟨cv,hit⟩

theorem find?_nodup_at {α β : Type} [BEq β] [LawfulBEq β] (f : α → β) :
    ∀ (l : List α), (l.map f).Nodup → ∀ {j : Nat} {x : α}, l[j]? = some x →
      l.find? (fun y => f y == f x) = some x
  | [], _, j, x, h => by simp at h
  | y :: l, nd, j, x, h => by
    simp only [List.map_cons,List.nodup_cons] at nd
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst h
      simp
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      have ne : (f y == f x) = false := by
        have : f y ≠ f x := fun e => nd.1 (e ▸ List.mem_map_of_mem (f := f) (List.mem_of_getElem? h))
        simpa using this
      simp only [List.find?_cons,ne]
      exact find?_nodup_at f l nd.2 h

/-- A new published recursor equation is the first stored rule of its constructor, with that
field count and right-hand side, provided the rule keys of a recursor are distinct. -/
theorem recItem_new {n : Names} {F : ConLeche.Env} {p : PublicBlock} (stored : StoredNested n F p)
    (inj : ∀ i j, n.constant i = n.constant j → i = j)
    (keys : ∀ x ∈ p.recursors, (x.rules.map (·.ctor)).Nodup)
    {r j nf k : Nat} {rhs : Expr}
    (h : ∃ x ∈ p.recursors, ∃ item, x.rules[j]? = some item ∧ x.constant.index = r ∧ nf = item.numFields ∧
      k = item.ctor ∧ rhs = item.rhs)
    {cv : ConLeche.ConstantVal} {mi rp : Nat} {ik : Bool} {rules : List ConLeche.RecRule}
    (hfind : F.find? (n.constant r) = some (.recInfo cv mi rp ik rules)) :
    ∃ rl, rules.find? (fun x => x.ctor == n.constant k) = some rl ∧ rl.nfields = nf ∧
      rl.rhs = term (declarationNames n cv.levelParams) id rhs := by
  obtain ⟨x,hx,item,hitem,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨cv0,major,pre,k0,rs,hit,-,-,-,-,-,-,fields⟩ := stored.recursors x hx
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ : cv0 = cv ∧ major = mi ∧ pre = rp ∧ k0 = ik ∧ rs = rules := by
    have := Option.some.inj (hit.symm.trans hfind)
    simp only [ConLeche.ConstantInfo.recInfo.injEq] at this
    exact this
  -- the j-th stored rule
  have atJ := congrArg (fun l => l[j]?) fields
  simp only [List.getElem?_map,hitem,Option.map_some] at atJ
  obtain ⟨rl,hrl,eq⟩ := Option.map_eq_some_iff.mp atJ
  simp only [Prod.mk.injEq] at eq
  obtain ⟨e1,e2,e3⟩ := eq
  have ctors : (rs.map (·.ctor)) = x.rules.map (fun row => n.constant row.ctor) := by
    have := congrArg (List.map Prod.fst) fields
    simpa [List.map_map,Function.comp_def] using this
  have nd : (rs.map (·.ctor)).Nodup := by
    rw [ctors]
    have : ((x.rules.map (·.ctor)).map n.constant).Nodup :=
      List.Pairwise.map n.constant (fun a b hab e => hab (inj _ _ e)) (keys x hx)
    simpa [List.map_map,Function.comp_def] using this
  refine ⟨rl,?_,e2,e3⟩
  have := find?_nodup_at (fun y : ConLeche.RecRule => y.ctor) rs nd hrl
  rw [← e1]
  exact this

end VLean.FamilySoundness.NestedPublicLookups
