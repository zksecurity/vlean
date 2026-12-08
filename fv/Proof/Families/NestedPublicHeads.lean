import Proof.Families.NestedCheckedInstall

/-!
The constructor grouping of the public record stream, from its literal result
heads. This argument uses no private compilation or restoration certificate.
-/

set_option autoImplicit false
namespace VLean.Core.Families.Nested
open VLean.CoreSoundness
open VLean.FamilySoundness.NestedPublicBridge (records)

/-- Strip `k` syntactic Pi binders. -/
def stripP : Nat → Expr → Option Expr
  | 0, e => some e
  | k + 1, .pi _ b => stripP k b
  | _ + 1, _ => none

/-- Head constant with its levels of an application spine. -/
def headC : Expr → Option (Nat × List Level)
  | .app f _ => headC f
  | .const c us => some (c,us)
  | _ => none

/-- The head constant with levels of the result after `k` syntactic Pi binders. -/
def hdC (k : Nat) (e : Expr) : Option (Nat × List Level) := (stripP k e).bind headC

theorem hdC_pi (k : Nat) (a b : Expr) : hdC (k + 1) (.pi a b) = hdC k b := rfl

theorem headC_of_spine {e hd : Expr} {args : List Expr} (h : Spine e hd args) {i : Nat} {us : List Level}
    (hhd : hd = .const i us) : headC e = some (i,us) := by
  induction h with
  | spine_head e head => subst hhd; rfl
  | spine_app f a h args function ih => exact ih hhd


theorem term_getAppFn (nm : Names) {T : Expr} {i : Nat} {us : List Level} (h : headC T = some (i,us)) :
    ConLeche.Expr.getAppFn (term nm id T) = .const (nm.constant i) (us.map (level nm)) := by
  induction T with
  | app f x ihf _ =>
    simp only [headC] at h
    simp only [term,ConLeche.Expr.getAppFn,ihf h]
  | const c us' =>
    simp only [headC,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | _ => simp [headC] at h

theorem stripPis_term (nm : Names) :
    ∀ (k : Nat) (e T : Expr), stripP k e = some T →
      ∃ bs, ConLeche.Expr.stripPis k (term nm id e) = some (bs,term nm id T)
  | 0, e, T, h => by
    simp only [stripP,Option.some.injEq] at h
    subst h
    exact ⟨[],rfl⟩
  | k + 1, e, T, h => by
    cases e <;> simp only [stripP] at h <;> try contradiction
    rename_i a b
    obtain ⟨bs,hb⟩ := stripPis_term nm k b T h
    exact ⟨term nm id a :: bs,by simp [term,ConLeche.Expr.stripPis,hb]⟩

theorem levels_translate (n : Names) (nU : Nat) :
    (universes nU 0).map (level (declarationNames n (familyFormals nU))) =
      (familyFormals nU).map ConLeche.Level.param := by
  simp only [universes,familyFormals,List.map_map]
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  simp [Function.comp,level,declarationNames,List.getElem?_map,this]

theorem findIdx_member (n : Names) (inj : ∀ i j, n.constant i = n.constant j → i = j) :
    ∀ (L : List Member), (L.map (·.former.index)).Nodup → ∀ (i : Nat) (m : Member), L[i]? = some m →
      (L.map fun x => n.constant x.former.index).findIdx? (· == n.constant m.former.index) = some i
  | [], _, i, m, h => by simp at h
  | l :: L, nd, i, m, h => by
    simp only [List.map_cons,List.nodup_cons] at nd
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst h
      simp [List.findIdx?_cons]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have ne : (n.constant l.former.index == n.constant m.former.index) = false := by
        have : l.former.index ≠ m.former.index := fun e =>
          nd.1 (e ▸ List.mem_map_of_mem (f := fun x : Member => x.former.index) (List.mem_of_getElem? h))
        simpa using fun e => this (inj _ _ e)
      simp only [List.map_cons,List.findIdx?_cons,ne]
      simp [findIdx_member n inj L nd.2 i m h]

theorem filter_group {α β : Type} (F : α → List β) (q : β → Option Nat) :
    ∀ (L : List α) (off : Nat),
      (∀ (i : Nat) (a : α), L[i]? = some a → ∀ x ∈ F a, q x = some (off + i)) →
      ∀ (m : Nat) (a : α), L[m]? = some a →
        (L.flatMap F).filter (fun x => q x == some (off + m)) = F a
  | [], _, _, m, a, h => by simp at h
  | l :: L, off, hq, m, a, h => by
    have hl : ∀ x ∈ F l, q x = some off := fun x hx => by simpa using hq 0 l rfl x hx
    have hrest : ∀ x ∈ L.flatMap F, ∃ i, q x = some (off + 1 + i) := by
      intro x hx
      obtain ⟨a',ha',hx'⟩ := List.mem_flatMap.mp hx
      obtain ⟨i,hi⟩ := List.getElem?_of_mem ha'
      exact ⟨i,by simpa [Nat.add_assoc,Nat.add_comm 1 i] using hq (i+1) a' (by simpa using hi) x hx'⟩
    simp only [List.flatMap_cons,List.filter_append]
    cases m with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst h
      have e1 : (F l).filter (fun x => q x == some (off + 0)) = F l := by
        apply List.filter_eq_self.mpr
        intro x hx
        simp [hl x hx]
      have e2 : (L.flatMap F).filter (fun x => q x == some (off + 0)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        obtain ⟨i,hi⟩ := hrest x hx
        simp [hi]; omega
      rw [e1,e2]; simp
    | succ m =>
      simp only [List.getElem?_cons_succ] at h
      have e1 : (F l).filter (fun x => q x == some (off + (m + 1))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        simp [hl x hx]
      have ih := filter_group F q L (off + 1) (fun i a' ha' x hx => by
        simpa [Nat.add_assoc,Nat.add_comm 1 i] using hq (i+1) a' (by simpa using ha') x hx) m a h
      rw [e1,List.nil_append,show off + (m + 1) = off + 1 + m by omega]
      exact ih


/-- A raw constructor with the right head is grouped to its own member by the recogniser. -/
theorem ctorMember_of_head (n : Names) (inj : ∀ i j, n.constant i = n.constant j → i = j)
    (L : List Member) (nd : (L.map (·.former.index)).Nodup) (nU nP : Nat)
    {i : Nat} {m : Member} (hm : L[i]? = some m) {ctor : Constructor}
    (hd : hdC (nP + ctor.numFields) ctor.type = some (m.former.index,universes nU 0)) :
    ConLeche.ctorMember? (L.map fun x => n.constant x.former.index) (familyFormals nU) nP
      (ctor.toConstant.translate n (familyFormals nU),ctor.numFields) = some i := by
  obtain ⟨T,hT,hh⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨bs,hb⟩ := stripPis_term (declarationNames n (familyFormals nU)) _ _ _ hT
  have strip : ConLeche.Expr.stripPis (nP + ctor.numFields)
      (ctor.toConstant.translate n (familyFormals nU)).type =
      some (bs,term (declarationNames n (familyFormals nU)) id T) := hb
  unfold ConLeche.ctorMember?
  simp only [strip]
  rw [term_getAppFn _ hh]
  have lv := levels_translate n nU
  simp only [ConLeche.memberIdxAt?]
  have : (List.map (level (declarationNames n (familyFormals nU))) (universes nU 0) ==
      List.map ConLeche.Level.param (familyFormals nU)) = true := by rw [lv]; exact beq_self_eq_true _
  simp only [this,ite_true]
  exact findIdx_member n inj L nd i m hm


theorem shape_groups_of_heads (p : PublicBlock) (n : Names)
    (inj : ∀ i j, n.constant i = n.constant j → i = j)
    (pubNd : (p.original.members.map (·.former.index)).Nodup)
    (heads : ∀ (i j : Nat) (m : Member) (ctor : Constructor),
      p.original.members[i]? = some m → m.ctors[j]? = some ctor →
      hdC (p.original.numParams + ctor.numFields) ctor.type =
        some (m.former.index, universes p.original.numUniverses 0))
    {shape : ConLeche.BlockShape}
    (hread : ConLeche.readBlock p.original.numParams (records p n) = .ok shape) :
    shape.members.map (·.ctors) = p.original.members.map fun m => m.ctors.map fun d =>
      (d.toConstant.translate n (familyFormals p.original.numUniverses),d.numFields) := by
  obtain ⟨hnP,-,hne,-,-,-,-,cvTs,cs,rs,nIdxs,hsp,hk,hrs,hnI,-,-,hmem,hrecs⟩ :=
    ConLeche.readBlock_inv hread
  rw [VLean.FamilySoundness.NestedCheckedInstall.split_records] at hsp
  have hsp' := Option.some.inj hsp
  simp only [Prod.mk.injEq] at hsp'
  obtain ⟨hA,hB,-⟩ := hsp'
  have hlenG : (ConLeche.blockGroups shape.memberNames shape.lps shape.nP shape.k
      (cs.map fun c => (c.1,c.2.2))).length = cvTs.length := by
    rw [ConLeche.blockGroups_length]; exact hk.symm
  obtain ⟨hcv,hid,hct⟩ := ConLeche.blockMembers_proj (cvTs := cvTs) (nIdxs := nIdxs)
    (groups := ConLeche.blockGroups shape.memberNames shape.lps shape.nP shape.k
      (cs.map fun c => (c.1,c.2.2))) (hnI.trans hk.symm) hlenG
  rw [← hmem] at hcv hid hct
  rw [hct]
  -- the data of the reading
  have flat : cs.map (fun c => (c.1,c.2.2)) = p.original.members.flatMap fun m => m.ctors.map fun d =>
      (d.toConstant.translate n (familyFormals p.original.numUniverses),d.numFields) := by
    rw [← hB]; simp [List.map_flatMap,List.map_map,Function.comp_def]
  have kLen : shape.k = p.original.members.length := by
    rw [← hk,← hA]; simp
  have names : shape.memberNames = p.original.members.map fun m => n.constant m.former.index := by
    have : shape.memberNames = (shape.members.map (·.cvT)).map (·.name) := by
      simp [ConLeche.BlockShape.memberNames]
    rw [this,hcv,← hA]
    simp [Constant.translate]
  have lps : shape.lps = familyFormals p.original.numUniverses := by
    obtain ⟨ms,rest,hms⟩ : ∃ ms rest, shape.members = ms :: rest := by
      cases h : shape.members with
      | nil => exact absurd h hne
      | cons a r => exact ⟨a,r,rfl⟩
    have e := hcv
    rw [hms,← hA] at e
    cases hm : p.original.members with
    | nil => rw [hm] at e; simp at e
    | cons m0 ms0 =>
      rw [hm] at e
      simp only [List.map_cons,List.cons.injEq] at e
      simp [ConLeche.BlockShape.lps,hms,e.1,Constant.translate]
  have hq : ∀ (i : Nat) (a : Member), p.original.members[i]? = some a → ∀ x ∈ (a.ctors.map fun d =>
        (d.toConstant.translate n (familyFormals p.original.numUniverses),d.numFields)),
      ConLeche.ctorMember? shape.memberNames shape.lps shape.nP x = some (0 + i) := by
    intro i a ha x hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj⟩ := List.getElem?_of_mem hd
    have head := heads i j a d ha hj
    rw [names,lps,hnP,Nat.zero_add]
    exact ctorMember_of_head n inj p.original.members pubNd _ _ ha head
  unfold ConLeche.blockGroups
  rw [flat,names,lps,hnP]
  split
  · next h1 =>
    have : p.original.members.length = 1 := by rw [← kLen]; simpa using h1
    obtain ⟨m1,hm1⟩ := List.length_eq_one_iff.mp this
    rw [hm1]; simp
  · next h1 =>
    apply List.ext_getElem
    · simp [kLen]
    · intro m h2 h3
      simp only [List.getElem_map,List.getElem_range]
      have h4 : m < p.original.members.length := by simpa using h3
      have hmem' : p.original.members[m]? = some p.original.members[m] := List.getElem?_eq_getElem h4
      have := filter_group (fun a : Member => a.ctors.map fun d =>
        (d.toConstant.translate n (familyFormals p.original.numUniverses),d.numFields))
        (fun x => ConLeche.ctorMember? shape.memberNames shape.lps shape.nP x) p.original.members 0 hq m _ hmem'
      rw [Nat.zero_add] at this
      rw [names,lps,hnP] at this
      exact this


theorem formers_index (b : Block) : b.formers.map (·.constant.index) = b.members.map (·.former.index) := by
  have h := List.zipIdx_map_fst 0 b.members
  simp only [Block.formers,List.map_map,Function.comp_def]
  calc _ = (b.members.zipIdx.map Prod.fst).map (·.former.index) := by rw [List.map_map]; rfl
    _ = _ := by rw [h]

end VLean.Core.Families.Nested
