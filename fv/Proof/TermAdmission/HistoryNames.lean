import Spec.TermAdmission.Translation
import Proof.TermAdmission.Ownership

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families CoreSoundness

/-- All indices and source names introduced by a history. -/
def historyEntries (xs : List Declaration) := xs.flatMap Declaration.constants

theorem namesDistinct {xs Γ} (h : Admits xs Γ) : ((historyEntries xs).map Prod.snd).Nodup := by
  have cons {ds xs} (fresh : NewNames xs ds) (hd : (ds.constants.map Prod.snd).Nodup)
      (hx : ((historyEntries xs).map Prod.snd).Nodup) : ((historyEntries (ds :: xs)).map Prod.snd).Nodup := by
    simp only [historyEntries,List.flatMap_cons,List.map_append,List.nodup_append] at *
    refine ⟨hd,hx,?_⟩
    rintro n hn n' hn'
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hn
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hn'
    obtain ⟨old,mem,occ⟩ := List.mem_flatMap.mp hk
    exact fresh c hc old mem k occ
  induction h with
  | empty => exact .nil
  | point _ names _ ih => exact cons names (by simp [Declaration.constants]) ih
  | quotient _ names _ ih => exact cons names (by simp [Declaration.constants]) ih
  | family _ _ names _ step ih =>
    exact cons names
      (by simpa [Declaration.constants,List.map_map,Function.comp_def] using familyNamesDistinct step) ih
  | nested _ _ names _ _ step ih =>
    exact cons names (by simpa [Declaration.constants,List.map_map,Function.comp_def]
      using step.publicNamesDistinct) ih

private theorem typeAtPublish {Γ : Context} {j ar t v k prim eager elim sp qp i} :
    HasType (publish Γ j ar t v k prim eager elim sp qp) i ↔ HasType Γ i ∨ i = j := by
  constructor
  · rintro ⟨u,T,q,(old | ⟨eq,_,_⟩)⟩
    · exact .inl ⟨u,T,q,old⟩
    · exact .inr eq
  · rintro (⟨u,T,q,old⟩ | rfl)
    · exact ⟨u,T,q,.inl old⟩
    · exact ⟨ar,t,0,.inr ⟨rfl,rfl,rfl⟩⟩

private theorem typeAtFamily {Γ roles b i} :
    HasType (published roles Γ b) i ↔ HasType Γ i ∨ ∃ e ∈ b.entries, e.constant.index = i := by
  constructor
  · rintro ⟨u,t,q,(old | ⟨e,he,eq,_,_⟩)⟩
    · exact .inl ⟨u,t,q,old⟩
    · exact .inr ⟨e,he,eq⟩
  · rintro (⟨u,t,q,old⟩ | ⟨e,he,rfl⟩)
    · exact ⟨u,t,q,.inl old⟩
    · exact ⟨e.universes,e.constant.type,0,.inr ⟨e,he,rfl,rfl,rfl⟩⟩

/-- History and type publication assign exactly the same constant indices. -/
theorem typeInHistory {xs Γ} (h : Admits xs Γ) (i : Nat) :
    HasType Γ i ↔ ∃ n, (i,n) ∈ historyEntries xs := by
  have join (d : Declaration) (xs : List Declaration) :
      (∃ n, (i,n) ∈ historyEntries (d :: xs)) ↔ (∃ n,(i,n) ∈ historyEntries xs) ∨ ∃ n,(i,n) ∈ d.constants := by
    simp only [historyEntries,List.flatMap_cons,List.mem_append,exists_or,or_comm]
  induction h with
  | empty => simp [HasType,empty,historyEntries]
  | point _ _ step ih =>
    cases step
    simp only [publishPoint,typeAtPublish,join,Declaration.constants,List.mem_singleton,
      Prod.mk.injEq,exists_and_left,exists_eq,and_true,ih]
  | @quotient _ _ _ d _ _ step ih =>
    cases step
    rcases d with ⟨j,k,e,f,mk⟩
    cases k <;> simp only [publishQuotient,typeAtPublish,join,Declaration.constants,List.mem_singleton,
      Prod.mk.injEq,exists_and_left,exists_eq,and_true,ih]
  | family _ _ _ _ step ih =>
    rw [familyResult step]
    simp only [typeAtFamily,join,ih]
    simp only [Declaration.constants,List.mem_map,Prod.mk.injEq]
    grind
  | @nested prior after p c shadow layout aux _ _ _ _ _ step ih =>
    rw [step.publication,nestedType,join]
    refine or_congr ih ?_
    simp only [Declaration.constants,List.mem_map,Prod.mk.injEq]
    grind

theorem indicesDistinct {xs Γ} (h : Admits xs Γ) : ((historyEntries xs).map Prod.fst).Nodup := by
  have cons {ds xs Γ} (prev : Admits xs Γ)
      (fresh : ∀ c ∈ ds.constants, Fresh Γ c.1)
      (hd : (ds.constants.map Prod.fst).Nodup)
      (hx : ((historyEntries xs).map Prod.fst).Nodup) :
      ((historyEntries (ds :: xs)).map Prod.fst).Nodup := by
    simp only [historyEntries,List.flatMap_cons,List.map_append,List.nodup_append]
    refine ⟨hd,hx,?_⟩
    rintro i hi j hj rfl
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hi
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp hj
    have atKey : (c.1,k.2) ∈ historyEntries xs := (Prod.ext eq rfl : k = (c.1,k.2)) ▸ hk
    obtain ⟨u,t,q,ty⟩ := (typeInHistory prev c.1).mpr ⟨k.2,atKey⟩
    exact fresh c hc u t q ty
  induction h with
  | empty => exact .nil
  | @point _ _ _ p prev _ step ih =>
    cases step with
    | admit fresh =>
      apply cons (ds := .point p) prev _ (by simp [Declaration.constants]) ih
      intro c hc
      obtain rfl := List.mem_singleton.mp hc
      exact fresh
  | @quotient _ _ _ q prev _ step ih =>
    cases step with
    | admit fresh =>
      apply cons (ds := .quotient q) prev _ (by simp [Declaration.constants]) ih
      intro c hc
      obtain rfl := List.mem_singleton.mp hc
      exact fresh
  | family prev fresh _ _ step ih =>
    apply cons prev (by rintro _ h; obtain ⟨e,he,rfl⟩ := List.mem_map.mp h; exact fresh e he) _ ih
    simp only [Declaration.constants,List.map_map,Function.comp_def]
    cases step <;> assumption

  | @nested prior after p c shadow layout aux prev _ _ _ _ step ih =>
    apply cons prev (by rintro _ h; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h; exact nestedFresh step hv) _ ih
    have ids : ((p.original.entries.map (·.constant.index) ++ p.auxiliary.map (·.constant.index)) ++
        c.hidden).Nodup := by simpa only [List.append_assoc] using step.fresh.1
    simpa only [Declaration.constants,Nested.PublicBlock.constants,List.map_append,List.map_map,Function.comp_def]
      using (List.nodup_append.mp ids).1

theorem lookupOfMem {K X : Type} [BEq K] [LawfulBEq K]
    {entries : List (K × X)} (distinct : (entries.map Prod.fst).Nodup)
    {k : K} {x : X} (present : (k,x) ∈ entries) : entries.lookup k = some x := by
  induction entries with
  | nil => contradiction
  | cons p tail ih =>
    simp only [List.map_cons,List.nodup_cons] at distinct
    rcases List.mem_cons.mp present with rfl | earlier
    · simp [List.lookup]
    · have off : k ≠ p.1 := fun eq => distinct.1 (eq ▸ List.mem_map_of_mem (f := Prod.fst) earlier)
      have miss : (k == p.1) = false := Bool.eq_false_iff.mpr (fun h => off (beq_iff_eq.mp h))
      simpa only [List.lookup,miss] using ih distinct.2 earlier

theorem inputNameAt {xs Γ} (h : Admits xs Γ) {i key} (present : (i,key) ∈ historyEntries xs) :
    (inputNames xs).constant i = key := by
  change ((historyEntries xs).lookup i).getD _ = key
  rw [lookupOfMem (indicesDistinct h) present]
  rfl

/-- Read the internal representative of a declared name or index placeholder.
Other names, including undeclared implicit pinned reads, retain their spelling. -/
def internalName (ds : List Declaration) (n : Names) (key : ConLeche.Name) : ConLeche.Name :=
  match ((historyEntries ds).map Prod.swap).lookup key with
  | some i => n.constant i
  | none => match key with
    | .num .anonymous j => if inputNameBase ds ≤ j then n.constant (j - inputNameBase ds) else key
    | _ => key

private theorem member_le_sum {ns : List Nat} {n : Nat} (mem : n ∈ ns) : n ≤ ns.sum := by
  induction ns with
  | nil => contradiction
  | cons x tail ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | old
    · omega
    · have := ih old
      omega

private theorem inputNameBase_fresh {xs : List Declaration} (i k : Nat) :
    (k, ConLeche.Name.num .anonymous (inputNameBase xs + i)) ∉ historyEntries xs := by
  let read (p : Nat × ConLeche.Name) := match p.2 with
    | .num .anonymous j => j
    | _ => 0
  intro mem
  have elem := List.mem_map_of_mem (f := read) mem
  have le := member_le_sum elem
  change (1 + ((historyEntries xs).map read).sum) + i ≤ ((historyEntries xs).map read).sum at le
  omega

theorem internalNameAt {xs Γ} (h : Admits xs Γ) (n : Names) {i key}
    (present : (i,key) ∈ historyEntries xs) :
    internalName xs n key = n.constant i := by
  have nd : (((historyEntries xs).map Prod.swap).map Prod.fst).Nodup := by
    simpa only [List.map_map,Function.comp_def,Prod.swap] using namesDistinct h
  have hi : (key,i) ∈ (historyEntries xs).map Prod.swap :=
    List.mem_map_of_mem present
  simp only [internalName,lookupOfMem nd hi]

theorem internalName_inputName {xs Γ} (h : Admits xs Γ) (n : Names) (i : Nat) :
    internalName xs n ((inputNames xs).constant i) = n.constant i := by
  cases he : (historyEntries xs).lookup i with
  | none =>
    have off : ((historyEntries xs).map Prod.swap).lookup (.num .anonymous (inputNameBase xs + i)) = none :=
      List.lookup_eq_none_iff.mpr (by
        intro c mem
        apply bne_iff_ne.mpr
        intro eq
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
        have same : p = (p.1, .num .anonymous (inputNameBase xs + i)) := Prod.ext rfl eq.symm
        exact inputNameBase_fresh i p.1 (same ▸ hp))
    have yes : inputNameBase xs ≤ inputNameBase xs + i := by omega
    change internalName xs n ((historyEntries xs).lookup i |>.getD _) = n.constant i
    simp only [he,Option.getD_none,internalName,off,ite_eq_left yes,Nat.add_sub_cancel_left]
  | some key =>
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp he
    have mem : (i,key) ∈ historyEntries xs := eq ▸ List.mem_append_right l (.head r)
    rw [inputNameAt h mem]
    exact internalNameAt h n mem

theorem canonicalEntry {xs : List Declaration} {i : Nat} {n : ConLeche.Name}
    (hit : canonical xs i = some n) : (i,n) ∈ historyEntries xs := by
  induction xs with
  | nil => contradiction
  | cons d xs ih =>
    unfold canonical at hit
    cases hx : d.constants.lookup i with
    | none => exact List.mem_append_right _ (ih (by simpa only [hx] using hit))
    | some name =>
      simp only [hx] at hit
      simp only [Option.ite_none_right_eq_some,Option.some.injEq] at hit
      have eq := hit.2
      obtain ⟨l,r,append,_⟩ := List.lookup_eq_some_iff.mp hx
      exact List.mem_append_left _ (eq ▸ (append ▸ List.mem_append_right l (List.Mem.head r)))

theorem canonicalEarlier {xs Γ} (h : Admits xs Γ) {d : Declaration} {i n}
    (fresh : ∀ p ∈ d.constants, Fresh Γ p.1) (hit : canonical xs i = some n) :
    canonical (d :: xs) i = some n := by
  have prior := (typeInHistory h i).mpr ⟨n,canonicalEntry hit⟩
  obtain ⟨u,t,q,ty⟩ := prior
  have miss : d.constants.lookup i = none := List.lookup_eq_none_iff.mpr (by
    intro p hp
    apply bne_iff_ne.mpr
    rintro rfl
    exact fresh p hp u t q ty)
  simpa only [canonical,miss] using hit

abbrev NestedUnprotected (xs : List Declaration) : Prop :=
  ∀ p, Declaration.nested p ∈ xs → ∀ v ∈ p.constants, v.name ∉ Reserved.protectedNames

/-- Every protected declaration in a reachable history was authenticated,
provided its nested declarations introduce no protected names. -/
theorem canonicalProtected {xs Γ} (h : Admits xs Γ) {i key}
    (unprotected : NestedUnprotected xs)
    (present : (i,key) ∈ historyEntries xs) (prot : key ∈ Reserved.protectedNames) :
    canonical xs i = some key := by
  have hit {xs} {d : Declaration} (mem : (i,key) ∈ d.constants)
      (nd : (d.constants.map Prod.fst).Nodup)
      (matched : (match d with
        | .point p => Reserved.pointMatches (canonical xs) p
        | .quotient _ => true
        | .family b => Reserved.blockMatches (canonical xs) b
        | .nested _ => false) = true) :
      canonical (d :: xs) i = some key := by
    cases d <;> simp only [canonical,lookupOfMem nd mem,matched,ite_true]
  have earlier {d xs} (h : ∀ p, Declaration.nested p ∈ d :: xs → ∀ v ∈ p.constants,
      v.name ∉ Reserved.protectedNames) :
      ∀ p, Declaration.nested p ∈ xs → ∀ v ∈ p.constants, v.name ∉ Reserved.protectedNames :=
    fun p mem => h p (.tail _ mem)
  revert present unprotected
  induction h with
  | empty => intro _ mem; contradiction
  | @point prior before after p prev _ step ih =>
    intro unprotected mem
    rcases List.mem_append.mp mem with now | old
    · apply hit now (by simp [Declaration.constants])
      have keyEq : key = p.name := congrArg Prod.snd (List.mem_singleton.mp now)
      cases step with
      | admit _ auth => exact auth (keyEq ▸ prot)
    · apply canonicalEarlier prev _ (ih (earlier unprotected) old)
      cases step with
      | admit fresh => rintro _ m; obtain rfl := List.mem_singleton.mp m; exact fresh
  | @quotient prior before after q prev _ step ih =>
    intro unprotected mem
    rcases List.mem_append.mp mem with now | old
    · exact hit now (by simp [Declaration.constants]) rfl
    · apply canonicalEarlier prev _ (ih (earlier unprotected) old)
      cases step with
      | admit fresh => rintro _ m; obtain rfl := List.mem_singleton.mp m; exact fresh
  | @family prior before after b prev fresh _ auth step ih =>
    intro unprotected mem
    rcases List.mem_append.mp mem with now | old
    · obtain ⟨entry,he,eq⟩ := List.mem_map.mp now
      have keyEq : key = entry.constant.name := (congrArg Prod.snd eq).symm
      apply hit now _ (auth entry he (keyEq ▸ prot))
      simp only [Declaration.constants,List.map_map,Function.comp_def]
      cases step <;> assumption
    · apply canonicalEarlier prev _ (ih (earlier unprotected) old)
      rintro _ m
      obtain ⟨entry,he,rfl⟩ := List.mem_map.mp m
      exact fresh entry he
  | @nested prior after p c shadow layout aux prev _ _ _ _ step ih =>
    intro unprotected mem
    rcases List.mem_append.mp mem with now | old
    · obtain ⟨v,hv,eq⟩ := List.mem_map.mp now
      have keyEq : key = v.name := (congrArg Prod.snd eq).symm
      exact (unprotected p (.head _) v hv (keyEq ▸ prot)).elim
    · apply canonicalEarlier prev _ (ih (earlier unprotected) old)
      rintro _ m
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
      exact nestedFresh step hv

theorem internalNameProtected {xs Γ} (h : Admits xs Γ) (n : Names)
    (unprotected : NestedUnprotected xs)
    (pinned : ∀ i key, canonical xs i = some key → key ∈ Reserved.protectedNames → n.constant i = key)
    {key : ConLeche.Name} (prot : key ∈ Reserved.protectedNames) :
    internalName xs n key = key := by
  cases he : ((historyEntries xs).map Prod.swap).lookup key with
  | none =>
    let notPlaceholder : ConLeche.Name → Bool := fun
      | .num .anonymous _ => false
      | _ => true
    have closed : Reserved.protectedNames.all notPlaceholder = true := by decide
    have good := List.all_eq_true.mp closed key prot
    simp only [internalName,he]
    split
    · simp [notPlaceholder] at good
    · rfl
  | some i =>
    obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp he
    have mem : (key,i) ∈ (historyEntries xs).map Prod.swap :=
      eq ▸ List.mem_append_right left (.head right)
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp mem
    have eq' : p = (i,key) := by simpa using congrArg Prod.swap eq
    have hp' : (i,key) ∈ historyEntries xs := eq' ▸ hp
    rw [internalNameAt h n hp']
    exact pinned i key (canonicalProtected h unprotected hp' prot) prot

/-- Reachability freezes the declaration identity at every prior index. -/
theorem canonicalSuffix {xs past Γ} (h : Admits xs Γ) (suffix : past <:+ xs)
    {i n} (hit : canonical past i = some n) : canonical xs i = some n := by
  induction h with
  | empty => obtain rfl := List.suffix_nil.mp suffix; exact hit
  | @point prior before after d prev _ step ih =>
    rcases List.suffix_cons_iff.mp suffix with rfl | earlier
    · exact hit
    · apply canonicalEarlier prev _ (ih earlier)
      cases step with
      | admit fresh => rintro _ h; obtain rfl := List.mem_singleton.mp h; exact fresh
  | @quotient prior before after d prev _ step ih =>
    rcases List.suffix_cons_iff.mp suffix with rfl | earlier
    · exact hit
    · apply canonicalEarlier prev _ (ih earlier)
      cases step with
      | admit fresh => rintro _ h; obtain rfl := List.mem_singleton.mp h; exact fresh
  | family prev fresh _ _ step ih =>
    rcases List.suffix_cons_iff.mp suffix with rfl | earlier
    · exact hit
    · apply canonicalEarlier prev _ (ih earlier)
      rintro _ h
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact fresh e he
  | nested prev _ _ _ _ step ih =>
    rcases List.suffix_cons_iff.mp suffix with rfl | earlier
    · exact hit
    · apply canonicalEarlier prev _ (ih earlier)
      rintro _ h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact nestedFresh step hv

/-- Even a failed identity comparison is permanent at an allocated index. -/
theorem canonicalAtPublished {xs past Γ} (h : Admits xs Γ) (suffix : past <:+ xs)
    {i k} (present : (i,k) ∈ historyEntries past) : canonical xs i = canonical past i := by
  have one {d : Declaration} {prior before} (prev : Admits prior before) (suffix : past <:+ prior)
      (fresh : ∀ p ∈ d.constants, Fresh before p.1) : canonical (d :: prior) i = canonical prior i := by
    obtain ⟨left,rfl⟩ := suffix
    have old : (i,k) ∈ historyEntries (left ++ past) := by
      simpa only [historyEntries,List.flatMap_append] using
        (List.mem_append_right (historyEntries left) present)
    obtain ⟨u,t,q,ty⟩ := (typeInHistory prev i).mpr ⟨k,old⟩
    have miss : d.constants.lookup i = none := List.lookup_eq_none_iff.mpr (by
      intro p hp; apply bne_iff_ne.mpr; rintro rfl; exact fresh _ hp _ _ _ ty)
    simp only [canonical,miss]
  induction h with
  | empty => obtain rfl := List.suffix_nil.mp suffix; rfl
  | point prev _ step ih =>
    rcases List.suffix_cons_iff.mp suffix with rfl | earlier
    · rfl
    · refine (one prev earlier ?_).trans (ih earlier)
      cases step with
      | admit fresh => rintro _ h; obtain rfl := List.mem_singleton.mp h; exact fresh
  | quotient prev _ step ih =>
    rcases List.suffix_cons_iff.mp suffix with rfl | earlier
    · rfl
    · refine (one prev earlier ?_).trans (ih earlier)
      cases step with
      | admit fresh => rintro _ h; obtain rfl := List.mem_singleton.mp h; exact fresh
  | family prev fresh _ _ _ ih =>
    rcases List.suffix_cons_iff.mp suffix with rfl | earlier
    · rfl
    · refine (one prev earlier ?_).trans (ih earlier)
      rintro _ h; obtain ⟨e,he,rfl⟩ := List.mem_map.mp h; exact fresh e he
  | nested prev _ _ _ _ step ih =>
    rcases List.suffix_cons_iff.mp suffix with rfl | earlier
    · rfl
    · refine (one prev earlier ?_).trans (ih earlier)
      rintro _ h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact nestedFresh step hv

private theorem keyUnique {l : List (Nat × ConLeche.Name)} (nd : (l.map Prod.snd).Nodup)
    {i j : Nat} {n : ConLeche.Name} (hi : (i,n) ∈ l) (hj : (j,n) ∈ l) : i = j := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp hi with a | a <;> rcases List.mem_cons.mp hj with b | b
    · exact congrArg Prod.fst (a.trans b.symm)
    · subst p; exact (nd.1 (List.mem_map.mpr ⟨_,b,rfl⟩)).elim
    · subst p; exact (nd.1 (List.mem_map.mpr ⟨_,a,rfl⟩)).elim
    · exact ih nd.2 a b

def rootNumber : ConLeche.Name → Nat
  | .anonymous => 0
  | .str p _ => rootNumber p
  | .num p k => match p with
    | .anonymous => k
    | _ => rootNumber p

/-- Replace the anonymous root, leaving all the source name's components
in order. In particular this commutes with the kernel's recursor suffixes. -/
def scopeNestedName (root : Nat) : ConLeche.Name → ConLeche.Name
  | .anonymous => .num .anonymous root
  | .str p s => .str (scopeNestedName root p) s
  | .num p k => .num (scopeNestedName root p) k

theorem scopeNestedName_ne_anon (root : Nat) (k : ConLeche.Name) :
    scopeNestedName root k ≠ .anonymous := by cases k <;> simp [scopeNestedName]

theorem scopeNestedName_injective (root : Nat) {a b : ConLeche.Name}
    (same : scopeNestedName root a = scopeNestedName root b) : a = b := by
  induction a generalizing b with
  | anonymous =>
    cases b with
    | anonymous => rfl
    | str => cases same
    | num p n => exact (scopeNestedName_ne_anon root p (ConLeche.Name.num.inj same).1.symm).elim
  | str p s ih =>
    cases b <;> simp only [scopeNestedName, ConLeche.Name.str.injEq, reduceCtorEq] at same
    rw [ih same.1,same.2]
  | num p n ih =>
    cases b with
    | anonymous => exact (scopeNestedName_ne_anon root p (ConLeche.Name.num.inj same).1).elim
    | str => cases same
    | num q j =>
      obtain ⟨pq,nj⟩ := ConLeche.Name.num.inj same
      rw [ih pq,nj]

theorem rootNumber_scoped (root : Nat) (k : ConLeche.Name) :
    rootNumber (scopeNestedName root k) = root := by
  induction k with
  | anonymous => rfl
  | str p _ ih => exact ih
  | num p _ ih =>
    simp only [scopeNestedName,rootNumber]
    split
    · rename_i h
      exact (scopeNestedName_ne_anon root p h).elim
    · exact ih

private def nameOwners (xs : List Declaration) : List (Nat × (ConLeche.Name × Declaration)) :=
  xs.flatMap fun d => d.constants.map fun (i,k) => (i,k,d)

private theorem nameOwners_indices (xs : List Declaration) :
    (nameOwners xs).map Prod.fst = (historyEntries xs).map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    simp only [nameOwners,historyEntries,List.flatMap_cons,List.map_append,List.map_map,Function.comp_def] at *
    rw [ih]

private theorem ownerAt {xs Γ} (h : Admits xs Γ) {d i k}
    (seen : d ∈ xs) (present : (i,k) ∈ d.constants) :
    (nameOwners xs).lookup i = some (k,d) := by
  refine lookupOfMem (by rw [nameOwners_indices]; exact indicesDistinct h) ?_
  exact List.mem_flatMap.mpr ⟨d,seen,List.mem_map_of_mem present⟩

private def nestedSource (xs : List Declaration) (i : Nat) : Option ConLeche.Name :=
  match (nameOwners xs).lookup i with
  | some (k,.nested _) => some k
  | _ => none

private theorem nestedSource_entry {xs i k} (hit : nestedSource xs i = some k) :
    (i,k) ∈ historyEntries xs := by
  unfold nestedSource at hit
  split at hit
  · rename_i j _ lookup
    obtain rfl := Option.some.inj hit
    obtain ⟨l,r,parts,_⟩ := List.lookup_eq_some_iff.mp lookup
    have mem : (i,j,_) ∈ nameOwners xs := parts ▸ List.mem_append_right l (.head r)
    obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp mem
    obtain ⟨entry,he,eq⟩ := List.mem_map.mp hm
    have same : entry = (i,j) := congrArg (fun x : Nat × (ConLeche.Name × Declaration) => (x.1,x.2.1)) eq
    exact List.mem_flatMap.mpr ⟨d,hd,same ▸ he⟩
  · contradiction

/-- A root unused by any of the source or auxiliary names, including
hierarchical names with a numeric root. -/
def nestedNameRoot (xs : List Declaration) (auxiliary : List ConLeche.Name) : Nat :=
  (((historyEntries xs).map Prod.snd ++ auxiliary).map rootNumber).sum + 1

private def fallbackName (xs : List Declaration) (auxiliary : List ConLeche.Name) (i : Nat) :=
  let bound := nestedNameRoot xs auxiliary
  match nestedSource xs i with
  | none => ConLeche.Name.num .anonymous (bound+1+i)
  | some k => scopeNestedName bound k

private def assigned (xs : List Declaration) (auxiliary : List ConLeche.Name) (i : Nat) :=
  (canonical xs i).filter (fun n => (Reserved.protectedNames ++ auxiliary).contains n)

/-- Keep authenticated reserved and auxiliary names. Put the public members
of nested declarations under one unused root, preserving their suffixes.
Other unpinned indices keep distinct numerical names above that root. -/
def historyNames (xs : List Declaration) (auxiliary : List ConLeche.Name) : Names :=
  ⟨fun i => (assigned xs auxiliary i).getD (fallbackName xs auxiliary i), .num .anonymous⟩

theorem historyNamesPinned (xs : List Declaration) (auxiliary : List ConLeche.Name) {i : Nat} {n : ConLeche.Name}
    (hit : canonical xs i = some n) (keep : n ∈ Reserved.protectedNames ++ auxiliary) :
    (historyNames xs auxiliary).constant i = n  := by
  have found : assigned xs auxiliary i = some n :=
    Option.filter_eq_some_iff.mpr ⟨hit,List.contains_iff_mem.mpr keep⟩
  simp only [historyNames,found,Option.getD_some]

private theorem assignedEntry {xs auxiliary i n} (hit : assigned xs auxiliary i = some n) :
    (i,n) ∈ historyEntries xs := canonicalEntry (Option.filter_eq_some_iff.mp hit).1

private theorem rootBound {xs aux n}
    (mem : n ∈ (historyEntries xs).map Prod.snd ++ aux) :
    rootNumber n < nestedNameRoot xs aux := by
  have le := member_le_sum (List.mem_map_of_mem (f := rootNumber) mem)
  unfold nestedNameRoot
  omega

private theorem fallbackRoot (xs : List Declaration) (aux : List ConLeche.Name) (i : Nat) :
    nestedNameRoot xs aux ≤ rootNumber (fallbackName xs aux i) := by
  unfold fallbackName
  split
  · simp only [rootNumber]; omega
  · simp only [rootNumber_scoped, Nat.le_refl]

/-- Internal names are either top-level numerals or have the common finite root bound. -/
theorem historyNames_rootBound (xs : List Declaration) (aux : List ConLeche.Name) (i : Nat) :
    (∃ j, (historyNames xs aux).constant i = .num .anonymous j) ∨
      rootNumber ((historyNames xs aux).constant i) ≤ nestedNameRoot xs aux := by
  cases h : assigned xs aux i with
  | some name =>
    have mem : name ∈ (historyEntries xs).map Prod.snd ++ aux :=
      List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) (assignedEntry h))
    have bound := rootBound mem
    simp only [historyNames,h,Option.getD_some]
    exact .inr (Nat.le_of_lt bound)
  | none =>
    simp only [historyNames,h,Option.getD_none,fallbackName]
    cases hn : nestedSource xs i with
    | none => exact .inl ⟨_,rfl⟩
    | some name => exact .inr (by rw [rootNumber_scoped]; exact Nat.le_refl _)

/-- The allocated names never use the anonymous name when the base does not. -/
theorem historyNames_ne_anonymous (xs : List Declaration) (aux : List ConLeche.Name)
    (base : ∀ name ∈ aux, name ≠ .anonymous) (i : Nat) :
    (historyNames xs aux).constant i ≠ .anonymous := by
  cases h : assigned xs aux i with
  | some name =>
    have mem := List.contains_iff_mem.mp (Option.filter_eq_some_iff.mp h).2
    have ne : name ≠ .anonymous := by
      rcases List.mem_append.mp mem with hp | ha
      · have checked : Reserved.protectedNames.all (fun n => n != .anonymous) = true := by decide
        exact bne_iff_ne.mp (List.all_eq_true.mp checked name hp)
      · exact base name ha
    simpa only [historyNames,h,Option.getD_some] using ne
  | none =>
    simp only [historyNames,h,Option.getD_none,fallbackName]
    cases hn : nestedSource xs i with
    | none => simp
    | some name => exact scopeNestedName_ne_anon _ _

private theorem fallbackInjective {xs Γ} (h : Admits xs Γ) (aux : List ConLeche.Name)
    {i j : Nat} (same : fallbackName xs aux i = fallbackName xs aux j) : i = j := by
  unfold fallbackName at same
  cases a : nestedSource xs i <;> cases b : nestedSource xs j <;> simp only [a,b] at same
  · have := (ConLeche.Name.num.inj same).2; omega
  · have root := congrArg rootNumber same
    simp only [rootNumber,rootNumber_scoped] at root
    omega
  · have root := congrArg rootNumber same
    simp only [rootNumber,rootNumber_scoped] at root
    omega
  · have eq := scopeNestedName_injective _ same
    exact keyUnique (namesDistinct h) (nestedSource_entry a) (eq.symm ▸ nestedSource_entry b)

theorem historyNamesInjective {xs Γ} (history : Admits xs Γ) (auxiliary : List ConLeche.Name)
    {i j : Nat} (same : (historyNames xs auxiliary).constant i = (historyNames xs auxiliary).constant j) : i = j := by
  have apart {i n k} (hit : assigned xs auxiliary i = some n) : n ≠ fallbackName xs auxiliary k := by
    intro eq
    have mem : n ∈ (historyEntries xs).map Prod.snd ++ auxiliary :=
      List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) (assignedEntry hit))
    have less := rootBound mem
    have le := fallbackRoot xs auxiliary k
    rw [eq] at less
    omega
  change (assigned xs auxiliary i).getD (fallbackName xs auxiliary i) =
    (assigned xs auxiliary j).getD (fallbackName xs auxiliary j) at same
  cases a : assigned xs auxiliary i <;> cases b : assigned xs auxiliary j <;> simp only [a,b,Option.getD_some,Option.getD_none] at same
  · exact fallbackInjective history auxiliary same
  · exact (apart b same.symm).elim
  · exact (apart a same).elim
  · exact keyUnique (namesDistinct history) (assignedEntry a) (assignedEntry (same ▸ b))

theorem historyNamesOnPrefix {xs past Γ} (h : Admits xs Γ) (suffix : past <:+ xs)
    (auxiliary : List ConLeche.Name) {i n} (hit : canonical past i = some n)
    (retain : n ∈ Reserved.protectedNames ++ auxiliary) : (historyNames xs auxiliary).constant i = n :=
  historyNamesPinned xs auxiliary (canonicalSuffix h suffix hit) retain

/-- The common naming also agrees with the fixture translation on each name
found in the auxiliary environment, even inside an earlier prefix. -/
theorem historyNamesAtStored {xs past Γ} (h : Admits xs Γ) (suffix : past <:+ xs)
    (base : ConLeche.Env) {i k} (hit : canonical past i = some k)
    (found : (base.find? k).isSome = true) :
    (historyNames xs (base.consts.map (·.name))).constant i = k := by
  obtain ⟨ci,hc⟩ := Option.isSome_iff_exists.mp found
  exact historyNamesOnPrefix h suffix _ hit (List.mem_append_right _
    (List.mem_map.mpr ⟨ci,ConLeche.Env.find?_mem hc,ConLeche.Env.find?_name hc⟩))

/-- A fallback name has a root larger than every name in the base. -/
private theorem fallbackVacant (xs : List Declaration) (base : ConLeche.Env) (i : Nat) :
    base.find? (fallbackName xs (base.consts.map (·.name)) i) = none := by
  let aux := base.consts.map (·.name)
  cases hit : base.find? (fallbackName xs aux i) with
  | none => rfl
  | some ci =>
    have mem : fallbackName xs aux i ∈ (historyEntries xs).map Prod.snd ++ aux :=
      List.mem_append_right _ (List.mem_map.mpr ⟨ci,ConLeche.Env.find?_mem hit,ConLeche.Env.find?_name hit⟩)
    have less := rootBound mem
    have le := fallbackRoot xs aux i
    omega

/-- An ordinary declaration keeps an authenticated name or allocates a
numerical name outside every auxiliary record. -/
theorem historyNameCases {xs prior d Γ} (h : Admits xs Γ) (suffix : d :: prior <:+ xs)
    {i k} (present : (i,k) ∈ d.constants)
    (ordinary : ∀ p, d ≠ Declaration.nested p) (base : ConLeche.Env) :
    let n := historyNames xs (base.consts.map (·.name))
    (∃ name, canonical (d :: prior) i = some name ∧
      name ∈ Reserved.protectedNames ++ base.consts.map (·.name) ∧ n.constant i = name) ∨
    (∃ j, n.constant i = .num .anonymous j ∧ base.find? (n.constant i) = none) := by
  let aux := base.consts.map (·.name)
  let j := nestedNameRoot xs aux + 1 + i
  cases selected : assigned xs aux i with
  | some name =>
    obtain ⟨hit,mem⟩ := Option.filter_eq_some_iff.mp selected
    have retain := List.contains_iff_mem.mp mem
    exact .inl ⟨name,(canonicalAtPublished h suffix (List.mem_append_left _ present)).symm.trans hit,retain,
      historyNamesPinned xs aux hit retain⟩
  | none =>
    have here : d ∈ xs := suffix.subset (List.mem_cons_self (a := d))
    have miss : nestedSource xs i = none := by
      unfold nestedSource
      rw [ownerAt h here present]
      cases d <;> first | rfl | exact (ordinary _ rfl).elim
    have defn : (historyNames xs aux).constant i = fallbackName xs aux i := by
      simp only [historyNames,selected,Option.getD_none]
    have numeric : (historyNames xs aux).constant i = .num .anonymous j := by
      rw [defn]
      simp only [fallbackName,miss,j]
    exact .inr ⟨j,numeric,defn.symm ▸ fallbackVacant xs base i⟩

private theorem canonicalNested {xs Γ p i k} (h : Admits xs Γ)
    (seen : Declaration.nested p ∈ xs) (present : (i,k) ∈ (Declaration.nested p).constants) :
    canonical xs i = none := by
  obtain ⟨later,prior,eq⟩ := List.mem_iff_append.mp seen
  have suffix : (.nested p :: prior) <:+ xs := ⟨later,eq.symm⟩
  rw [canonicalAtPublished h suffix (List.mem_append_left _ present)]
  cases read : (Declaration.nested p).constants.lookup i with
  | none =>
    have miss := List.lookup_eq_none_iff.mp read _ present
    simp at miss
  | some name => simp [canonical,read]

/-- Every public slot in a nested step keeps its complete source name below
the fresh root of the common history allocation. -/
theorem historyNamesNested {xs Γ p i k} (h : Admits xs Γ)
    (seen : Declaration.nested p ∈ xs) (present : (i,k) ∈ (Declaration.nested p).constants)
    (aux : List ConLeche.Name) :
    (historyNames xs aux).constant i = scopeNestedName (nestedNameRoot xs aux) k := by
  simp [historyNames,assigned,canonicalNested h seen present,fallbackName,nestedSource,ownerAt h seen present]

theorem historyNamesNestedVacant {xs Γ p i k} (h : Admits xs Γ)
    (seen : Declaration.nested p ∈ xs) (present : (i,k) ∈ (Declaration.nested p).constants)
    (base : ConLeche.Env) :
    base.find? ((historyNames xs (base.consts.map (·.name))).constant i) = none := by
  simpa only [historyNames,assigned,canonicalNested h seen present,Option.filter_none,Option.getD_none]
    using fallbackVacant xs base i

/-- The nested namespace is rooted at a positive numeral. The basis names
have no numeric root, independent of the public spelling of the nested name. -/
theorem historyNamesNestedUnreserved {xs Γ p i k} (h : Admits xs Γ)
    (seen : Declaration.nested p ∈ xs) (present : (i,k) ∈ (Declaration.nested p).constants)
    (aux : List ConLeche.Name) :
    ConLeche.reservedBasisNames.contains ((historyNames xs aux).constant i) = false := by
  have zero : ∀ a ∈ ConLeche.reservedBasisNames, rootNumber a = 0 := by decide
  rw [historyNamesNested h seen present aux]
  cases nonres : ConLeche.reservedBasisNames.contains (scopeNestedName (nestedNameRoot xs aux) k)
  · rfl
  · have eq := zero _ (List.contains_iff_mem.mp nonres)
    rw [rootNumber_scoped] at eq
    simp [nestedNameRoot] at eq

/-- The same root keeps the nested recursors off the kernel's reserved recursor names (the literal
guards' slots, the certified `Nat` operations and `Bool`). -/
theorem historyNamesNestedUnreservedRec {xs Γ p i k} (h : Admits xs Γ)
    (seen : Declaration.nested p ∈ xs) (present : (i,k) ∈ (Declaration.nested p).constants)
    (aux : List ConLeche.Name) :
    ConLeche.reservedRecName ((historyNames xs aux).constant i) = false := by
  have zeroLit : ∀ a ∈ ConLeche.litGuardNames, rootNumber a = 0 := by decide
  have zeroOp : ∀ a ∈ ConLeche.natOpNames, rootNumber a = 0 := by decide
  have zeroDiv : ∀ a ∈ ConLeche.natDivModNames, rootNumber a = 0 := by decide
  have zeroBool : rootNumber ConLeche.boolName = 0 ∧ rootNumber ConLeche.boolTrueName = 0 ∧
      rootNumber ConLeche.boolFalseName = 0 := by decide
  rw [historyNamesNested h seen present aux]
  have root : rootNumber (scopeNestedName (nestedNameRoot xs aux) k) ≠ 0 := by
    rw [rootNumber_scoped]; simp [nestedNameRoot]
  generalize scopeNestedName (nestedNameRoot xs aux) k = nm at root
  have hne : ∀ a, rootNumber a = 0 → (nm == a) = false := by
    intro a ha
    cases hb : (nm == a)
    · rfl
    · exact absurd (by rw [beq_iff_eq.mp hb]; exact ha) root
  have c1 : ConLeche.litGuardNames.contains nm = false := by
    cases hc : ConLeche.litGuardNames.contains nm
    · rfl
    · exact absurd (zeroLit nm (List.contains_iff_mem.mp hc)) root
  have c2 : ConLeche.natOpNames.contains nm = false := by
    cases hc : ConLeche.natOpNames.contains nm
    · rfl
    · exact absurd (zeroOp nm (List.contains_iff_mem.mp hc)) root
  have c3 : ConLeche.natDivModNames.contains nm = false := by
    cases hc : ConLeche.natDivModNames.contains nm
    · rfl
    · exact absurd (zeroDiv nm (List.contains_iff_mem.mp hc)) root
  unfold ConLeche.reservedRecName
  rw [c1, c2, c3, hne _ zeroBool.1, hne _ zeroBool.2.1, hne _ zeroBool.2.2]
  rfl

end VLean.TermAdmission
