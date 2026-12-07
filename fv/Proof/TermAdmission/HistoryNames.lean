import Spec.TermAdmission.Admitted
import Proof.TermAdmission.Ownership

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness

/-- All indices and source names introduced by a history. -/
def historyEntries (xs : List Point) := xs.map fun d => (d.index,d.name)

private theorem namesDistinct {xs Γ} (h : Admits xs Γ) : ((historyEntries xs).map Prod.snd).Nodup := by
  induction h with
  | empty => exact .nil
  | @point prior before after d previous names step ih =>
    refine .cons ?_ ih
    intro name hit
    have mem : name ∈ prior.map Point.name := by
      simpa only [historyEntries,List.map_map,Function.comp_def] using hit
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact names p hp

private theorem typeAtPublish {Γ : Context} {j ar t v k prim eager elim sp qp i} :
    HasType (publish Γ j ar t v k prim eager elim sp qp) i ↔ HasType Γ i ∨ i = j := by
  constructor
  · rintro ⟨u,T,q,(old | ⟨eq,_,_⟩)⟩
    · exact .inl ⟨u,T,q,old⟩
    · exact .inr eq
  · rintro (⟨u,T,q,old⟩ | rfl)
    · exact ⟨u,T,q,.inl old⟩
    · exact ⟨ar,t,0,.inr ⟨rfl,rfl,rfl⟩⟩

/-- History and type publication assign exactly the same constant indices. -/
theorem typeInHistory {xs Γ} (h : Admits xs Γ) (i : Nat) :
    HasType Γ i ↔ ∃ n, (i,n) ∈ historyEntries xs := by
  induction h with
  | empty => simp [HasType,empty,historyEntries]
  | @point prior before after d prev _ step ih =>
    cases step
    rw [publishPoint_eq,typeAtPublish,ih]
    simp only [historyEntries,List.map_cons,List.mem_cons,exists_or,Prod.mk.injEq,exists_and_left,exists_eq,and_true]
    exact or_comm

private theorem canonicalEntry {xs : List Point} {i : Nat} {n : ConLeche.Name}
    (hit : canonical xs i = some n) : (i,n) ∈ historyEntries xs := by
  induction xs with
  | nil => contradiction
  | cons d xs ih =>
    by_cases same : i = d.index
    · simp only [canonical,same,ite_true,Option.ite_none_right_eq_some] at hit
      exact List.mem_cons.mpr (.inl (Prod.ext same (Option.some.inj hit.2).symm))
    · exact .tail _ (ih (by simpa only [canonical,ite_eq_right same] using hit))

theorem canonicalEarlier {xs Γ} (h : Admits xs Γ) {d : Point} {i n}
    (fresh : Fresh Γ d.index) (hit : canonical xs i = some n) :
    canonical (d :: xs) i = some n := by
  obtain ⟨u,t,q,ty⟩ := (typeInHistory h i).mpr ⟨n,canonicalEntry hit⟩
  have off : i ≠ d.index := fun eq => fresh u t q (eq ▸ ty)
  simpa only [canonical,ite_eq_right off] using hit

/-- Reachability freezes the declaration identity at every prior index. -/
theorem canonicalSuffix {xs past Γ} (h : Admits xs Γ) (suffix : past <:+ xs)
    {i n} (hit : canonical past i = some n) : canonical xs i = some n := by
  induction h with
  | empty => obtain rfl := List.suffix_nil.mp suffix; exact hit
  | @point prior before after d prev _ step ih =>
    rcases List.suffix_cons_iff.mp suffix with rfl | earlier
    · exact hit
    · apply canonicalEarlier prev _ (ih earlier)
      cases step <;> assumption

/-- Even a failed identity comparison is permanent at an allocated index. -/
theorem canonicalAtPublished {xs past Γ} (h : Admits xs Γ) (suffix : past <:+ xs)
    {i k} (present : (i,k) ∈ historyEntries past) : canonical xs i = canonical past i := by
  have one {d : Point} {prior before} (prev : Admits prior before) (suffix : past <:+ prior)
      (fresh : Fresh before d.index) : canonical (d :: prior) i = canonical prior i := by
    obtain ⟨left,rfl⟩ := suffix
    have old : (i,k) ∈ historyEntries (left ++ past) := by
      simpa only [historyEntries,List.map_append] using
        (List.mem_append_right (historyEntries left) present)
    obtain ⟨u,t,q,ty⟩ := (typeInHistory prev i).mpr ⟨k,old⟩
    have off : i ≠ d.index := fun eq => fresh u t q (eq ▸ ty)
    simp only [canonical,ite_eq_right off]
  induction h with
  | empty => obtain rfl := List.suffix_nil.mp suffix; rfl
  | point prev _ step ih =>
    rcases List.suffix_cons_iff.mp suffix with rfl | earlier
    · rfl
    · refine (one prev earlier ?_).trans (ih earlier)
      cases step <;> assumption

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

private def numSuffix : ConLeche.Name → Nat
  | .num _ j => j
  | _ => 0

private def assigned (xs : List Point) (auxiliary : List ConLeche.Name) (i : Nat) :=
  (canonical xs i).filter (fun n => (Reserved.protectedNames ++ auxiliary).contains n)

/-- Keep the authenticated names used by the reserved declarations and their
auxiliaries. All other indices use numerical names above the largest source
or auxiliary numerical suffix. -/
def historyNames (xs : List Point) (auxiliary : List ConLeche.Name) : Names :=
  let names := (historyEntries xs).map Prod.snd ++ auxiliary
  let bound := (names.map numSuffix).sum + 1
  ⟨fun i => (assigned xs auxiliary i).getD (.num .anonymous (bound+i)), .num .anonymous⟩

theorem historyNamesPinned (xs : List Point) (auxiliary : List ConLeche.Name) {i : Nat} {n : ConLeche.Name}
    (hit : canonical xs i = some n) (keep : n ∈ Reserved.protectedNames ++ auxiliary) :
    (historyNames xs auxiliary).constant i = n  := by
  have found : assigned xs auxiliary i = some n :=
    Option.filter_eq_some_iff.mpr ⟨hit,List.contains_iff_mem.mpr keep⟩
  simp only [historyNames,found,Option.getD_some]

private theorem assignedEntry {xs auxiliary i n} (hit : assigned xs auxiliary i = some n) :
    (i,n) ∈ historyEntries xs := canonicalEntry (Option.filter_eq_some_iff.mp hit).1

private theorem suffixBound {ns : List ConLeche.Name} {n : ConLeche.Name} (mem : n ∈ ns) :
    numSuffix n ≤ (ns.map numSuffix).sum := by
  induction ns with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | h <;> simp only [List.map_cons,List.sum_cons]
    · omega
    · have := ih h; omega

theorem historyNamesInjective {xs Γ} (history : Admits xs Γ) (auxiliary : List ConLeche.Name)
    {i j : Nat} (same : (historyNames xs auxiliary).constant i = (historyNames xs auxiliary).constant j) : i = j := by
  let ns := ((historyEntries xs).map Prod.snd ++ auxiliary)
  let bound := (ns.map numSuffix).sum + 1
  have apart {i n k} (hit : assigned xs auxiliary i = some n) : n ≠ .num .anonymous (bound+k) := by
    intro eq
    have mem : n ∈ ns := List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) (assignedEntry hit))
    have less := suffixBound mem
    rw [eq] at less; change (ns.map numSuffix).sum + 1 + k ≤ _ at less; omega
  change (assigned xs auxiliary i).getD (.num .anonymous (bound+i)) = (assigned xs auxiliary j).getD (.num .anonymous (bound+j)) at same
  cases a : assigned xs auxiliary i <;> cases b : assigned xs auxiliary j <;> simp only [a,b,Option.getD_some,Option.getD_none] at same
  · have := (ConLeche.Name.num.inj same).2; omega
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

/-- At each step the common naming either keeps an authenticated name, or
allocates a numerical name outside every auxiliary record. -/
theorem historyNameCases {xs past Γ} (h : Admits xs Γ) (suffix : past <:+ xs)
    {i k} (present : (i,k) ∈ historyEntries past) (base : ConLeche.Env) :
    let n := historyNames xs (base.consts.map (·.name))
    (∃ name, canonical past i = some name ∧
      name ∈ Reserved.protectedNames ++ base.consts.map (·.name) ∧ n.constant i = name) ∨
    (∃ j, n.constant i = .num .anonymous j ∧ base.find? (n.constant i) = none) := by
  let aux := base.consts.map (·.name)
  let ns := (historyEntries xs).map Prod.snd ++ aux
  let j := (ns.map numSuffix).sum + 1 + i
  cases selected : assigned xs aux i with
  | some name =>
    obtain ⟨hit,mem⟩ := Option.filter_eq_some_iff.mp selected
    have retain := List.contains_iff_mem.mp mem
    exact .inl ⟨name,(canonicalAtPublished h suffix present).symm.trans hit,retain,
      historyNamesPinned xs aux hit retain⟩
  | none =>
    have numeric : (historyNames xs aux).constant i = .num .anonymous j := by
      simp only [historyNames,selected,Option.getD_none]; rfl
    refine .inr ⟨j,numeric,?_⟩
    rw [numeric]
    cases hit : base.find? (.num .anonymous j) with
    | none => rfl
    | some ci =>
      have mem : ConLeche.Name.num .anonymous j ∈ ns := List.mem_append_right _
        (List.mem_map.mpr ⟨ci,ConLeche.Env.find?_mem hit,ConLeche.Env.find?_name hit⟩)
      have bound := suffixBound mem
      change (ns.map numSuffix).sum + 1 + i ≤ (ns.map numSuffix).sum at bound
      omega

end VLean.TermAdmission
