import Proof.Families.NestedPublicHeads
import Proof.Families.NestedPublicRowsRename
import Spec.Rules.Families.NestedPublicCertificate
import Proof.Families.NestedCheckedInstall
import Proof.Families.NestedSourceEnv

/-!
# The public records read as the declared public shape

For the public certificate's block, the reader `readBlock` on the public record stream returns the
declared shape: the members, their constructors grouped by result head, the recursors with the
target their major names, the result sort of the first former and the eliminator kind of the first
recursor. The proof reads the literal telescopes and heads of the certificate and no checker run.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedPublicShape
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.CoreSoundness
open VLean.FamilySoundness.NestedPublicBridge (records)

/-- The declared shape at the naming `n`; at `indexNames` it is `PublicCheck.shape`. -/
def shapeAt (n : Names) (p : PublicBlock) (s : ConLeche.Level) : ConLeche.BlockShape :=
  let b := p.original
  let ps := familyFormals b.numUniverses
  let rs := b.recFormals
  { members := b.members.map fun m =>
      { cvT := m.former.translate n ps, declared := m.former.translate n ps,
        nIdx := m.numIndices,
        ctors := m.ctors.map fun k => (k.toConstant.translate n ps, k.numFields) }
    recs := p.recursors.zipIdx.map fun (r, i) =>
      { cvR := r.constant.translate n rs, rP := p.recPrefix, mI := p.recPrefix + r.numIndices,
        tgt := min i b.members.length,
        rules := r.rules.map fun row =>
          { ctor := n.constant row.ctor, nfields := row.numFields, fire := .plain,
            rhs := term (declarationNames n rs) id row.rhs },
        isK := false }
    nP := b.numParams
    elim := if b.large then motiveFormal else .anonymous
    resSort := s
    large := b.large
    isProp := ConLeche.Level.isEquiv s .zero == some true }

theorem shape_eq (p : PublicBlock) (s : ConLeche.Level) :
    PublicCheck.shape p s = shapeAt PublicCheck.indexNames p s := rfl

/-! ## The member counts -/

theorem piBinders_term (nm : Names) :
    ∀ (e : Expr) (ds : List Expr) (leaf : Expr), fieldPiSpine e = (ds, leaf) →
      ConLeche.Expr.piBinders (term nm id e) = (ds.map (term nm id), term nm id leaf)
  | .pi A B, ds, leaf, h => by
    simp only [fieldPiSpine] at h
    cases hB : fieldPiSpine B with
    | mk ds' r =>
      rw [hB] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [term, ConLeche.Expr.piBinders, piBinders_term nm B ds' r hB, List.map_cons]
  | .bvar i, ds, leaf, h | .fvar i t, ds, leaf, h | .sort u, ds, leaf, h | .const c us, ds, leaf, h
  | .app f a, ds, leaf, h | .lam a b, ds, leaf, h | .letE t v b, ds, leaf, h | .proj c i t, ds, leaf, h
  | .natLit k, ds, leaf, h | .strLit k, ds, leaf, h => by
    simp only [fieldPiSpine, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [term, ConLeche.Expr.piBinders]

theorem counts_members (n : Names) (ps : List ConLeche.Name) (np k nC : Nat)
    (names : List ConLeche.Name)
    (rs : List (ConLeche.ConstantVal × Nat × Nat × Bool × List ConLeche.RecRule)) :
    ∀ (ms : List Member) (off : Nat),
      (∀ m ∈ ms, ∃ ds u, fieldPiSpine m.former.type = (ds, .sort u) ∧
        ds.length = np + m.numIndices) →
      ConLeche.blockMemberCounts np k nC names rs off
        (ms.map fun m => m.former.translate n ps) = .ok (ms.map (·.numIndices))
  | [], off, _ => rfl
  | m :: ms, off, h => by
    obtain ⟨ds, u, hs, hl⟩ := h m (List.mem_cons_self ..)
    have hb : ConLeche.Expr.piBinders (m.former.translate n ps).type =
        (ds.map (term (declarationNames n ps) id), .sort (level (declarationNames n ps) u)) := by
      simpa [Constant.translate, term] using piBinders_term (declarationNames n ps) _ ds _ hs
    simp only [List.map_cons, ConLeche.blockMemberCounts, hb, ConLeche.blockCounts, List.length_map]
    have le : np ≤ ds.length := by omega
    simp only [le, ↓reduceIte]
    rw [counts_members n ps np k nC names rs ms (off + 1) (fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))]
    simp only [Except.map, List.cons.injEq, true_and]
    congr 2; omega

/-! ## The eliminator kind -/

theorem formals_nodup' (k : Nat) : (familyFormals k).Nodup :=
  List.Pairwise.map (fun i => ConLeche.Name.num .anonymous i)
    (fun a b h e => h (by simpa using e)) List.nodup_range

theorem formals_length' (k : Nat) : (familyFormals k).length = k := by simp [familyFormals]

theorem large_of_some (b : Block) (e : ConLeche.Name) (relps : List ConLeche.Name)
    (h : b.recFormals = e :: relps)
    (c : (relps == familyFormals b.numUniverses && !(familyFormals b.numUniverses).contains e) = true) :
    b.large = true ∧ e = motiveFormal := by
  unfold Block.recFormals at h
  cases hl : b.large
  · rw [hl] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have len := congrArg List.length h
    simp only [formals_length', List.length_cons] at len
    have := congrArg List.length (beq_iff_eq.mp (Bool.and_eq_true_iff.mp c).1)
    rw [formals_length'] at this
    omega
  · rw [hl] at h
    simp only [↓reduceIte, List.cons.injEq] at h
    exact ⟨rfl, h.1.symm⟩

theorem recFormals_large (b : Block) (hl : b.large = true) :
    b.recFormals = motiveFormal :: familyFormals b.numUniverses ∧
      ((familyFormals b.numUniverses == familyFormals b.numUniverses &&
        !(familyFormals b.numUniverses).contains motiveFormal) = true) := by
  have mem : ¬ motiveFormal ∈ familyFormals b.numUniverses := by
    simp only [familyFormals, List.mem_map, List.mem_range]
    rintro ⟨i, _, e⟩
    simp [motiveFormal] at e
  refine ⟨by unfold Block.recFormals; rw [hl]; rfl, ?_⟩
  simp [mem]

theorem large_read (b : Block) :
    (match b.recFormals with
      | elim :: relps =>
        if relps == familyFormals b.numUniverses && !(familyFormals b.numUniverses).contains elim
        then some elim else none
      | [] => none) = if b.large then some motiveFormal else none := by
  unfold Block.recFormals
  cases hl : b.large
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i elim relps hh
      have len := congrArg List.length hh
      simp only [formals_length', List.length_cons] at len
      have ne : (relps == familyFormals b.numUniverses) = false := by
        cases hb : (relps == familyFormals b.numUniverses)
        · rfl
        · have := congrArg List.length (beq_iff_eq.mp hb)
          rw [formals_length'] at this
          omega
      simp [ne]
    · rfl
  · simp only [↓reduceIte]
    have mem : ¬ motiveFormal ∈ familyFormals b.numUniverses := by
      simp only [familyFormals, List.mem_map, List.mem_range]
      rintro ⟨i, _, e⟩
      simp [motiveFormal] at e
    simp [mem]

/-! ## The target of each recursor -/

theorem recursors_at {p : PublicBlock} {t : Nat} {r : RecursorRecord} (h : p.recursors[t]? = some r) :
    (∃ m, p.original.members[t]? = some m ∧ r.constant = m.recursor ∧ r.numIndices = m.numIndices) ∨
      (p.original.members.length ≤ t ∧ r ∈ p.auxiliary) := by
  unfold PublicBlock.recursors at h
  by_cases lt : t < p.original.members.length
  · left
    rw [List.getElem?_append_left (by simpa using lt), List.getElem?_map] at h
    cases hm : p.original.members[t]? with
    | none => rw [hm] at h; simp at h
    | some m =>
      rw [hm] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨m, rfl, rfl, rfl⟩
  · right
    rw [List.getElem?_append_right (by simpa using lt), List.length_map] at h
    exact ⟨by omega, List.mem_of_getElem? h⟩

theorem recTarget (p : PublicBlock) (n : Names)
    (inj : ∀ i j, n.constant i = n.constant j → i = j)
    (pubNd : (p.original.members.map (·.former.index)).Nodup)
    (origMajor : ∀ (i : Nat) (m : Member), p.original.members[i]? = some m →
      ∃ dom body us, stripP (p.recPrefix + m.numIndices) m.recursor.type = some (.pi dom body) ∧
        headC dom = some (m.former.index, us))
    (auxMajor : ∀ a ∈ p.auxiliary, ∃ dom body idx us,
      stripP (p.recPrefix + a.numIndices) a.constant.type = some (.pi dom body) ∧
        headC dom = some (idx, us) ∧ idx ∉ p.original.members.map (·.former.index))
    {t : Nat} {r : RecursorRecord} (h : p.recursors[t]? = some r) :
    ConLeche.recTargetOf (p.original.members.map fun m => n.constant m.former.index)
      (p.recPrefix + r.numIndices) (r.constant.translate n p.original.recFormals).type =
      min t p.original.members.length := by
  have read {T : Expr} {dom body : Expr} {idx : Nat} {us : List Level} {k : Nat}
      (hs : stripP k T = some (.pi dom body)) (hh : headC dom = some (idx, us)) :
      ConLeche.recTargetOf (p.original.members.map fun m => n.constant m.former.index) k
        (term (declarationNames n p.original.recFormals) id T) =
      ((p.original.members.map fun m => n.constant m.former.index).findIdx? (· == n.constant idx)).getD
        p.original.members.length := by
    obtain ⟨bs, hb⟩ := stripPis_term (declarationNames n p.original.recFormals) _ _ _ hs
    unfold ConLeche.recTargetOf
    simp only [hb, term]
    rw [term_getAppFn _ hh]
    simp
    rfl
  rcases recursors_at h with ⟨m, hm, hc, hi⟩ | ⟨ge, ha⟩
  · obtain ⟨dom, body, us, hs, hh⟩ := origMajor t m hm
    have lt : t < p.original.members.length := (List.getElem?_eq_some_iff.mp hm).1
    simp only [Constant.translate]
    rw [hi, hc]
    rw [read hs hh, findIdx_member n inj _ pubNd t m hm]
    simp [Nat.min_eq_left (Nat.le_of_lt lt)]
  · obtain ⟨dom, body, idx, us, hs, hh, out⟩ := auxMajor r ha
    simp only [Constant.translate]
    rw [read hs hh]
    have none : (p.original.members.map fun m => n.constant m.former.index).findIdx?
        (· == n.constant idx) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro x hx
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      have : m.former.index ≠ idx := fun e => out (e ▸ List.mem_map_of_mem (f := fun x : Member => x.former.index) hm)
      simpa using fun e => this (inj _ _ e)
    rw [none]
    simp [Nat.min_eq_right ge]

/-! ## The reader -/

theorem find_formers (n : Names) (ps : List ConLeche.Name) (ms : List Member) :
    (ms.map fun m => m.former.translate n ps).find? (fun c => c.levelParams != ps) = none := by
  rw [List.find?_eq_none]
  intro x hx
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
  simp [Constant.translate]

theorem find_ctorParams (n : Names) (ps : List ConLeche.Name) (np : Nat) (ms : List Member) :
    (ms.flatMap fun m => m.ctors.map fun c => (c.toConstant.translate n ps, np, c.numFields)).find?
      (fun c => c.snd.fst != np) = none := by
  rw [List.find?_eq_none]
  intro x hx
  obtain ⟨m, _, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
  simp

theorem find_ctorLps (n : Names) (ps : List ConLeche.Name) (np : Nat) (ms : List Member) :
    (ms.flatMap fun m => m.ctors.map fun c => (c.toConstant.translate n ps, np, c.numFields)).find?
      (fun c => c.fst.levelParams != ps) = none := by
  rw [List.find?_eq_none]
  intro x hx
  obtain ⟨m, _, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
  simp [Constant.translate]

theorem zip3_map {α β γ δ ε : Type} (f : α → β) (g : α → γ) (h : α → δ) (k : (β × γ) × δ → ε) :
    ∀ l : List α, (((l.map f).zip (l.map g)).zip (l.map h)).map k = l.map fun x => k ((f x, g x), h x)
  | [] => rfl
  | x :: l => by simp [zip3_map f g h k l]

theorem groups_members (p : PublicBlock) (n : Names)
    (inj : ∀ i j, n.constant i = n.constant j → i = j)
    (pubNd : (p.original.members.map (·.former.index)).Nodup)
    (heads : ∀ (i j : Nat) (m : Member) (ctor : Constructor),
      p.original.members[i]? = some m → m.ctors[j]? = some ctor →
      hdC (p.original.numParams + ctor.numFields) ctor.type =
        some (m.former.index, universes p.original.numUniverses 0)) :
    ConLeche.blockGroups (p.original.members.map fun m => n.constant m.former.index)
      (familyFormals p.original.numUniverses) p.original.numParams p.original.members.length
      ((p.original.members.flatMap fun m => m.ctors.map fun c =>
        (c.toConstant.translate n (familyFormals p.original.numUniverses), p.original.numParams,
          c.numFields)).map fun c => (c.1, c.2.2)) =
    p.original.members.map fun m => m.ctors.map fun d =>
      (d.toConstant.translate n (familyFormals p.original.numUniverses), d.numFields) := by
  have flat : ((p.original.members.flatMap fun m => m.ctors.map fun c =>
        (c.toConstant.translate n (familyFormals p.original.numUniverses), p.original.numParams,
          c.numFields)).map fun c => (c.1, c.2.2)) =
      p.original.members.flatMap fun m => m.ctors.map fun d =>
        (d.toConstant.translate n (familyFormals p.original.numUniverses), d.numFields) := by
    simp [List.map_flatMap, List.map_map, Function.comp_def]
  rw [flat]
  have hq : ∀ (i : Nat) (a : Member), p.original.members[i]? = some a → ∀ x ∈ (a.ctors.map fun d =>
        (d.toConstant.translate n (familyFormals p.original.numUniverses), d.numFields)),
      ConLeche.ctorMember? (p.original.members.map fun m => n.constant m.former.index)
        (familyFormals p.original.numUniverses) p.original.numParams x = some (0 + i) := by
    intro i a ha x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hd
    rw [Nat.zero_add]
    exact ctorMember_of_head n inj p.original.members pubNd _ _ ha (heads i j a d ha hj)
  unfold ConLeche.blockGroups
  split
  · next h1 =>
    have : p.original.members.length = 1 := by simpa using h1
    obtain ⟨m1, hm1⟩ := List.length_eq_one_iff.mp this
    rw [hm1]; simp
  · next h1 =>
    apply List.ext_getElem
    · simp
    · intro m h2 h3
      simp only [List.getElem_map, List.getElem_range]
      have h4 : m < p.original.members.length := by simpa using h3
      have hmem' : p.original.members[m]? = some p.original.members[m] := List.getElem?_eq_getElem h4
      have := filter_group (fun a : Member => a.ctors.map fun d =>
        (d.toConstant.translate n (familyFormals p.original.numUniverses), d.numFields))
        (fun x => ConLeche.ctorMember? (p.original.members.map fun m => n.constant m.former.index)
          (familyFormals p.original.numUniverses) p.original.numParams x) p.original.members 0 hq m _ hmem'
      rw [Nat.zero_add] at this
      exact this

theorem members_eq (p : PublicBlock) (n : Names)
    (inj : ∀ i j, n.constant i = n.constant j → i = j)
    (pubNd : (p.original.members.map (·.former.index)).Nodup)
    (heads : ∀ (i j : Nat) (m : Member) (ctor : Constructor),
      p.original.members[i]? = some m → m.ctors[j]? = some ctor →
      hdC (p.original.numParams + ctor.numFields) ctor.type =
        some (m.former.index, universes p.original.numUniverses 0)) :
    (((p.original.members.map fun m => m.former.translate n (familyFormals p.original.numUniverses)).zip
        (p.original.members.map (·.numIndices))).zip
      (ConLeche.blockGroups
        ((p.original.members.map fun m => m.former.translate n (familyFormals p.original.numUniverses)).map
          (·.name))
        (familyFormals p.original.numUniverses) p.original.numParams
        (p.original.members.map fun m => m.former.translate n (familyFormals p.original.numUniverses)).length
        ((p.original.members.flatMap fun m => m.ctors.map fun c =>
          (c.toConstant.translate n (familyFormals p.original.numUniverses), p.original.numParams,
            c.numFields)).map fun c => (c.1, c.2.2)))).map
      (fun a => ({ cvT := a.1.1, declared := a.1.1, nIdx := a.1.2, ctors := a.2 } : ConLeche.MemberShape)) =
    p.original.members.map fun m =>
      { cvT := m.former.translate n (familyFormals p.original.numUniverses),
        declared := m.former.translate n (familyFormals p.original.numUniverses),
        nIdx := m.numIndices,
        ctors := m.ctors.map fun k => (k.toConstant.translate n (familyFormals p.original.numUniverses),
          k.numFields) } := by
  have G := groups_members p n inj pubNd heads
  have names : (p.original.members.map fun m => m.former.translate n (familyFormals p.original.numUniverses)).map
      (·.name) = p.original.members.map fun m => n.constant m.former.index := by
    simp [List.map_map, Function.comp_def, Constant.translate]
  rw [names, List.length_map, G]
  exact zip3_map (fun m : Member => m.former.translate n (familyFormals p.original.numUniverses))
    (·.numIndices) (fun m : Member => m.ctors.map fun d =>
      (d.toConstant.translate n (familyFormals p.original.numUniverses), d.numFields))
    (fun a => ({ cvT := a.1.1, declared := a.1.1, nIdx := a.1.2, ctors := a.2 } : ConLeche.MemberShape))
    p.original.members

theorem recs_eq (p : PublicBlock) (n : Names)
    (inj : ∀ i j, n.constant i = n.constant j → i = j)
    (pubNd : (p.original.members.map (·.former.index)).Nodup)
    (origMajor : ∀ (i : Nat) (m : Member), p.original.members[i]? = some m →
      ∃ dom body us, stripP (p.recPrefix + m.numIndices) m.recursor.type = some (.pi dom body) ∧
        headC dom = some (m.former.index, us))
    (auxMajor : ∀ a ∈ p.auxiliary, ∃ dom body idx us,
      stripP (p.recPrefix + a.numIndices) a.constant.type = some (.pi dom body) ∧
        headC dom = some (idx, us) ∧ idx ∉ p.original.members.map (·.former.index)) :
    (p.recursors.map fun r => (r.constant.translate n p.original.recFormals, p.recPrefix + r.numIndices,
        p.recPrefix, false, r.rules.map fun row =>
          ({ ctor := n.constant row.ctor, nfields := row.numFields, fire := .plain,
             rhs := term (declarationNames n p.original.recFormals) id row.rhs } : ConLeche.RecRule))).map
      (fun r => ({ cvR := r.fst, rP := r.snd.snd.fst, mI := r.snd.fst,
                   tgt := ConLeche.recTargetOf
                     ((p.original.members.map fun m =>
                       m.former.translate n (familyFormals p.original.numUniverses)).map (·.name))
                     r.snd.fst r.fst.type,
                   rules := r.snd.snd.snd.snd, isK := r.snd.snd.snd.fst } : ConLeche.RecShape)) =
    p.recursors.zipIdx.map fun x =>
      { cvR := x.1.constant.translate n p.original.recFormals, rP := p.recPrefix,
        mI := p.recPrefix + x.1.numIndices, tgt := min x.2 p.original.members.length,
        rules := x.1.rules.map fun row =>
          { ctor := n.constant row.ctor, nfields := row.numFields, fire := .plain,
            rhs := term (declarationNames n p.original.recFormals) id row.rhs },
        isK := false } := by
  have names : (p.original.members.map fun m => m.former.translate n (familyFormals p.original.numUniverses)).map
      (·.name) = p.original.members.map fun m => n.constant m.former.index := by
    simp [List.map_map, Function.comp_def, Constant.translate]
  rw [names]
  apply List.ext_getElem?
  intro t
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_map, List.getElem?_zipIdx]
  cases h : p.recursors[t]? with
  | none => simp
  | some r =>
    have tgt := recTarget p n inj pubNd origMajor auxMajor h
    simp only [Option.map_some, Option.some.injEq, Nat.zero_add]
    simp only [tgt]

theorem counts_cons (n : Names) (ps : List ConLeche.Name) (np k nC : Nat) (names : List ConLeche.Name)
    (rs : List (ConLeche.ConstantVal × Nat × Nat × Bool × List ConLeche.RecRule)) (m0 : Member)
    (ms : List Member)
    (h : ∀ m ∈ m0 :: ms, ∃ ds u, fieldPiSpine m.former.type = (ds, .sort u) ∧
      ds.length = np + m.numIndices) :
    ConLeche.blockMemberCounts np k nC names rs 0
      (m0.former.translate n ps :: ms.map fun m => m.former.translate n ps) =
        .ok (m0.numIndices :: ms.map (·.numIndices)) :=
  counts_members n ps np k nC names rs (m0 :: ms) 0 h

theorem readBlock_public (p : PublicBlock) (n : Names)
    (inj : ∀ i j, n.constant i = n.constant j → i = j) (s : ConLeche.Level)
    (pubNd : (p.original.members.map (·.former.index)).Nodup)
    (m0 : Member) (ms : List Member) (hm : p.original.members = m0 :: ms)
    (telescopes : ∀ m ∈ p.original.members, ∃ ds u, fieldPiSpine m.former.type = (ds, .sort u) ∧
      ds.length = p.original.numParams + m.numIndices)
    (sortOf : ∃ ds, ConLeche.Expr.stripPis (p.original.numParams + m0.numIndices)
      (m0.former.translate n (familyFormals p.original.numUniverses)).type = some (ds, .sort s))
    (heads : ∀ (i j : Nat) (m : Member) (ctor : Constructor),
      p.original.members[i]? = some m → m.ctors[j]? = some ctor →
      hdC (p.original.numParams + ctor.numFields) ctor.type =
        some (m.former.index, universes p.original.numUniverses 0))
    (origMajor : ∀ (i : Nat) (m : Member), p.original.members[i]? = some m →
      ∃ dom body us, stripP (p.recPrefix + m.numIndices) m.recursor.type = some (.pi dom body) ∧
        headC dom = some (m.former.index, us))
    (auxMajor : ∀ a ∈ p.auxiliary, ∃ dom body idx us,
      stripP (p.recPrefix + a.numIndices) a.constant.type = some (.pi dom body) ∧
        headC dom = some (idx, us) ∧ idx ∉ p.original.members.map (·.former.index)) :
    ConLeche.readBlock p.original.numParams (records p n) = .ok (shapeAt n p s) := by
  obtain ⟨R0, R', hR⟩ : ∃ R0 R', p.recursors = R0 :: R' := by
    cases h : p.recursors with
    | nil => simp [PublicBlock.recursors, hm] at h
    | cons R0 R' => exact ⟨R0, R', rfl⟩
  have tele := telescopes
  rw [hm] at tele
  unfold ConLeche.readBlock
  rw [VLean.FamilySoundness.NestedCheckedInstall.split_records, hR, hm]
  simp only [List.map_cons, List.flatMap_cons]
  rw [counts_cons n _ _ _ _ _ _ m0 ms tele]
  have f1 : List.find? (fun c => c.levelParams != (m0.former.translate n (familyFormals p.original.numUniverses)).levelParams)
      (m0.former.translate n (familyFormals p.original.numUniverses) ::
        ms.map fun m => m.former.translate n (familyFormals p.original.numUniverses)) = none :=
    find_formers n (familyFormals p.original.numUniverses) (m0 :: ms)
  have f2 : List.find? (fun c => c.snd.fst != p.original.numParams)
      ((m0.ctors.map fun c => (c.toConstant.translate n (familyFormals p.original.numUniverses),
          p.original.numParams, c.numFields)) ++
        ms.flatMap fun m => m.ctors.map fun c => (c.toConstant.translate n (familyFormals p.original.numUniverses),
          p.original.numParams, c.numFields)) = none :=
    find_ctorParams n (familyFormals p.original.numUniverses) p.original.numParams (m0 :: ms)
  have f3 : List.find? (fun c => c.fst.levelParams != (m0.former.translate n (familyFormals p.original.numUniverses)).levelParams)
      ((m0.ctors.map fun c => (c.toConstant.translate n (familyFormals p.original.numUniverses),
          p.original.numParams, c.numFields)) ++
        ms.flatMap fun m => m.ctors.map fun c => (c.toConstant.translate n (familyFormals p.original.numUniverses),
          p.original.numParams, c.numFields)) = none :=
    find_ctorLps n (familyFormals p.original.numUniverses) p.original.numParams (m0 :: ms)
  rw [f1, f2, f3]
  generalize hlps : (m0.former.translate n (familyFormals p.original.numUniverses)).levelParams = lps
  generalize hrlps : (R0.constant.translate n p.original.recFormals).levelParams = rlps
  have e1 : lps = familyFormals p.original.numUniverses := hlps.symm
  have e2 : rlps = p.original.recFormals := hrlps.symm
  subst e1 e2
  dsimp only
  split
  · rename_i elim heq
    have ex : p.original.large = true ∧ elim = motiveFormal := by
      split at heq
      · rename_i e relps hh
        split at heq
        · rename_i hc
          simp only [Option.some.injEq] at heq
          subst heq
          exact large_of_some _ _ _ hh hc
        · simp at heq
      · simp at heq
    obtain ⟨hl, rfl⟩ := ex
    congr 1
    simp only [shapeAt, hl, hm, hR, ite_true, ConLeche.BlockShape.mk.injEq]
    have H1 := members_eq p n inj pubNd heads
    have H2 := recs_eq p n inj pubNd origMajor auxMajor
    rw [hm] at H1
    rw [hR, hm] at H2
    obtain ⟨ds, hds⟩ := sortOf
    refine ⟨H1, H2, trivial, trivial, ?_, trivial, ?_⟩
    · simp only [List.headD_cons, hds]
    · simp only [List.headD_cons, hds]
  · rename_i heq
    have ex : p.original.large = false := by
      cases hl : p.original.large
      · rfl
      · exfalso
        obtain ⟨h1, h2⟩ := recFormals_large p.original hl
        split at heq
        · rename_i e relps hh
          rw [h1] at hh
          simp only [List.cons.injEq] at hh
          obtain ⟨rfl, rfl⟩ := hh
          split at heq
          · simp at heq
          · rename_i hc; exact hc h2
        · rename_i hh
          rw [h1] at hh
          cases hh
    congr 1
    simp only [shapeAt, ex, hm, hR, Bool.false_eq_true, ↓reduceIte, ConLeche.BlockShape.mk.injEq]
    have H1 := members_eq p n inj pubNd heads
    have H2 := recs_eq p n inj pubNd origMajor auxMajor
    rw [hm] at H1
    rw [hR, hm] at H2
    obtain ⟨ds, hds⟩ := sortOf
    refine ⟨H1, H2, trivial, trivial, ?_, trivial, ?_⟩
    · simp only [List.headD_cons, hds]
    · simp only [List.headD_cons, hds]

/-! ## From the public certificate -/

/-- A field's `Π` spine translates to a `∀` telescope of the same length. -/
theorem stripPis_spine (nm : Names) :
    ∀ (e : Expr) {tele : List Expr} {leaf : Expr}, fieldPiSpine e = (tele, leaf) →
      (term nm id e).stripPis tele.length = some (tele.map (term nm id), term nm id leaf)
  | .pi A B, tele, leaf, h => by
    simp only [fieldPiSpine, Prod.mk.injEq] at h
    cases hB : fieldPiSpine B with
    | mk ds r =>
      rw [hB] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := stripPis_spine nm B hB
      simp [term, ConLeche.Expr.stripPis, this]
  | .bvar _, tele, leaf, h | .fvar _ _, tele, leaf, h | .sort _, tele, leaf, h
  | .const _ _, tele, leaf, h | .app _ _, tele, leaf, h | .lam _ _, tele, leaf, h
  | .letE _ _ _, tele, leaf, h | .proj _ _ _, tele, leaf, h | .natLit _, tele, leaf, h
  | .strLit _, tele, leaf, h => by
    simp only [fieldPiSpine, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [ConLeche.Expr.stripPis]

theorem stripP_of_piTail {t : Expr} {k : Nat} {body : Expr} (h : PiTail t k body) :
    stripP k t = some body := by
  induction h with
  | pi_tail_nil t => rfl
  | pi_tail_step a b tail n prev ih => simpa [stripP] using ih

theorem level_names (a b : Names) (h : ∀ i, a.levelParam i = b.levelParam i) (u : Level) :
    level a u = level b u := by
  induction u <;> simp_all [level]

theorem formerNodup {roles groups before p src w after}
    (cert : PublicCheck.PublicCertificate roles groups before p src w after) :
    (p.original.members.map (·.former.index)).Nodup := by
  have h1 := (List.nodup_append.mp (by
    have := cert.fresh.1
    simpa only [PublicBlock.constants, List.map_append, List.map_map, Function.comp_def] using this)).1
  unfold Block.entries at h1
  simp only [List.map_append, List.map_map, Function.comp_def] at h1
  have := (List.nodup_append.mp (List.nodup_append.mp h1).1).1
  rwa [show (p.original.formers.map fun x => x.constant.index) =
    p.original.members.map (·.former.index) from formers_index p.original] at this

/-- **The public records read as the declared shape**, at any injective naming. -/
theorem readBlock_certificate {roles groups before p src w after}
    (cert : PublicCheck.PublicCertificate roles groups before p src w after) (n : Names)
    (inj : ∀ i j, n.constant i = n.constant j → i = j) :
    ConLeche.readBlock p.original.numParams (records p n) = .ok (shapeAt n p w.sort) := by
  obtain ⟨m0, ms, hm⟩ : ∃ m0 ms, p.original.members = m0 :: ms := by
    cases h : p.original.members with
    | nil => exact absurd h cert.originals
    | cons a b => exact ⟨a, b, rfl⟩
  have m0mem : m0 ∈ p.original.members := by rw [hm]; exact List.mem_cons_self ..
  refine readBlock_public p n inj w.sort (formerNodup cert) m0 ms hm cert.formerTelescopes ?_ ?_ ?_ ?_
  · -- the result sort
    obtain ⟨ds, u, hs, hl⟩ := cert.formerTelescopes m0 m0mem
    have inShape : (⟨(PublicCheck.encodeConstant (PublicCheck.formals p.original.numUniverses) m0.former),
        PublicCheck.encodeConstant (PublicCheck.formals p.original.numUniverses) m0.former, m0.numIndices,
        m0.ctors.map fun k => (PublicCheck.encodeConstant (PublicCheck.formals p.original.numUniverses) k.toConstant,
          k.numFields)⟩ : ConLeche.MemberShape) ∈ (PublicCheck.shape p w.sort).members := by
      simp only [PublicCheck.shape, hm, List.map_cons]
      exact List.mem_cons_self ..
    obtain ⟨ds', hds'⟩ := cert.formersSort _ inShape
    have pos := stripPis_spine (declarationNames PublicCheck.indexNames (PublicCheck.formals p.original.numUniverses))
      m0.former.type hs
    have hds'' : ConLeche.Expr.stripPis (p.original.numParams + m0.numIndices)
        (PublicCheck.encodeConstant (PublicCheck.formals p.original.numUniverses) m0.former).type =
        some (ds', .sort w.sort) := hds'
    have e1 : (PublicCheck.encodeConstant (PublicCheck.formals p.original.numUniverses) m0.former).type =
        term (declarationNames PublicCheck.indexNames (PublicCheck.formals p.original.numUniverses)) id m0.former.type := rfl
    rw [e1, ← hl, pos] at hds''
    simp only [Option.some.injEq, Prod.mk.injEq] at hds''
    have sortEq : w.sort = level (declarationNames n (familyFormals p.original.numUniverses)) u := by
      have := hds''.2
      simp only [term, ConLeche.Expr.sort.injEq] at this
      rw [← this]
      exact level_names (declarationNames PublicCheck.indexNames (PublicCheck.formals p.original.numUniverses))
        (declarationNames n (familyFormals p.original.numUniverses)) (fun i => rfl) u
    have mine := stripPis_spine (declarationNames n (familyFormals p.original.numUniverses)) m0.former.type hs
    refine ⟨ds.map (term (declarationNames n (familyFormals p.original.numUniverses)) id), ?_⟩
    rw [sortEq, ← hl]
    exact mine
  · intro i j m d hi hj
    obtain ⟨body, args, hp, hsp⟩ := cert.ctorHeads m (List.mem_of_getElem? hi) d (List.mem_of_getElem? hj)
    have strip := stripP_of_piTail hp
    unfold hdC
    rw [strip]
    exact headC_of_spine hsp rfl
  · intro i m hi
    obtain ⟨dom, body, args, hp, hsp, -⟩ := cert.originalMajors m (List.mem_of_getElem? hi)
    exact ⟨dom, body, _, stripP_of_piTail hp, headC_of_spine hsp rfl⟩
  · intro a ha
    obtain ⟨g, -, m, -, dom, body, us, args, hp, hsp, out, -⟩ := cert.auxRules a ha
    exact ⟨dom, body, m.former.index, us, stripP_of_piTail hp, headC_of_spine hsp rfl, out⟩

/-- The positional reading: the public records at `indexNames` read as the certificate's shape. -/
theorem readBlock_positional {roles groups before p src w after}
    (cert : PublicCheck.PublicCertificate roles groups before p src w after) :
    ConLeche.readBlock p.original.numParams (records p PublicCheck.indexNames) =
      .ok (PublicCheck.shape p w.sort) := by
  rw [shape_eq]
  exact readBlock_certificate cert PublicCheck.indexNames (fun i j h => by
    simpa [PublicCheck.indexNames] using h)

/-- The shape at a naming is the positional shape renamed by any map sending each raw slot's
positional name to the slot's name there. -/
theorem shapeAt_rename (p : PublicBlock) (n : Names) (s : ConLeche.Level)
    (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ c, r (PublicCheck.indexNames.constant c) = n.constant c) :
    VLean.FamilySoundness.NestedPublicRowsRename.renameBlockShape r (PublicCheck.shape p s) =
      shapeAt n p s := by
  have rt := fun (ps : List ConLeche.Name) (t : Expr) =>
    VLean.FamilySoundness.NestedSourceEnv.rename_term r PublicCheck.indexNames n hr ps t
  simp only [PublicCheck.shape, VLean.FamilySoundness.NestedPublicRowsRename.renameBlockShape,
    VLean.FamilySoundness.NestedPublicRowsRename.renameMemberShape,
    VLean.FamilySoundness.NestedPublicRowsRename.renameRecShape, shapeAt, List.map_map,
    Function.comp_def]
  have c1 : ∀ (ps : List ConLeche.Name) (c : Constant),
      VLean.TermAdmission.PublicRename.renameConstantVal r id (PublicCheck.encodeConstant ps c) =
        c.translate n ps := by
    intro ps c
    simp [VLean.TermAdmission.PublicRename.renameConstantVal, PublicCheck.encodeConstant,
      PublicCheck.encode, Constant.translate, hr, rt]
  have c2 : ∀ (ps : List ConLeche.Name) (row : RuleRecord),
      VLean.TermAdmission.PublicRename.renameRecRule r id
        { ctor := PublicCheck.indexNames.constant row.ctor, nfields := row.numFields,
          fire := ConLeche.RecRuleFire.plain, rhs := PublicCheck.encode ps row.rhs } =
        { ctor := n.constant row.ctor, nfields := row.numFields, fire := ConLeche.RecRuleFire.plain,
          rhs := term (declarationNames n ps) id row.rhs } := by
    intro ps row
    simp [VLean.TermAdmission.PublicRename.renameRecRule, VLean.TermAdmission.PublicRename.renameRecRuleFire,
      PublicCheck.encode, hr, rt]
  simp only [c1, c2]
  rfl

/-- **The public records at any injective naming read as the renamed declared shape.** -/
theorem readBlock_renamed {roles groups before p src w after}
    (cert : PublicCheck.PublicCertificate roles groups before p src w after) (n : Names)
    (inj : ∀ i j, n.constant i = n.constant j → i = j) (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ c, r (PublicCheck.indexNames.constant c) = n.constant c) :
    ConLeche.readBlock p.original.numParams (records p n) =
      .ok (VLean.FamilySoundness.NestedPublicRowsRename.renameBlockShape r (PublicCheck.shape p w.sort)) := by
  rw [shapeAt_rename p n w.sort r hr]
  exact readBlock_certificate cert n inj

end VLean.FamilySoundness.NestedPublicShape
