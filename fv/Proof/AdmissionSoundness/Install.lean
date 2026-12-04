import Proof.AdmissionSoundness.Syntax
import ConLeche.Model.Inductives.BlockFormers

set_option autoImplicit false

namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.CoreSoundness
open ConLeche.Model ConLeche.SetTheory ConLeche.Sem

variable {V : Type _} [ConLeche.SetTheory V] {s : Store} {j : Inputs s}
variable {reserved : ConLeche.Name → Option Value} {b : StoreBuses} {a : Value → List Nat → V}
variable {slots before ks : List Cell} {i : Cell}

private theorem resolvesAppend (s : Store) (pre ks : List Cell) (e : ConLeche.Expr)
    (h : e.constsResolve (target s ks) = true) : e.constsResolve (target s (pre ++ ks)) = true := by
  induction pre with
  | nil => exact h
  | cons _ _ ih => exact ConLeche.Expr.constsResolve_mono ih

structure PointBatch (s : Store) (j : Inputs s) (slots : List Cell) : Prop where
  stored : ∀ i ∈ slots, s.stored .slot i
  distinct : slots.Nodup
  hasBody : ∀ i ∈ slots, (s.slot i).kind ≠ 0 → (s.slot i).hasValue = 1
  checks : ∀ pre i ks, slots = pre ++ i :: ks →
    Typing (source s ks) Core.RecursorRows.emptyDeclarations (s.term (s.slot i).ty) (s.term (s.slot i).value) ((s.slot i).kind ≠ 0)

private def Covered (s : Store) (ks : List Cell) (a : Value → List Nat → V)
    (m : EnvModel V (target s ks)) : Prop :=
  Interprets V s ks a m.M ∧ OffBase (target s ks) m.M ∧ LfpCover m []

private theorem install (valid : s.Valid j reserved b) (batch : PointBatch s j slots)
    (syn : PrefixSyntax s slots)
    (real : RealizesAxioms V s slots a) (parts : slots = before ++ i :: ks)
    (m : EnvModel V (target s ks)) (prefixModel : Covered s ks a m) :
    ∃ m' : EnvModel V (target s (i :: ks)), Covered s (i :: ks) a m' := by
  obtain ⟨values,off,cover⟩ := prefixModel
  let c := s.slot i
  have hi : i ∈ slots := by simp [parts]
  have hiStore := batch.stored i hi
  have has := batch.hasBody i hi
  have st := syntaxAt valid hiStore (.inl rfl) (syn _ i _ parts _ (.inl rfl))
  have sv (h : c.kind ≠ 0) := syntaxAt valid hiStore (.inr ⟨has h,rfl⟩) (syn _ i _ parts _ (.inr ⟨has h,rfl⟩))
  let n := declarationNames slotNames (formals s i)
  have sem := pointSemantics m (pointAgreements s ks n rfl) (batch.checks _ _ _ parts)
    st.fv st.lb (fun h => ⟨(sv h).fv,(sv h).lb⟩)
  let L : List Nat → V := fun vals =>
    if c.kind = 0 then a c.address vals else valueLeaf m.M (formals s i) (template s i c.value) vals
  have fresh := freshSlot (s := s) (i := i) (ks := ks) (by
    have nd := batch.distinct
    rw [parts,List.nodup_append] at nd
    exact (List.nodup_cons.mp nd.2.1).1)
  have hag := agreeOn_MWith (M := m.M) L fresh
  have form : ConstTy (MWith m.M (record s i).name L) (record s i) := by
    apply constTyS_of_rows m fresh
    · rw [recordVal]; exact st.resolves
    · rw [recordVal]
      intro vals len
      let φ := ConLeche.Level.assign (formals s i) vals
      refine ⟨(sem φ).1, ?_⟩
      by_cases h : c.kind = 0
      · simp only [L,h,↓reduceIte]; exact real _ _ _ parts h m values vals len
      · simp only [L,h,↓reduceIte]; exact ((sem φ).2 h).2
  have body : Defn (MWith m.M (record s i).name L) (record s i) := by
    intro cv' v hint he vals
    by_cases hd : c.kind = 1
    · have h : c.kind ≠ 0 := by rw [hd]; decide
      have recEq : record s i = .defnInfo (cv s i) (template s i c.value) .abbrev := by
        change (s.slot i).kind = 1 at hd
        simp [record, c, hd, cv]
      rw [recEq] at he
      cases he
      rw [MWith_self]
      exact ⟨by rw [← eval_congr_M hag _ (sv h).resolves]; simp [L,h,valueLeaf,cv,c],
        (WD_congr_M hag _ (sv h).resolves).mp (((sem _).2 h).1)⟩
    · have h := hd
      change (s.slot i).kind ≠ 1 at h
      simp only [record,h,↓reduceIte] at he
      split at he <;> contradiction
  have hnrec : ∀ cv' mI rP K rs, record s i ≠ .recInfo cv' mI rP K rs := by
    intro _ _ _ _ _; simp only [record]; repeat' split <;> simp
  have hnctor : ∀ cv' np nf T, record s i ≠ .ctorInfo cv' np nf T := by
    intro _ _ _ _; simp only [record]; repeat' split <;> simp
  have hwf : ConLeche.EnvWF ((target s ks).consC (record s i)) := by
    apply ConLeche.EnvWF.cons (ConLeche.litShapeOk_of_not_lit (by rw [recordName]; rfl)) m.wf _
      (.of_not_ind (by intro _ _; simp only [record]; repeat' split <;> simp))
      (.of_not_ctor hnctor) (.of_not_rec hnrec)
    unfold ConLeche.ConstWF
    rw [recordVal]
    refine ⟨st.noFvar, st.levels, ConLeche.Expr.constsResolve_mono st.resolves, st.bound, ?_,
      fun cv' mI rP K rs h => (hnrec cv' mI rP K rs h).elim⟩
    intro cv' value hint he
    simp only [record] at he
    split at he
    · next hd =>
      cases he
      have hv := sv (by change (s.slot i).kind ≠ 0; rw [hd]; decide)
      exact ⟨hv.noFvar,hv.levels,ConLeche.Expr.constsResolve_mono hv.resolves,hv.bound⟩
    · split at he <;> contradiction
  obtain ⟨m',hM,blocks⟩ := harvestCons m L fresh hwf (by rw [recordName]; rfl) hnrec hnctor form body
    (reduceOpsS_cons_fresh m.laws.reduce_ops fresh hag (Or.inr (by rw [recordName]; exact of_decide_eq_false rfl)))
    (ownedLawsS_fresh m fresh hwf (by rw [recordName]; exact of_decide_eq_false rfl)
      (by rw [recordName]; exact of_decide_eq_false rfl) hnrec)
    (consTransport.lfp m fresh hwf hag)
  have hni : ∀ cv' caps, record s i ≠ .indInfo cv' caps := by
    intro _ _; simp only [record]; repeat' split <;> simp
  refine ⟨m', ?_, by rw [hM]; exact offBase_MWith off L,
    cover.consValue fresh blocks hni hnctor⟩
  intro k hk vals
  rw [hM]
  rcases List.mem_cons.mp hk with rfl | mem
  · rw [← recordName, MWith_self]
    by_cases h : c.kind = 0
    · exact (ite_eq_left h).trans (ite_eq_left h).symm
    · rw [ite_eq_right h]
      calc L vals = _ := ite_eq_right h
           _ = _ := eval_congr_M hag _ (sv h).resolves
  · have agree := hag _ (show ((target s ks).find? (slotNames.constant k.val)).isSome = true by
        rw [foundSlot mem]; rfl)
    rw [← agree, values k mem vals]
    split
    · rfl
    · next nonax =>
      obtain ⟨left,right,he⟩ := List.append_of_mem mem
      have part : slots = (before ++ i :: left) ++ k :: right := by simp [parts,he]
      have hks : k ∈ slots := by simp [parts,mem]
      have hv := batch.hasBody k hks nonax
      have res := syn _ k _ part _ (.inr ⟨hv,rfl⟩)
      have inKs : (template s k (s.slot k).value).constsResolve (target s ks) = true := by
        rw [he]
        exact resolvesAppend s left (k :: right) _ (ConLeche.Expr.constsResolve_mono res)
      exact eval_congr_M hag _ inKs

theorem modelOnCovered (valid : s.Valid j reserved b) (batch : PointBatch s j slots)
    (syn : PrefixSyntax s slots) (real : RealizesAxioms V s slots a) :
    ∃ m : EnvModel V (target s slots), Interprets V s slots a m.M ∧
      OffBase (target s slots) m.M ∧ LfpCover m [] := by
  have aux (xs : List Cell) : ∀ pre, slots = pre ++ xs →
      ∃ m : EnvModel V (target s xs), Covered s xs a m := by
    induction xs with
    | nil => exact fun _ _ => ⟨EnvModel.base, (fun _ h => nomatch h), (fun _ _ => rfl),
          lfpCover_empty EnvModel.base_lfpBlocks⟩
    | cons k ks ih =>
      intro pre part
      obtain ⟨m,hm⟩ := ih (pre ++ [k]) (by simpa using part)
      exact install valid batch syn real part m hm
  exact aux slots [] rfl

theorem pointNatFacts (V : Type _) [ConLeche.SetTheory V] (s : Store) (ks : List Cell) :
    NatFacts (target s ks) := by
  apply NatFacts.append (env := ConLeche.Env.empty) (new := ks.map (record s))
    (FoldInv.empty (V := V)).nat (by simp [target, ConLeche.Env.empty])
  rintro _ mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact nat_names_of_unreserved (by rw [recordName]; rfl)

theorem modelOn (valid : s.Valid j reserved b) (batch : PointBatch s j slots)
    (syn : PrefixSyntax s slots) (real : RealizesAxioms V s slots a) :
    ∃ m : EnvModel V (target s slots), Interprets V s slots a m.M := by
  obtain ⟨m,interp,_⟩ := modelOnCovered valid batch syn real
  exact ⟨m,interp⟩

theorem pointModel (valid : s.Valid j reserved b) (trace : PointTrace s j slots)
    (bridge : CoreMessages s j slots) (syn : PrefixSyntax s slots) (real : RealizesAxioms V s slots a) :
    ∃ m : EnvModel V (target s slots), Interprets V s slots a m.M := by
  apply modelOn valid _ syn real
  refine ⟨fun i => (trace.slotsExact i).mpr,trace.distinct,?_,fun _ _ _ => decodePoint valid trace bridge⟩
  intro i hi h
  obtain ⟨_,row⟩ := trace.rows i hi
  exact ((readPoint (trace.ordinary i hi) row).body h).1

end VLean.AdmissionSoundness
