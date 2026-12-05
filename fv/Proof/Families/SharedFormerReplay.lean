import Proof.Families.StageReplays

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model

/-- `Opens.replayFresh` with any number of shared variables: those
variables are supplied, so they are kept by hypothesis rather than read
from the stripped binder. -/
theorem Opens.replayShared {Γ : Context} {ann : Nat → Option Nat} {raw : Bool} {K : Nat → Prop}
    (cl : Locality.Closed Γ.1 Γ.2 K) {t z : Expr} {xs ds : List Expr} {shared : Nat}
    (h : Opens ann Γ raw shared t xs ds z) (ht : Kept K t)
    (previous : ∀ x ∈ xs.take shared, Kept K x) :
    Opens ann (source Γ.1 K,tables Γ.2 K) raw shared t xs ds z ∧ Kept K z := by
  let G : Context := (source Γ.1 K,tables Γ.2 K)
  induction h with
  | nil => exact ⟨.nil _ (by assumption),ht⟩
  | @pi t A X B body z d shared xs ds head strip cv typed fresh scope closed inst tail ih =>
    have replayRed {a b : Expr} (red : Core.Red Γ.1 Γ.2 a b) (ha : Kept K a) :
        Kept K b ∧ Core.Red G.1 G.2 a b :=
      Locality.replayFull true cl (A := K) (fun _ => id) red ha
    have bracket : Kept K (.pi A B) ∧ (t = .pi A B ∨ (raw = false ∧ Core.Red G.1 G.2 t (.pi A B))) := by
      rcases head with e | ⟨rawEq,red⟩
      · exact ⟨e ▸ ht,.inl e⟩
      · obtain ⟨kept,checked⟩ := replayRed red ht
        exact ⟨kept,.inr ⟨rawEq,checked⟩⟩
    have var : Kept K (.fvar d X) := by
      cases shared with
      | zero =>
        exact (strip rfl).subexpression (Kept K) (fun _ _ h => h.1) (fun _ _ h => h.2) bracket.1.1
      | succ k => exact previous _ List.mem_cons_self
    have smaller : ∀ x ∈ xs.take (shared-1), Kept K x := by
      cases shared with
      | zero => simp
      | succ k => exact fun x mem => previous x (List.mem_cons_of_mem _ mem)
    have cv' : Converts G A X := by
      rcases cv with e | h
      · exact .inl e
      · exact .inr (Locality.replayFull true cl (A := K) (fun _ => id) h ⟨bracket.1.1,var⟩).2
    have typed' : A = X ∨ ∃ u, HasSort G X u := by
      rcases typed with e | ⟨u,T,check,red⟩
      · exact .inl e
      · obtain ⟨keep,ck⟩ := Locality.replayFull true cl (A := K) (fun _ => id) check var
        refine .inr ⟨u,T,ck,?_⟩
        rcases red with e | red
        · exact .inl e
        · exact .inr (replayRed red keep).2
    obtain ⟨replayed,last⟩ := ih (Locality.openKept inst bracket.1.2 var) smaller
    exact ⟨.pi bracket.2 strip cv' typed' fresh scope closed inst replayed,last⟩

private theorem typePresentShared {Γ : Context} {n : Names} {E : ConLeche.Env}
    (ag : EnvironmentAgreement Γ.1 n E) (i : Nat) (type : HasType Γ i) :
    (E.find? (n.constant i)).isSome = true := by
  obtain ⟨u,T,q,hit⟩ := type
  obtain ⟨ci,found,_⟩ := ag.typeLookup _ _ _ _ hit
  exact Option.isSome_iff_exists.mpr ⟨ci,found⟩

/-- `replayFormerOpening` with any number of shared variables, each
referring only to constants present before the block. -/
theorem replayFormerOpeningShared {ann : Nat → Option Nat} {Γ : Context} {b : Block} {member : Member} {roles : Roles}
    (fixed : withColumns Γ b roles = Γ) (closed : Closed b.numUniverses member.former.type)
    (formation : ∃ u, HasSort Γ member.former.type u)
    {V : Type _} [ConLeche.SetTheory V] {n E} (m : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    {shifted terminal : Expr} {xs ds : List Expr} {u : Level} {shared : Nat}
    (shift : LInst member.former.type (universes b.numUniverses b.large.toNat) shifted)
    (opening : Opens ann (withTypes Γ b roles b.formers) false shared shifted xs ds terminal)
    (previous : ∀ x ∈ xs.take shared, Kept (fun i => (E.find? (n.constant i)).isSome = true) x)
    (sort : Reduces (withTypes Γ b roles b.formers) terminal (.sort u)) :
    Opens ann Γ false shared shifted xs ds terminal ∧ Reduces Γ terminal (.sort u) ∧
    (∀ a ∈ ds, ∀ l, HasSort (withTypes Γ b roles b.formers) a l → HasSort Γ a l) := by
  let K := fun i => (E.find? (n.constant i)).isSome = true
  let G := withTypes Γ b roles b.formers
  have inside (e) (mem : e ∈ b.formers) : e ∈ b.entries :=
    List.mem_append_left _ (List.mem_append_left _ mem)
  have hidden (e) (mem : e ∈ b.formers) : ¬K e.constant.index := by
    change ¬(E.find? (n.constant e.constant.index)).isSome = true
    simp [fresh e (inside e mem)]
  have formed : Locality.Closed G.1 G.2 K :=
    stageClosed owners scope (typePresentShared ag.environment) (fun _ => id)
      (fun e mem k => (hidden e mem k).elim) ordinary inside
  have restrict : (source G.1 K,tables G.2 K) = Γ := by
    rw [restrictStage owners (typePresentShared ag.environment) (visible := [])
      (fun e => by simp only [List.not_mem_nil,false_iff,not_and]; exact hidden e),columnsFixed fixed]
  have refs : Kept K member.former.type := by
    obtain ⟨u,T,check,_⟩ := formation
    exact resolvedNames n _ id (closedCheckResolves m ag.environment check closed.1)
  have keptShifted := plainKept shift refs
  obtain ⟨opened,kept⟩ := opening.replayShared formed keptShifted previous
  rw [restrict] at opened
  have replayReduces {a b : Expr} (keep : Kept K a) (red : Reduces G a b) : Reduces Γ a b := by
    rcases red with h | h
    · exact .inl h
    · have red := (replayFull true formed (A := K) (fun _ => id) h keep).2
      change Core.Red (source G.1 K) (tables G.2 K) a b at red
      exact .inr ((congrArg Prod.fst restrict) ▸ (congrArg Prod.snd restrict) ▸ red)
  refine ⟨opened,replayReduces kept sort,?_⟩
  intro a mem l hs
  obtain ⟨T,ht,hr⟩ := hs
  have dom := (opening.references formed keptShifted previous).2.1 a mem
  obtain ⟨keep,ck⟩ := replayFull true formed (A := K) (fun _ => id) ht dom
  change Core.Check (source G.1 K) (tables G.2 K) a T at ck
  exact ⟨T,(congrArg Prod.fst restrict) ▸ (congrArg Prod.snd restrict) ▸ ck,replayReduces keep hr⟩

end VLean.Core.Families
