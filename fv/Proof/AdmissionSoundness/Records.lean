import Proof.CoreSoundness.AgreementConstruction
import Spec.AdmissionSoundness.Declarations
import ConLeche.Model.Fold

set_option autoImplicit false

namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.CoreSoundness

def cv (s : Store) (i : Cell) : ConLeche.ConstantVal :=
  ⟨slotNames.constant i.val, formals s i, template s i (s.slot i).ty⟩

@[simp] theorem recordVal (s : Store) (i : Cell) :
    (record s i).toConstantVal = cv s i := by
  simp only [record]
  repeat' split
  all_goals rfl

@[simp] theorem recordName (s : Store) (i : Cell) :
    (record s i).name = slotNames.constant i.val := by
  change (record s i).toConstantVal.name = _
  rw [recordVal]; rfl

theorem formalLength (s : Store) (i : Cell) : (formals s i).length = (s.slot i).u.val := by
  simp [formals]

theorem formalDistinct (s : Store) (i : Cell) : (formals s i).Nodup := by
  apply List.Pairwise.map _ _ List.nodup_range
  intro a b ne eq; exact ne (ConLeche.Name.num.inj eq).2

theorem foundSlot {s : Store} {slots : List Cell} {i : Cell} (mem : i ∈ slots) :
    (target s slots).find? (slotNames.constant i.val) = some (record s i) := by
  induction slots with
  | nil => cases mem
  | cons k ks ih =>
    rw [show target s (k :: ks) = (target s ks).consC (record s k) from rfl,
      ConLeche.Env.consC, ConLeche.Env.find?_cons, recordName]
    split
    · next eq =>
      have : k = i := Fin.ext (ConLeche.Name.num.inj eq).2
      subst k; rfl
    · next ne =>
      exact ih (List.mem_cons.mp mem |>.resolve_left (fun h => ne (h ▸ rfl)))

theorem freshSlot {s : Store} {ks : List Cell} {i : Cell} (fresh : i ∉ ks) :
    (target s ks).find? (record s i).name = none := by
  rw [recordName]
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [show target s (k :: ks) = (target s ks).consC (record s k) from rfl,
      ConLeche.Env.consC, ConLeche.Env.find?_cons, recordName, ite_eq_right]
    · exact ih (fun mem => fresh (List.mem_cons_of_mem k mem))
    · intro eq
      exact fresh (List.mem_cons.mpr (Or.inl (Fin.ext (ConLeche.Name.num.inj eq).2.symm)))

theorem agrees (s : Store) (ks : List Cell) (n : Names) (hn : n.constant = slotNames.constant) :
    EnvironmentAgreement (source s ks) n (target s ks) := by
  have declNames (ps : List ConLeche.Name) : declarationNames n ps = declarationNames slotNames ps := by
    cases n; simp_all [declarationNames, slotNames]
  constructor
  · intro _ _ _ k cls _ _; change 0 = k at cls; omega
  · intro _ _ _ _ h; contradiction
  · intro _ _ _ _ h; contradiction
  · intro _ _ _ h; contradiction
  · rintro _ _ _ _ ⟨h,_⟩; contradiction
  · intro _ _ _ h; contradiction
  · rintro _ _ _ _ ⟨i,hi,rfl,rfl,rfl,rfl⟩
    rw [hn]
    refine ⟨_, foundSlot hi, ?_, ?_, ?_⟩ <;> rw [recordVal]
    · exact formalLength s i
    · exact formalDistinct s i
    · rw [declNames]; rfl
  · rintro _ _ _ _ _ ⟨i,hi,rfl,rfl,rfl,rfl⟩ ⟨k,_,eq,kind,rfl,_⟩ _
    obtain rfl : k = i := Fin.ext eq
    rw [hn]
    refine ⟨cv s k, .abbrev, ?_⟩
    rw [declNames]
    simpa [record, kind, cv, template] using foundSlot (s := s) hi

theorem pointAgreements (s : Store) (ks : List Cell) (n : Names) (hn : n.constant = slotNames.constant) :
    CoreSoundness.Recursive.Agreements (source s ks) Core.RecursorRows.emptyDeclarations n (target s ks) :=
  emptyAgreement (agrees s ks n hn) (fun _ _ _ _ h => h) (fun _ => rfl)

end VLean.AdmissionSoundness
