import Spec.TermAdmission.Strengthened

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families.Nested

/-- In a history with at most one copy at each nested step the pair
comparison introduces no new condition. The raw certificate still
checks the complete discovered copy and the restored publication. -/
theorem singleCopyNestedChecks {xs Γ} (h : Admits xs Γ)
    (single : ∀ p, Declaration.nested p ∈ xs → p.auxiliary.length ≤ 1)
    (readings : ∀ p, Declaration.nested p ∈ xs → PublicReadings p)
    (majors : ∀ p, Declaration.nested p ∈ xs → PublicMajors p) : HasNestedChecks h := by
  induction h with
  | empty => exact .empty
  | point _ names step ih =>
    exact .point (names := names) (step := step)
      (ih (fun p h => single p (.tail _ h)) (fun p h => readings p (.tail _ h))
        (fun p h => majors p (.tail _ h)))
  | quotient _ names step ih =>
    exact .quotient (names := names) (step := step)
      (ih (fun p h => single p (.tail _ h)) (fun p h => readings p (.tail _ h))
        (fun p h => majors p (.tail _ h)))
  | family _ fresh names authentic step ih =>
    exact .family (fresh := fresh) (names := names) (authentic := authentic) (step := step)
      (ih (fun p h => single p (.tail _ h)) (fun p h => readings p (.tail _ h))
        (fun p h => majors p (.tail _ h)))
  | @nested prior after p c shadow layout aux prev sources names privateNames authentic cert ih =>
    apply HasNestedChecks.nested (previous := prev) (sources := sources) (names := names)
      (privateNames := privateNames) (authentic := authentic) (step := cert)
      (ih (fun q h => single q (.tail _ h)) (fun q h => readings q (.tail _ h))
        (fun q h => majors q (.tail _ h)))
      (readings p (.head _)) (majors p (.head _))
    have len : aux.length ≤ 1 := cert.count.1 ▸ single p (.head _)
    intro i j _ _ k₀ lt first second _ _
    have hi := (List.getElem?_eq_some_iff.mp first).1
    have hj := (List.getElem?_eq_some_iff.mp second).1
    omega

end VLean.TermAdmission
