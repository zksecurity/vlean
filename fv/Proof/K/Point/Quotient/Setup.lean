import Proof.K.Point.Quotient.Rows
import Proof.K.LevelHash.Digest

/-! Read the five pinned types by replaying the expression and universe
nodes of the generated setup DAG. An address inside a constant is read with
the same slot assignment as the row's unit address requests. -/

set_option autoImplicit false
namespace VLean.K.Point.Quotient

open Swirl J0 ExportCore Core.Admission.QuotientPackage
open Expressions (References Reads)

variable {arena : Nat → Vector F 8} {params : Array F} {log : Log}

local notation "digestOf" n => Vector.toList (arena n)

set_option maxRecDepth 20000

theorem member_address (replay : SetupReplay arena params log) (i : Fin 4) :
    paramDigest params (memberPin i) = paramDigest params (1712 + 80 * i.val) := by
  fin_cases i
  · exact (root_digest replay (i := 87) (node := 8721) (by rfl)).trans
      (root_digest replay (i := 107) (node := 8721) (by rfl)).symm
  · exact (root_digest replay (i := 89) (node := 8724) (by rfl)).trans
      (root_digest replay (i := 112) (node := 8724) (by rfl)).symm
  · exact (root_digest replay (i := 91) (node := 8728) (by rfl)).trans
      (root_digest replay (i := 117) (node := 8728) (by rfl)).symm
  · exact (root_digest replay (i := 93) (node := 8732) (by rfl)).trans
      (root_digest replay (i := 122) (node := 8732) (by rfl)).symm

private theorem edge (replay : SetupReplay arena params log) (out left right : Nat)
    (atStep : SetupData.steps[out - 459]? = some (left, right)) (nonliteral : 459 ≤ out) :
    (⟨digestOf left, digestOf right, digestOf out⟩ : Call) ∈ log := by
  have logged := replay.step _ _ _ atStep
  rw [show SetupData.literals.size = 459 by rfl, Nat.add_sub_of_le nonliteral] at logged
  exact logged

private theorem start (replay : SetupReplay arena params log) (out literal : Nat)
    (value : Vector F 8) (atLiteral : SetupData.literals[literal]? = some value)
    (atStep : SetupData.steps[out - 459]? = some (0, literal)) (nonliteral : 459 ≤ out) :
    (⟨zero, value.toList, digestOf out⟩ : Call) ∈ log := by
  have logged := edge replay out 0 literal atStep nonliteral
  rw [replay.literal _ _ (by rfl : SetupData.literals[0]? = some #v[0,0,0,0,0,0,0,0]),
    replay.literal _ _ atLiteral] at logged
  exact logged

-- Reduce through the chunks, without evaluating the entire flattened array.
local macro "setup_edge" : tactic =>
  `(tactic| (rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]; rfl))

set_option maxHeartbeats 2500000 in
private theorem type_nodes (replay : SetupReplay arena params log) (good : ¬Bad log)
    (slot : Digest → Nat) (refs : Expressions.References)
    (slotRead : refs.slot = slot) (levelRead : refs.level = LevelHash.readLevel log)
    (levelsRead : refs.levels = LevelHash.readLevels log) :
    Reads log refs (digestOf 3004) eqType ∧
    Reads log refs (digestOf 9657) (template (slot (digestOf 3071)) (slot (digestOf 8721)) (slot (digestOf 8724)) .former) ∧
    Reads log refs (digestOf 9668) (template (slot (digestOf 3071)) (slot (digestOf 8721)) (slot (digestOf 8724)) .ctor) ∧
    Reads log refs (digestOf 9693) (template (slot (digestOf 3071)) (slot (digestOf 8721)) (slot (digestOf 8724)) .lift) ∧
    Reads log refs (digestOf 9721) (template (slot (digestOf 3071)) (slot (digestOf 8721)) (slot (digestOf 8724)) .ind) := by
  have step (out left right : Nat) (atStep : SetupData.steps[out - 459]? = some (left, right))
      (nonliteral : 459 ≤ out := by decide) := edge replay out left right atStep nonliteral
  have bvar0 : Reads log refs (digestOf 547) (.bvar 0) :=
    Reads.bvar (s := 0) good (.step (start replay 547 51 _ rfl (by setup_edge) (by decide)) .done)
  have bvar1 : Reads log refs (digestOf 564) (.bvar 1) :=
    Reads.bvar (s := 1) good (.step (start replay 564 56 _ rfl (by setup_edge) (by decide)) .done)
  have bvar2 : Reads log refs (digestOf 554) (.bvar 2) :=
    Reads.bvar (s := 2) good (.step (start replay 554 53 _ rfl (by setup_edge) (by decide)) .done)
  have bvar3 : Reads log refs (digestOf 558) (.bvar 3) :=
    Reads.bvar (s := 3) good (.step (start replay 558 54 _ rfl (by setup_edge) (by decide)) .done)
  have bvar4 : Reads log refs (digestOf 771) (.bvar 4) :=
    Reads.bvar (s := 4) good (.step (start replay 771 82 _ rfl (by setup_edge) (by decide)) .done)
  have param0 : LevelHash.Reads log (digestOf 543) (.param 0) :=
    .param (i := 0) good (.step (start replay 543 50 _ rfl (by setup_edge) (by decide)) .done)
  have param1 : LevelHash.Reads log (digestOf 751) (.param 1) :=
    .param (i := 1) good (.step (start replay 751 81 _ rfl (by setup_edge) (by decide)) .done)
  have zeroLevel : LevelHash.Reads log (digestOf 459) .zero :=
    .zero good (.step (start replay 459 1 _ rfl (by setup_edge) (by decide)) .done)
  have sortHeader := start replay 463 5 _ rfl (by setup_edge) (by decide)
  have sortOf {u sort : Nat} {level : VLean.Level}
      (call : (⟨digestOf 463, digestOf u, digestOf sort⟩ : Call) ∈ log)
      (read : LevelHash.Reads log (digestOf u) level) : Reads log refs (digestOf sort) (.sort level) := by
    have result := Reads.sort (refs := refs) good (.step sortHeader (.step call .done))
    rwa [levelRead, read.eq] at result
  have carrier := sortOf (step 544 463 543 (by setup_edge)) param0
  have target := sortOf (step 1809 463 751 (by setup_edge)) param1
  have propSort := sortOf (step 936 463 459 (by setup_edge)) zeroLevel
  have singletonHeader := start replay 592 58 _ rfl (by setup_edge) (by decide)
  have singleton := LevelHash.ListOpening.nil (total := 1) singletonHeader
  have levels0 := (singleton.snoc param0 (step 593 592 543 (by setup_edge))).eq good
  have levels1 := (singleton.snoc param1 (step 755 592 751 (by setup_edge))).eq good
  have constHeader := start replay 464 6 _ rfl (by setup_edge) (by decide)
  have readConst {address levels intermediate result : Nat}
      (first : (⟨digestOf 464, digestOf address, digestOf intermediate⟩ : Call) ∈ log)
      (last : (⟨digestOf intermediate, digestOf levels, digestOf result⟩ : Call) ∈ log) :
      Reads log refs (digestOf result) (.const (slot (digestOf address)) (LevelHash.readLevels log (digestOf levels))) := by
    rw [← slotRead, ← levelsRead]
    exact .const good (.step constHeader (.step first (.step last .done)))
  have quotConst := readConst (step 8738 464 8721 (by setup_edge)) (step 8739 8738 593 (by setup_edge))
  have mkConst := readConst (step 8746 464 8724 (by setup_edge)) (step 8747 8746 593 (by setup_edge))
  have eqConst := readConst (step 3072 464 3071 (by setup_edge)) (step 9676 3072 755 (by setup_edge))
  rw [levels0] at quotConst mkConst
  rw [levels1] at eqConst
  have piHeader := start replay 467 9 _ rfl (by setup_edge) (by decide)
  have appHeader := start replay 465 7 _ rfl (by setup_edge) (by decide)
  have readPi {x y m result : Nat} {a b : VLean.Expr}
      (first : (⟨digestOf 467, digestOf x, digestOf m⟩ : Call) ∈ log)
      (last : (⟨digestOf m, digestOf y, digestOf result⟩ : Call) ∈ log)
      (domain : Reads log refs (digestOf x) a) (body : Reads log refs (digestOf y) b) :
      Reads log refs (digestOf result) (.pi a b) :=
    .pi good (.step piHeader (.step first (.step last .done))) domain body
  have readApp {x y m result : Nat} {a b : VLean.Expr}
      (first : (⟨digestOf 465, digestOf x, digestOf m⟩ : Call) ∈ log)
      (last : (⟨digestOf m, digestOf y, digestOf result⟩ : Call) ∈ log)
      (fn : Reads log refs (digestOf x) a) (arg : Reads log refs (digestOf y) b) :
      Reads log refs (digestOf result) (.app a b) :=
    .app good (.step appHeader (.step first (.step last .done))) fn arg
  have read937 := readPi (step 935 467 564 (by setup_edge)) (step 937 935 936 (by setup_edge)) bvar1 propSort
  have relation := readPi (step 713 467 547 (by setup_edge)) (step 938 713 937 (by setup_edge)) bvar0 read937
  have eqTypeRead := readPi (step 1260 467 544 (by setup_edge)) (step 3004 1260 938 (by setup_edge)) carrier relation
  have read9656 := readPi (step 939 467 938 (by setup_edge)) (step 9656 939 544 (by setup_edge)) relation carrier
  have formerType := readPi (step 1260 467 544 (by setup_edge)) (step 9657 1260 9656 (by setup_edge)) carrier read9656
  have read9663 := readApp (step 8740 465 8739 (by setup_edge)) (step 9663 8740 554 (by setup_edge)) quotConst bvar2
  have ctorResult := readApp (step 9664 465 9663 (by setup_edge)) (step 9665 9664 564 (by setup_edge)) read9663 bvar1
  have read9666 := readPi (step 935 467 564 (by setup_edge)) (step 9666 935 9665 (by setup_edge)) bvar1 ctorResult
  have read9667 := readPi (step 939 467 938 (by setup_edge)) (step 9667 939 9666 (by setup_edge)) relation read9666
  have ctorType := readPi (step 1260 467 544 (by setup_edge)) (step 9668 1260 9667 (by setup_edge)) carrier read9667
  have eliminatorFunction := readPi (step 767 467 554 (by setup_edge)) (step 9673 767 564 (by setup_edge)) bvar2 bvar1
  have read1123 := readApp (step 772 465 771 (by setup_edge)) (step 1123 772 564 (by setup_edge)) bvar4 bvar1
  have read1125 := readApp (step 1124 465 1123 (by setup_edge)) (step 1125 1124 547 (by setup_edge)) read1123 bvar0
  have read9678 := readApp (step 9677 465 9676 (by setup_edge)) (step 9678 9677 771 (by setup_edge)) eqConst bvar4
  have read2165 := readApp (step 559 465 558 (by setup_edge)) (step 2165 559 554 (by setup_edge)) bvar3 bvar2
  have read9680 := readApp (step 9679 465 9678 (by setup_edge)) (step 9680 9679 2165 (by setup_edge)) read9678 read2165
  have read1102 := readApp (step 559 465 558 (by setup_edge)) (step 1102 559 564 (by setup_edge)) bvar3 bvar1
  have read9682 := readApp (step 9681 465 9680 (by setup_edge)) (step 9682 9681 1102 (by setup_edge)) read9680 read1102
  have read9683 := readPi (step 9675 467 1125 (by setup_edge)) (step 9683 9675 9682 (by setup_edge)) read1125 read9682
  have read9684 := readPi (step 1384 467 771 (by setup_edge)) (step 9684 1384 9683 (by setup_edge)) bvar4 read9683
  have respectfulness := readPi (step 967 467 558 (by setup_edge)) (step 9685 967 9684 (by setup_edge)) bvar3 read9684
  have read8741 := readApp (step 8740 465 8739 (by setup_edge)) (step 8741 8740 771 (by setup_edge)) quotConst bvar4
  have read8743 := readApp (step 8742 465 8741 (by setup_edge)) (step 8743 8742 558 (by setup_edge)) read8741 bvar3
  have liftMajor := readPi (step 9687 467 8743 (by setup_edge)) (step 9688 9687 558 (by setup_edge)) read8743 bvar3
  have read9689 := readPi (step 9686 467 9685 (by setup_edge)) (step 9689 9686 9688 (by setup_edge)) respectfulness liftMajor
  have read9690 := readPi (step 9674 467 9673 (by setup_edge)) (step 9690 9674 9689 (by setup_edge)) eliminatorFunction read9689
  have read9691 := readPi (step 1810 467 1809 (by setup_edge)) (step 9691 1810 9690 (by setup_edge)) target read9690
  have read9692 := readPi (step 939 467 938 (by setup_edge)) (step 9692 939 9691 (by setup_edge)) relation read9691
  have liftType := readPi (step 1260 467 544 (by setup_edge)) (step 9693 1260 9692 (by setup_edge)) carrier read9692
  have quotAtCarrier := readApp (step 8740 465 8739 (by setup_edge)) (step 9699 8740 564 (by setup_edge)) quotConst bvar1
  have read9701 := readApp (step 9700 465 9699 (by setup_edge)) (step 9701 9700 547 (by setup_edge)) quotAtCarrier bvar0
  have indMotive := readPi (step 9702 467 9701 (by setup_edge)) (step 9703 9702 936 (by setup_edge)) read9701 propSort
  have read9705 := readApp (step 8748 465 8747 (by setup_edge)) (step 9705 8748 558 (by setup_edge)) mkConst bvar3
  have read9707 := readApp (step 9706 465 9705 (by setup_edge)) (step 9707 9706 554 (by setup_edge)) read9705 bvar2
  have mkRepresentative := readApp (step 9708 465 9707 (by setup_edge)) (step 9709 9708 547 (by setup_edge)) read9707 bvar0
  have read9710 := readApp (step 587 465 564 (by setup_edge)) (step 9710 587 9709 (by setup_edge)) bvar1 mkRepresentative
  have indMinor := readPi (step 767 467 554 (by setup_edge)) (step 9711 767 9710 (by setup_edge)) bvar2 read9710
  have read9713 := readApp (step 8740 465 8739 (by setup_edge)) (step 9713 8740 558 (by setup_edge)) quotConst bvar3
  have read9715 := readApp (step 9714 465 9713 (by setup_edge)) (step 9715 9714 554 (by setup_edge)) read9713 bvar2
  have read556 := readApp (step 555 465 554 (by setup_edge)) (step 556 555 547 (by setup_edge)) bvar2 bvar0
  have indMajor := readPi (step 9716 467 9715 (by setup_edge)) (step 9717 9716 556 (by setup_edge)) read9715 read556
  have read9718 := readPi (step 9712 467 9711 (by setup_edge)) (step 9718 9712 9717 (by setup_edge)) indMinor indMajor
  have read9719 := readPi (step 9704 467 9703 (by setup_edge)) (step 9719 9704 9718 (by setup_edge)) indMotive read9718
  have read9720 := readPi (step 939 467 938 (by setup_edge)) (step 9720 939 9719 (by setup_edge)) relation read9719
  have indType := readPi (step 1260 467 544 (by setup_edge)) (step 9721 1260 9720 (by setup_edge)) carrier read9720

  exact ⟨eqTypeRead, formerType, ctorType, liftType, indType⟩

set_option maxRecDepth 8192 in
theorem pinned_types (replay : SetupReplay arena params log) (good : ¬Bad log)
    (refs : Expressions.References)
    (levelRead : refs.level = LevelHash.readLevel log)
    (levelsRead : refs.levels = LevelHash.readLevels log) (i : Fin 4) :
    Reads log refs (paramDigest params eqTypePin) eqType ∧
    Reads log refs (paramDigest params (memberTypePin i))
      (template (refs.slot (paramDigest params eqPin)) (refs.slot (paramDigest params formerPin))
        (refs.slot (paramDigest params Judgment.Quotient.mkPin)) (part i)) := by
  obtain ⟨eqType, former, ctor, lift, ind⟩ := type_nodes replay good refs.slot refs rfl levelRead levelsRead
  have eqAddress := root_digest replay (i := 55) (node := 3071) (by rfl)
  have formerAddress := root_digest replay (i := 87) (node := 8721) (by rfl)
  have mkAddress := root_digest replay (i := 89) (node := 8724) (by rfl)
  have eqTypeRoot := root_digest replay (i := 104) (node := 3004) (by rfl)
  refine ⟨eqTypeRoot.symm ▸ eqType, ?_⟩
  change Reads log refs _ (template (refs.slot (paramDigest params (16 * 55)))
    (refs.slot (paramDigest params (16 * 87))) (refs.slot (paramDigest params (16 * 89))) _)
  rw [eqAddress, formerAddress, mkAddress]
  fin_cases i
  · exact (root_digest replay (i := 106) (node := 9657) (by rfl)).symm ▸ former
  · exact (root_digest replay (i := 111) (node := 9668) (by rfl)).symm ▸ ctor
  · exact (root_digest replay (i := 116) (node := 9693) (by rfl)).symm ▸ lift
  · exact (root_digest replay (i := 121) (node := 9721) (by rfl)).symm ▸ ind

end VLean.K.Point.Quotient
