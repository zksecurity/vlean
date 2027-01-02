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
  · exact (root_digest replay (i := 87) (node := 8722) (by rfl)).trans
      (root_digest replay (i := 107) (node := 8722) (by rfl)).symm
  · exact (root_digest replay (i := 89) (node := 8725) (by rfl)).trans
      (root_digest replay (i := 112) (node := 8725) (by rfl)).symm
  · exact (root_digest replay (i := 91) (node := 8729) (by rfl)).trans
      (root_digest replay (i := 117) (node := 8729) (by rfl)).symm
  · exact (root_digest replay (i := 93) (node := 8733) (by rfl)).trans
      (root_digest replay (i := 122) (node := 8733) (by rfl)).symm

private theorem edge (replay : SetupReplay arena params log) (out left right : Nat)
    (atStep : SetupData.steps[out - 460]? = some (left, right)) (nonliteral : 460 ≤ out) :
    (⟨digestOf left, digestOf right, digestOf out⟩ : Call) ∈ log := by
  have logged := replay.step _ _ _ atStep
  rw [show SetupData.literals.size = 460 by rfl, Nat.add_sub_of_le nonliteral] at logged
  exact logged

private theorem start (replay : SetupReplay arena params log) (out literal : Nat)
    (value : Vector F 8) (atLiteral : SetupData.literals[literal]? = some value)
    (atStep : SetupData.steps[out - 460]? = some (0, literal)) (nonliteral : 460 ≤ out) :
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
    Reads log refs (digestOf 3005) eqType ∧
    Reads log refs (digestOf 9658) (template (slot (digestOf 3072)) (slot (digestOf 8722)) (slot (digestOf 8725)) .former) ∧
    Reads log refs (digestOf 9669) (template (slot (digestOf 3072)) (slot (digestOf 8722)) (slot (digestOf 8725)) .ctor) ∧
    Reads log refs (digestOf 9694) (template (slot (digestOf 3072)) (slot (digestOf 8722)) (slot (digestOf 8725)) .lift) ∧
    Reads log refs (digestOf 9722) (template (slot (digestOf 3072)) (slot (digestOf 8722)) (slot (digestOf 8725)) .ind) := by
  have step (out left right : Nat) (atStep : SetupData.steps[out - 460]? = some (left, right))
      (nonliteral : 460 ≤ out := by decide) := edge replay out left right atStep nonliteral
  have bvar0 : Reads log refs (digestOf 548) (.bvar 0) :=
    Reads.bvar (s := 0) good (.step (start replay 548 51 _ rfl (by setup_edge) (by decide)) .done)
  have bvar1 : Reads log refs (digestOf 565) (.bvar 1) :=
    Reads.bvar (s := 1) good (.step (start replay 565 56 _ rfl (by setup_edge) (by decide)) .done)
  have bvar2 : Reads log refs (digestOf 555) (.bvar 2) :=
    Reads.bvar (s := 2) good (.step (start replay 555 53 _ rfl (by setup_edge) (by decide)) .done)
  have bvar3 : Reads log refs (digestOf 559) (.bvar 3) :=
    Reads.bvar (s := 3) good (.step (start replay 559 54 _ rfl (by setup_edge) (by decide)) .done)
  have bvar4 : Reads log refs (digestOf 772) (.bvar 4) :=
    Reads.bvar (s := 4) good (.step (start replay 772 82 _ rfl (by setup_edge) (by decide)) .done)
  have param0 : LevelHash.Reads log (digestOf 544) (.param 0) :=
    .param (i := 0) good (.step (start replay 544 50 _ rfl (by setup_edge) (by decide)) .done)
  have param1 : LevelHash.Reads log (digestOf 752) (.param 1) :=
    .param (i := 1) good (.step (start replay 752 81 _ rfl (by setup_edge) (by decide)) .done)
  have zeroLevel : LevelHash.Reads log (digestOf 460) .zero :=
    .zero good (.step (start replay 460 1 _ rfl (by setup_edge) (by decide)) .done)
  have sortHeader := start replay 464 5 _ rfl (by setup_edge) (by decide)
  have sortOf {u sort : Nat} {level : VLean.Level}
      (call : (⟨digestOf 464, digestOf u, digestOf sort⟩ : Call) ∈ log)
      (read : LevelHash.Reads log (digestOf u) level) : Reads log refs (digestOf sort) (.sort level) := by
    have result := Reads.sort (refs := refs) good (.step sortHeader (.step call .done))
    rwa [levelRead, read.eq] at result
  have carrier := sortOf (step 545 464 544 (by setup_edge)) param0
  have target := sortOf (step 1810 464 752 (by setup_edge)) param1
  have propSort := sortOf (step 937 464 460 (by setup_edge)) zeroLevel
  have singletonHeader := start replay 593 58 _ rfl (by setup_edge) (by decide)
  have singleton := LevelHash.ListOpening.nil (total := 1) singletonHeader
  have levels0 := (singleton.snoc param0 (step 594 593 544 (by setup_edge))).eq good
  have levels1 := (singleton.snoc param1 (step 756 593 752 (by setup_edge))).eq good
  have constHeader := start replay 465 6 _ rfl (by setup_edge) (by decide)
  have readConst {address levels intermediate result : Nat}
      (first : (⟨digestOf 465, digestOf address, digestOf intermediate⟩ : Call) ∈ log)
      (last : (⟨digestOf intermediate, digestOf levels, digestOf result⟩ : Call) ∈ log) :
      Reads log refs (digestOf result) (.const (slot (digestOf address)) (LevelHash.readLevels log (digestOf levels))) := by
    rw [← slotRead, ← levelsRead]
    exact .const good (.step constHeader (.step first (.step last .done)))
  have quotConst := readConst (step 8739 465 8722 (by setup_edge)) (step 8740 8739 594 (by setup_edge))
  have mkConst := readConst (step 8747 465 8725 (by setup_edge)) (step 8748 8747 594 (by setup_edge))
  have eqConst := readConst (step 3073 465 3072 (by setup_edge)) (step 9677 3073 756 (by setup_edge))
  rw [levels0] at quotConst mkConst
  rw [levels1] at eqConst
  have piHeader := start replay 468 9 _ rfl (by setup_edge) (by decide)
  have appHeader := start replay 466 7 _ rfl (by setup_edge) (by decide)
  have readPi {x y m result : Nat} {a b : VLean.Expr}
      (first : (⟨digestOf 468, digestOf x, digestOf m⟩ : Call) ∈ log)
      (last : (⟨digestOf m, digestOf y, digestOf result⟩ : Call) ∈ log)
      (domain : Reads log refs (digestOf x) a) (body : Reads log refs (digestOf y) b) :
      Reads log refs (digestOf result) (.pi a b) :=
    .pi good (.step piHeader (.step first (.step last .done))) domain body
  have readApp {x y m result : Nat} {a b : VLean.Expr}
      (first : (⟨digestOf 466, digestOf x, digestOf m⟩ : Call) ∈ log)
      (last : (⟨digestOf m, digestOf y, digestOf result⟩ : Call) ∈ log)
      (fn : Reads log refs (digestOf x) a) (arg : Reads log refs (digestOf y) b) :
      Reads log refs (digestOf result) (.app a b) :=
    .app good (.step appHeader (.step first (.step last .done))) fn arg
  have read938 := readPi (step 936 468 565 (by setup_edge)) (step 938 936 937 (by setup_edge)) bvar1 propSort
  have relation := readPi (step 714 468 548 (by setup_edge)) (step 939 714 938 (by setup_edge)) bvar0 read938
  have eqTypeRead := readPi (step 1261 468 545 (by setup_edge)) (step 3005 1261 939 (by setup_edge)) carrier relation
  have read9657 := readPi (step 940 468 939 (by setup_edge)) (step 9657 940 545 (by setup_edge)) relation carrier
  have formerType := readPi (step 1261 468 545 (by setup_edge)) (step 9658 1261 9657 (by setup_edge)) carrier read9657
  have read9664 := readApp (step 8741 466 8740 (by setup_edge)) (step 9664 8741 555 (by setup_edge)) quotConst bvar2
  have ctorResult := readApp (step 9665 466 9664 (by setup_edge)) (step 9666 9665 565 (by setup_edge)) read9664 bvar1
  have read9667 := readPi (step 936 468 565 (by setup_edge)) (step 9667 936 9666 (by setup_edge)) bvar1 ctorResult
  have read9668 := readPi (step 940 468 939 (by setup_edge)) (step 9668 940 9667 (by setup_edge)) relation read9667
  have ctorType := readPi (step 1261 468 545 (by setup_edge)) (step 9669 1261 9668 (by setup_edge)) carrier read9668
  have eliminatorFunction := readPi (step 768 468 555 (by setup_edge)) (step 9674 768 565 (by setup_edge)) bvar2 bvar1
  have read1124 := readApp (step 773 466 772 (by setup_edge)) (step 1124 773 565 (by setup_edge)) bvar4 bvar1
  have read1126 := readApp (step 1125 466 1124 (by setup_edge)) (step 1126 1125 548 (by setup_edge)) read1124 bvar0
  have read9679 := readApp (step 9678 466 9677 (by setup_edge)) (step 9679 9678 772 (by setup_edge)) eqConst bvar4
  have read2166 := readApp (step 560 466 559 (by setup_edge)) (step 2166 560 555 (by setup_edge)) bvar3 bvar2
  have read9681 := readApp (step 9680 466 9679 (by setup_edge)) (step 9681 9680 2166 (by setup_edge)) read9679 read2166
  have read1103 := readApp (step 560 466 559 (by setup_edge)) (step 1103 560 565 (by setup_edge)) bvar3 bvar1
  have read9683 := readApp (step 9682 466 9681 (by setup_edge)) (step 9683 9682 1103 (by setup_edge)) read9681 read1103
  have read9684 := readPi (step 9676 468 1126 (by setup_edge)) (step 9684 9676 9683 (by setup_edge)) read1126 read9683
  have read9685 := readPi (step 1385 468 772 (by setup_edge)) (step 9685 1385 9684 (by setup_edge)) bvar4 read9684
  have respectfulness := readPi (step 968 468 559 (by setup_edge)) (step 9686 968 9685 (by setup_edge)) bvar3 read9685
  have read8742 := readApp (step 8741 466 8740 (by setup_edge)) (step 8742 8741 772 (by setup_edge)) quotConst bvar4
  have read8744 := readApp (step 8743 466 8742 (by setup_edge)) (step 8744 8743 559 (by setup_edge)) read8742 bvar3
  have liftMajor := readPi (step 9688 468 8744 (by setup_edge)) (step 9689 9688 559 (by setup_edge)) read8744 bvar3
  have read9690 := readPi (step 9687 468 9686 (by setup_edge)) (step 9690 9687 9689 (by setup_edge)) respectfulness liftMajor
  have read9691 := readPi (step 9675 468 9674 (by setup_edge)) (step 9691 9675 9690 (by setup_edge)) eliminatorFunction read9690
  have read9692 := readPi (step 1811 468 1810 (by setup_edge)) (step 9692 1811 9691 (by setup_edge)) target read9691
  have read9693 := readPi (step 940 468 939 (by setup_edge)) (step 9693 940 9692 (by setup_edge)) relation read9692
  have liftType := readPi (step 1261 468 545 (by setup_edge)) (step 9694 1261 9693 (by setup_edge)) carrier read9693
  have quotAtCarrier := readApp (step 8741 466 8740 (by setup_edge)) (step 9700 8741 565 (by setup_edge)) quotConst bvar1
  have read9702 := readApp (step 9701 466 9700 (by setup_edge)) (step 9702 9701 548 (by setup_edge)) quotAtCarrier bvar0
  have indMotive := readPi (step 9703 468 9702 (by setup_edge)) (step 9704 9703 937 (by setup_edge)) read9702 propSort
  have read9706 := readApp (step 8749 466 8748 (by setup_edge)) (step 9706 8749 559 (by setup_edge)) mkConst bvar3
  have read9708 := readApp (step 9707 466 9706 (by setup_edge)) (step 9708 9707 555 (by setup_edge)) read9706 bvar2
  have mkRepresentative := readApp (step 9709 466 9708 (by setup_edge)) (step 9710 9709 548 (by setup_edge)) read9708 bvar0
  have read9711 := readApp (step 588 466 565 (by setup_edge)) (step 9711 588 9710 (by setup_edge)) bvar1 mkRepresentative
  have indMinor := readPi (step 768 468 555 (by setup_edge)) (step 9712 768 9711 (by setup_edge)) bvar2 read9711
  have read9714 := readApp (step 8741 466 8740 (by setup_edge)) (step 9714 8741 559 (by setup_edge)) quotConst bvar3
  have read9716 := readApp (step 9715 466 9714 (by setup_edge)) (step 9716 9715 555 (by setup_edge)) read9714 bvar2
  have read557 := readApp (step 556 466 555 (by setup_edge)) (step 557 556 548 (by setup_edge)) bvar2 bvar0
  have indMajor := readPi (step 9717 468 9716 (by setup_edge)) (step 9718 9717 557 (by setup_edge)) read9716 read557
  have read9719 := readPi (step 9713 468 9712 (by setup_edge)) (step 9719 9713 9718 (by setup_edge)) indMinor indMajor
  have read9720 := readPi (step 9705 468 9704 (by setup_edge)) (step 9720 9705 9719 (by setup_edge)) indMotive read9719
  have read9721 := readPi (step 940 468 939 (by setup_edge)) (step 9721 940 9720 (by setup_edge)) relation read9720
  have indType := readPi (step 1261 468 545 (by setup_edge)) (step 9722 1261 9721 (by setup_edge)) carrier read9721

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
  have eqAddress := root_digest replay (i := 55) (node := 3072) (by rfl)
  have formerAddress := root_digest replay (i := 87) (node := 8722) (by rfl)
  have mkAddress := root_digest replay (i := 89) (node := 8725) (by rfl)
  have eqTypeRoot := root_digest replay (i := 104) (node := 3005) (by rfl)
  refine ⟨eqTypeRoot.symm ▸ eqType, ?_⟩
  change Reads log refs _ (template (refs.slot (paramDigest params (16 * 55)))
    (refs.slot (paramDigest params (16 * 87))) (refs.slot (paramDigest params (16 * 89))) _)
  rw [eqAddress, formerAddress, mkAddress]
  fin_cases i
  · exact (root_digest replay (i := 106) (node := 9658) (by rfl)).symm ▸ former
  · exact (root_digest replay (i := 111) (node := 9669) (by rfl)).symm ▸ ctor
  · exact (root_digest replay (i := 116) (node := 9694) (by rfl)).symm ▸ lift
  · exact (root_digest replay (i := 121) (node := 9722) (by rfl)).symm ▸ ind

end VLean.K.Point.Quotient
