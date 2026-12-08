import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatBoolDispatchAt
import Proof.TermAdmission.NatAddOneUnfold
import Proof.TermAdmission.NatWitnessHSub
import Proof.TermAdmission.RecordedProjection
import Proof.TermAdmission.RecordedAndProjection
import Spec.StringCertificate.Data
import Spec.ArithmeticCertificate.Data
import Proof.TermAdmission.NatWitnessMul
import Proof.TermAdmission.DecidableWitness
import Proof.TermAdmission.NatWitnessHMul
import Proof.TermAdmission.NatWitnessPow
import Proof.TermAdmission.NatWitnessHPow
import Proof.TermAdmission.NatWitnessNatPow
import Proof.TermAdmission.NatWitnessMod
import Proof.TermAdmission.NatWitnessHMod

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.StringRealOrElim
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open CoreSoundness
variable {G : Context}

local syntax "lv" : tactic
local macro_rules | `(tactic| lv) => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl)
  | exact .lget_last [_,_] _ _ rfl
  | exact .lget_prev [_,_] _ _ 0 (by decide) (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
  | exact .lget_prev [_,_] _ _ 1 (by decide) (.lget_last [_] _ _ rfl)
  | exact .lmax_same _
  | exact .lmax_zero_r _
  | exact .linstls_skip _ _ rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_proj <;> try rfl
  | apply LInstS.linsts_let <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_max <;> first | rfl | decide | skip
  | apply LInstS.linsts_const <;> try rfl
  | refine LInstAS.linstas_snoc [_,_] [_,_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | exact .linstas_nil _
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_)

local macro "exactAbs" : tactic => `(tactic|
  exact bindCorrect _ _ _ _ (by simp [agrees, Expr.fvb]))

private theorem relax {a b : Expr} (h : Core.DefEq G.1 G.2 a b true)
    (la : a.lbr = 0) (lb : b.lbr = 0) : Core.DefEq G.1 G.2 a b false :=
  baseFull (.defeq_symm a b true false (baseFull (.defeq_symm b a true true h ⟨lb,la,.inr rfl⟩))
    ⟨la,lb,.inl rfl⟩)


private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e123 : Expr := (Expr.pi e9 e9)
private abbrev e466 : Expr := (Expr.pi e9 e123)
private abbrev e467 : Expr := (Expr.const 337 [])
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e468 : Expr := (Expr.app e467 e7)
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e469 : Expr := (Expr.app e468 e5)
private abbrev e470 : Expr := (Expr.pi e469 e9)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e471 : Expr := (Expr.app e467 e8)
private abbrev e472 : Expr := (Expr.app e471 e7)
private abbrev e127 : Expr := (Expr.bvar 3)
private abbrev e476 : Expr := (Expr.const 338 [])
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e477 : Expr := (Expr.app e476 e132)
private abbrev e478 : Expr := (Expr.app e477 e127)
private abbrev e479 : Expr := (Expr.app e478 e5)
private abbrev e480 : Expr := (Expr.app e8 e479)
private abbrev e481 : Expr := (Expr.pi e127 e480)
private abbrev e485 : Expr := (Expr.const 339 [])
private abbrev e169 : Expr := (Expr.bvar 5)
private abbrev e486 : Expr := (Expr.app e485 e169)
private abbrev e487 : Expr := (Expr.app e486 e132)
private abbrev e488 : Expr := (Expr.app e487 e5)
private abbrev e489 : Expr := (Expr.app e127 e488)
private abbrev e490 : Expr := (Expr.pi e127 e489)
private abbrev e147 : Expr := (Expr.app e127 e8)
private abbrev e491 : Expr := (Expr.pi e490 e147)
private abbrev e492 : Expr := (Expr.pi e481 e491)
private abbrev e493 : Expr := (Expr.pi e472 e492)
private abbrev e494 : Expr := (Expr.pi e470 e493)
private abbrev e495 : Expr := (Expr.pi e9 e494)
private abbrev e496 : Expr := (Expr.pi e9 e495)
private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e4413 : Expr := (Expr.fvar 0 e9)
private abbrev e5679 : Expr := (Expr.app e467 e4413)
private abbrev e5698 : Expr := (Expr.fvar 1 e9)
private abbrev e5699 : Expr := (Expr.app e5679 e5698)
private abbrev e5723 : Expr := (Expr.fvar 3 e5699)
private abbrev e5810 : Expr := (Expr.fvar 5 e4413)
private abbrev e5814 : Expr := (Expr.fvar 6 e5698)
private abbrev e5904 : Expr := (Expr.fvar 2 e9)
private abbrev e5905 : Expr := (Expr.pi e4413 e5904)
private abbrev e5727 : Expr := (Expr.fvar 3 e4413)
private abbrev e5906 : Expr := (Expr.pi e5698 e5904)
private abbrev e5734 : Expr := (Expr.fvar 3 e5698)
private abbrev e5907 : Expr := (Expr.pi e5906 e5904)
private abbrev e5911 : Expr := (Expr.fvar 3 e5906)
private abbrev e5908 : Expr := (Expr.pi e5905 e5907)
private abbrev e5910 : Expr := (Expr.fvar 3 e5905)
private abbrev e5909 : Expr := (Expr.pi e5699 e5908)
private abbrev e5894 : Expr := (Expr.pi e4413 e8)
private abbrev e5899 : Expr := (Expr.pi e5698 e127)
private abbrev e5900 : Expr := (Expr.pi e5899 e127)
private abbrev e5901 : Expr := (Expr.pi e5894 e5900)
private abbrev e5902 : Expr := (Expr.pi e5699 e5901)
private abbrev e5903 : Expr := (Expr.pi e9 e5902)
private abbrev e5682 : Expr := (Expr.app e5679 e7)
private abbrev e548 : Expr := (Expr.pi e127 e127)
private abbrev e549 : Expr := (Expr.pi e548 e127)
private abbrev e5895 : Expr := (Expr.pi e5894 e549)
private abbrev e5896 : Expr := (Expr.pi e5682 e5895)
private abbrev e5897 : Expr := (Expr.pi e9 e5896)
private abbrev e5898 : Expr := (Expr.pi e9 e5897)
private abbrev e547 : Expr := (Expr.pi e127 e8)
private abbrev e550 : Expr := (Expr.pi e547 e549)
private abbrev e551 : Expr := (Expr.pi e472 e550)
private abbrev e552 : Expr := (Expr.pi e9 e551)
private abbrev e553 : Expr := (Expr.pi e9 e552)
private abbrev e554 : Expr := (Expr.pi e9 e553)
private abbrev e555 : Expr := (Expr.const 1118 [])
private abbrev e5680 : Expr := (Expr.app e5679 e5)
private abbrev e5681 : Expr := (Expr.pi e5680 e9)
private abbrev e5683 : Expr := (Expr.app e476 e4413)
private abbrev e5684 : Expr := (Expr.app e5683 e127)
private abbrev e5685 : Expr := (Expr.app e5684 e5)
private abbrev e5686 : Expr := (Expr.app e8 e5685)
private abbrev e5687 : Expr := (Expr.pi e4413 e5686)
private abbrev e5688 : Expr := (Expr.app e485 e4413)
private abbrev e5689 : Expr := (Expr.app e5688 e132)
private abbrev e5690 : Expr := (Expr.app e5689 e5)
private abbrev e5691 : Expr := (Expr.app e127 e5690)
private abbrev e5692 : Expr := (Expr.pi e127 e5691)
private abbrev e5693 : Expr := (Expr.pi e5692 e147)
private abbrev e5694 : Expr := (Expr.pi e5687 e5693)
private abbrev e5695 : Expr := (Expr.pi e5682 e5694)
private abbrev e5696 : Expr := (Expr.pi e5681 e5695)
private abbrev e5697 : Expr := (Expr.pi e9 e5696)
private abbrev e5912 : Expr := (Expr.app e555 e4413)
private abbrev e5700 : Expr := (Expr.pi e5699 e9)
private abbrev e5701 : Expr := (Expr.app e5683 e5698)
private abbrev e5702 : Expr := (Expr.app e5701 e5)
private abbrev e5703 : Expr := (Expr.app e8 e5702)
private abbrev e5704 : Expr := (Expr.pi e4413 e5703)
private abbrev e5705 : Expr := (Expr.app e5688 e5698)
private abbrev e5706 : Expr := (Expr.app e5705 e5)
private abbrev e5707 : Expr := (Expr.app e127 e5706)
private abbrev e5708 : Expr := (Expr.pi e5698 e5707)
private abbrev e5709 : Expr := (Expr.pi e5708 e147)
private abbrev e5710 : Expr := (Expr.pi e5704 e5709)
private abbrev e5711 : Expr := (Expr.pi e5699 e5710)
private abbrev e5712 : Expr := (Expr.pi e5700 e5711)
private abbrev e5924 : Expr := (Expr.app e5912 e5698)
private abbrev e5934 : Expr := (Expr.lam e5699 e5904)
private abbrev e5957 : Expr := (Expr.app e5934 e5702)
private abbrev e5958 : Expr := (Expr.pi e4413 e5957)
private abbrev e5959 : Expr := (Expr.app e5934 e5706)
private abbrev e5960 : Expr := (Expr.pi e5698 e5959)
private abbrev e5961 : Expr := (Expr.app e5934 e8)
private abbrev e5962 : Expr := (Expr.pi e5960 e5961)
private abbrev e5963 : Expr := (Expr.pi e5958 e5962)
private abbrev e5964 : Expr := (Expr.pi e5699 e5963)
private abbrev e5935 : Expr := (Expr.app e5924 e5934)
private abbrev e5965 : Expr := (Expr.app e5934 e5723)
private abbrev e5966 : Expr := (Expr.pi e5960 e5965)
private abbrev e5967 : Expr := (Expr.pi e5958 e5966)
private abbrev e5942 : Expr := (Expr.app e5935 e5723)
private abbrev e5947 : Expr := (Expr.fvar 4 e5905)
private abbrev e5968 : Expr := (Expr.app e5947 e5810)
private abbrev e5948 : Expr := (Expr.app e5947 e5)
private abbrev e5949 : Expr := (Expr.lam e4413 e5948)
private abbrev e5728 : Expr := (Expr.app e5701 e5727)
private abbrev e5969 : Expr := (Expr.app e5934 e5728)
private abbrev e5950 : Expr := (Expr.app e5942 e5949)
private abbrev e5953 : Expr := (Expr.fvar 5 e5906)
private abbrev e5970 : Expr := (Expr.app e5953 e5814)
private abbrev e5954 : Expr := (Expr.app e5953 e5)
private abbrev e5955 : Expr := (Expr.lam e5698 e5954)
private abbrev e5735 : Expr := (Expr.app e5705 e5734)
private abbrev e5971 : Expr := (Expr.app e5934 e5735)
private abbrev e5956 : Expr := (Expr.app e5950 e5955)
private abbrev e5972 : Expr := (Expr.pi e5906 e5965)
private abbrev e521 : Expr := (Expr.app e7 e5)
private abbrev e5756 : Expr := (Expr.lam e5698 e521)
private abbrev e5951 : Expr := (Expr.app e5950 e5756)
private abbrev e5952 : Expr := (Expr.lam e5906 e5951)
private abbrev e5973 : Expr := (Expr.pi e5905 e5972)
private abbrev e228 : Expr := (Expr.app e8 e5)
private abbrev e5744 : Expr := (Expr.lam e4413 e228)
private abbrev e5943 : Expr := (Expr.app e5942 e5744)
private abbrev e5944 : Expr := (Expr.app e5943 e5756)
private abbrev e5945 : Expr := (Expr.lam e5906 e5944)
private abbrev e5946 : Expr := (Expr.lam e5905 e5945)
private abbrev e5974 : Expr := (Expr.pi e5906 e5961)
private abbrev e5975 : Expr := (Expr.pi e5905 e5974)
private abbrev e5976 : Expr := (Expr.pi e5699 e5975)
private abbrev e5936 : Expr := (Expr.app e5935 e8)
private abbrev e5937 : Expr := (Expr.app e5936 e5744)
private abbrev e5938 : Expr := (Expr.app e5937 e5756)
private abbrev e5939 : Expr := (Expr.lam e5906 e5938)
private abbrev e5940 : Expr := (Expr.lam e5905 e5939)
private abbrev e5941 : Expr := (Expr.lam e5699 e5940)
private abbrev e5925 : Expr := (Expr.lam e5699 e132)
private abbrev e5977 : Expr := (Expr.app e5925 e8)
private abbrev e5978 : Expr := (Expr.pi e5899 e5977)
private abbrev e5979 : Expr := (Expr.pi e5894 e5978)
private abbrev e5980 : Expr := (Expr.pi e5699 e5979)
private abbrev e5981 : Expr := (Expr.pi e9 e5980)
private abbrev e5926 : Expr := (Expr.app e5924 e5925)
private abbrev e5927 : Expr := (Expr.app e5926 e8)
private abbrev e5928 : Expr := (Expr.app e5927 e5744)
private abbrev e5929 : Expr := (Expr.app e5928 e5756)
private abbrev e5930 : Expr := (Expr.lam e5899 e5929)
private abbrev e5931 : Expr := (Expr.lam e5894 e5930)
private abbrev e5932 : Expr := (Expr.lam e5699 e5931)
private abbrev e5933 : Expr := (Expr.lam e9 e5932)
private abbrev e5820 : Expr := (Expr.app e5679 e132)
private abbrev e5914 : Expr := (Expr.lam e5820 e132)
private abbrev e5982 : Expr := (Expr.app e5914 e8)
private abbrev e5983 : Expr := (Expr.pi e548 e5982)
private abbrev e5984 : Expr := (Expr.pi e5894 e5983)
private abbrev e5985 : Expr := (Expr.pi e5682 e5984)
private abbrev e5986 : Expr := (Expr.pi e9 e5985)
private abbrev e5987 : Expr := (Expr.pi e9 e5986)
private abbrev e5913 : Expr := (Expr.app e5912 e132)
private abbrev e5915 : Expr := (Expr.app e5913 e5914)
private abbrev e5916 : Expr := (Expr.app e5915 e8)
private abbrev e5917 : Expr := (Expr.app e5916 e5744)
private abbrev e522 : Expr := (Expr.lam e132 e521)
private abbrev e5918 : Expr := (Expr.app e5917 e522)
private abbrev e5919 : Expr := (Expr.lam e548 e5918)
private abbrev e5920 : Expr := (Expr.lam e5894 e5919)
private abbrev e5921 : Expr := (Expr.lam e5682 e5920)
private abbrev e5922 : Expr := (Expr.lam e9 e5921)
private abbrev e5923 : Expr := (Expr.lam e9 e5922)
private abbrev e534 : Expr := (Expr.app e467 e169)
private abbrev e535 : Expr := (Expr.app e534 e132)
private abbrev e558 : Expr := (Expr.lam e535 e132)
private abbrev e5988 : Expr := (Expr.app e558 e8)
private abbrev e5989 : Expr := (Expr.pi e548 e5988)
private abbrev e5990 : Expr := (Expr.pi e547 e5989)
private abbrev e5991 : Expr := (Expr.pi e472 e5990)
private abbrev e5992 : Expr := (Expr.pi e9 e5991)
private abbrev e5993 : Expr := (Expr.pi e9 e5992)
private abbrev e5994 : Expr := (Expr.pi e9 e5993)
private abbrev e556 : Expr := (Expr.app e555 e169)
private abbrev e557 : Expr := (Expr.app e556 e132)
private abbrev e559 : Expr := (Expr.app e557 e558)
private abbrev e560 : Expr := (Expr.app e559 e8)
private abbrev e519 : Expr := (Expr.lam e169 e228)
private abbrev e561 : Expr := (Expr.app e560 e519)
private abbrev e562 : Expr := (Expr.app e561 e522)
private abbrev e563 : Expr := (Expr.lam e548 e562)
private abbrev e564 : Expr := (Expr.lam e547 e563)
private abbrev e565 : Expr := (Expr.lam e472 e564)
private abbrev e566 : Expr := (Expr.lam e9 e565)
private abbrev e567 : Expr := (Expr.lam e9 e566)
private abbrev e568 : Expr := (Expr.lam e9 e567)
private abbrev e5995 : Expr := (Expr.fvar 4 e5906)

structure Reads (G : Context) : Prop where
  c39 : G.1.constType 337 0 e466 0
  c43 : G.1.constType 1118 0 e496 0

private theorem h221 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h252 (s : Reads G) : Core.Check G.1 G.2 e4413 e9 :=
  baseFull (.check_fvar 0 e9 ⟨by decide, by decide⟩)

private theorem h3971 (s : Reads G) : Core.Check G.1 G.2 e467 e466 :=
  baseFull (.check_const 337 0 0 [] e466 e466 rfl s.c39 (by lv) ⟨by decide, by decide⟩)

private theorem h3973 (s : Reads G) : Core.Check G.1 G.2 e5679 e123 :=
  baseFull (.check_app e467 e4413 e466 e9 e123 e9 e123 (h3971 s) (.inl rfl) (h252 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4413] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3974 (s : Reads G) : Core.Check G.1 G.2 e5698 e9 :=
  baseFull (.check_fvar 1 e9 ⟨by decide, by decide⟩)

private theorem h3976 (s : Reads G) : Core.Check G.1 G.2 e5699 e9 :=
  baseFull (.check_app e5679 e5698 e123 e9 e9 e9 e9 (h3973 s) (.inl rfl) (h3974 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5698] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4046 (s : Reads G) : Core.Check G.1 G.2 e5723 e5699 :=
  baseFull (.check_fvar 3 e5699 ⟨by decide, by decide⟩)

private theorem h4190 (s : Reads G) : Core.Check G.1 G.2 e5810 e4413 :=
  baseFull (.check_fvar 5 e4413 ⟨by decide, by decide⟩)

private theorem h4209 (s : Reads G) : Core.Check G.1 G.2 e5814 e5698 :=
  baseFull (.check_fvar 6 e5698 ⟨by decide, by decide⟩)

private theorem h4541 (s : Reads G) : Core.Check G.1 G.2 e5904 e9 :=
  baseFull (.check_fvar 2 e9 ⟨by decide, by decide⟩)

private theorem h4542 (s : Reads G) : Core.Check G.1 G.2 e5905 e9 :=
  baseFull (.check_pi e4413 e5904 e5904 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5727] rfl e5904 0 (by decide)) (h252 s) (.inl rfl) (h4541 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4545 (s : Reads G) : Core.Check G.1 G.2 e5906 e9 :=
  baseFull (.check_pi e5698 e5904 e5904 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5734] rfl e5904 0 (by decide)) (h3974 s) (.inl rfl) (h4541 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4547 (s : Reads G) : Core.Check G.1 G.2 e5907 e9 :=
  baseFull (.check_pi e5906 e5904 e5904 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5911] rfl e5904 0 (by decide)) (h4545 s) (.inl rfl) (h4541 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4548 (s : Reads G) : Core.Check G.1 G.2 e5908 e9 :=
  baseFull (.check_pi e5905 e5907 e5907 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5910] rfl e5907 0 (by decide)) (h4542 s) (.inl rfl) (h4547 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4549 (s : Reads G) : Core.Check G.1 G.2 e5909 e9 :=
  baseFull (.check_pi e5699 e5908 e5908 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5723] rfl e5908 0 (by decide)) (h3976 s) (.inl rfl) (h4548 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4550 (s : Reads G) : Core.Check G.1 G.2 e5903 e9 :=
  baseFull (.check_pi e9 e5902 e5909 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e5904] rfl e5902 0 (by decide)) (h221 s) (.inl rfl) (h4549 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4551 (s : Reads G) : Core.Check G.1 G.2 e5898 e9 :=
  baseFull (.check_pi e9 e5897 e5903 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e5698] rfl e5897 0 (by decide)) (h221 s) (.inl rfl) (h4550 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4552 (s : Reads G) : Core.Check G.1 G.2 e554 e9 :=
  baseFull (.check_pi e9 e553 e5898 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4413] rfl e553 0 (by decide)) (h221 s) (.inl rfl) (h4551 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4622 (s : Reads G) : Core.Check G.1 G.2 e555 e496 :=
  baseFull (.check_const 1118 0 0 [] e496 e496 rfl s.c43 (by lv) ⟨by decide, by decide⟩)

private theorem h4623 (s : Reads G) : Core.Check G.1 G.2 e5912 e5697 :=
  baseFull (.check_app e555 e4413 e496 e9 e495 e9 e5697 (h4622 s) (.inl rfl) (h252 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4413] rfl e495 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4624 (s : Reads G) : Core.Check G.1 G.2 e5924 e5712 :=
  baseFull (.check_app e5912 e5698 e5697 e9 e5696 e9 e5712 (h4623 s) (.inl rfl) (h3974 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5698] rfl e5696 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4626 (s : Reads G) : Core.Check G.1 G.2 e5934 e5700 :=
  baseFull (.check_lam e5699 e5904 e5904 e9 e9 e9 3 Level.zero (by decide) (by exact plugCorrect [e5723] rfl e5904 0 (by decide)) (h3976 s) (.inl rfl) (h4541 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4644 (s : Reads G) : Core.Check G.1 G.2 e5935 e5964 :=
  baseFull (.check_app e5924 e5934 e5712 e5700 e5711 e5700 e5964 (h4624 s) (.inl rfl) (h4626 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5934] rfl e5711 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4651 (s : Reads G) : Core.Check G.1 G.2 e5942 e5967 :=
  baseFull (.check_app e5935 e5723 e5964 e5699 e5963 e5699 e5967 (h4644 s) (.inl rfl) (h4046 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5723] rfl e5963 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4654 (s : Reads G) : Core.Check G.1 G.2 e5947 e5905 :=
  baseFull (.check_fvar 4 e5905 ⟨by decide, by decide⟩)

private theorem h4656 (s : Reads G) : Core.Check G.1 G.2 e5968 e5904 :=
  baseFull (.check_app e5947 e5810 e5905 e4413 e5904 e4413 e5904 (h4654 s) (.inl rfl) (h4190 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5810] rfl e5904 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4658 (s : Reads G) : Core.Check G.1 G.2 e5949 e5905 :=
  baseFull (.check_lam e4413 e5948 e5968 e5904 e5904 e9 5 Level.zero (by decide) (by exact plugCorrect [e5810] rfl e5948 0 (by decide)) (h252 s) (.inl rfl) (h4656 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4662 (s : Reads G) : Core.Red G.1 G.2 e5969 e5904 :=
  baseFull (.red_beta e5699 e5904 e5728 e5904 (by exact plugCorrect [e5728] rfl e5904 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4665 (s : Reads G) : Core.DefEq G.1 G.2 e5969 e5904 true :=
  baseFull (.defeq_red e5969 e5904 e5904 true true false (h4662 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e5904 [] (Spine.spine_head e5904 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4666 (s : Reads G) : Core.DefEq G.1 G.2 e5904 e5969 true :=
  baseFull (.defeq_symm e5904 e5969 true true (h4665 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4667 (s : Reads G) : Core.DefEq G.1 G.2 e5905 e5958 true :=
  baseFull (.defeq_pi e4413 e4413 e5904 e5957 e5904 e5969 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5727] rfl e5904 0 (by decide)) (by exact plugCorrect [e5727] rfl e5957 0 (by decide)) (fun _ => h4666 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4669 (s : Reads G) : Core.Check G.1 G.2 e5950 e5966 :=
  baseFull (.check_app e5942 e5949 e5967 e5958 e5966 e5905 e5966 (h4651 s) (.inl rfl) (h4658 s) (fun _ => h4667 s) (by exact plugCorrect [e5949] rfl e5966 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4672 (s : Reads G) : Core.Check G.1 G.2 e5953 e5906 :=
  baseFull (.check_fvar 5 e5906 ⟨by decide, by decide⟩)

private theorem h4674 (s : Reads G) : Core.Check G.1 G.2 e5970 e5904 :=
  baseFull (.check_app e5953 e5814 e5906 e5698 e5904 e5698 e5904 (h4672 s) (.inl rfl) (h4209 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5814] rfl e5904 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4676 (s : Reads G) : Core.Check G.1 G.2 e5955 e5906 :=
  baseFull (.check_lam e5698 e5954 e5970 e5904 e5904 e9 6 Level.zero (by decide) (by exact plugCorrect [e5814] rfl e5954 0 (by decide)) (h3974 s) (.inl rfl) (h4674 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4680 (s : Reads G) : Core.Red G.1 G.2 e5971 e5904 :=
  baseFull (.red_beta e5699 e5904 e5735 e5904 (by exact plugCorrect [e5735] rfl e5904 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4681 (s : Reads G) : Core.DefEq G.1 G.2 e5971 e5904 true :=
  baseFull (.defeq_red e5971 e5904 e5904 true true false (h4680 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e5904 [] (Spine.spine_head e5904 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4682 (s : Reads G) : Core.DefEq G.1 G.2 e5904 e5971 true :=
  baseFull (.defeq_symm e5904 e5971 true true (h4681 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4683 (s : Reads G) : Core.DefEq G.1 G.2 e5906 e5960 true :=
  baseFull (.defeq_pi e5698 e5698 e5904 e5959 e5904 e5971 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5734] rfl e5904 0 (by decide)) (by exact plugCorrect [e5734] rfl e5959 0 (by decide)) (fun _ => h4682 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4685 (s : Reads G) : Core.Check G.1 G.2 e5956 e5965 :=
  baseFull (.check_app e5950 e5955 e5966 e5960 e5965 e5906 e5965 (h4669 s) (.inl rfl) (h4676 s) (fun _ => h4683 s) (by exact plugCorrect [e5955] rfl e5965 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4687 (s : Reads G) : Core.Check G.1 G.2 e5952 e5972 :=
  baseFull (.check_lam e5906 e5951 e5956 e5965 e5965 e9 5 Level.zero (by decide) (by exact plugCorrect [e5953] rfl e5951 0 (by decide)) (h4545 s) (.inl rfl) (h4685 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4689 (s : Reads G) : Core.Check G.1 G.2 e5946 e5973 :=
  baseFull (.check_lam e5905 e5945 e5952 e5972 e5972 e9 4 Level.zero (by decide) (by exact plugCorrect [e5947] rfl e5945 0 (by decide)) (h4542 s) (.inl rfl) (h4687 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4696 (s : Reads G) : Core.Check G.1 G.2 e5941 e5976 :=
  baseFull (.check_lam e5699 e5940 e5946 e5973 e5975 e9 3 Level.zero (by decide) (by exact plugCorrect [e5723] rfl e5940 0 (by decide)) (h3976 s) (.inl rfl) (h4689 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4712 (s : Reads G) : Core.Check G.1 G.2 e5933 e5981 :=
  baseFull (.check_lam e9 e5932 e5941 e5976 e5980 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5904] rfl e5932 0 (by decide)) (h221 s) (.inl rfl) (h4696 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4723 (s : Reads G) : Core.Check G.1 G.2 e5923 e5987 :=
  baseFull (.check_lam e9 e5922 e5933 e5981 e5986 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5698] rfl e5922 0 (by decide)) (h221 s) (.inl rfl) (h4712 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4735 (s : Reads G) : Core.Check G.1 G.2 e568 e5994 :=
  baseFull (.check_lam e9 e567 e5923 e5987 e5993 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4413] rfl e567 0 (by decide)) (h221 s) (.inl rfl) (h4723 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4757 (s : Reads G) : Core.Red G.1 G.2 e5965 e5904 :=
  baseFull (.red_beta e5699 e5904 e5723 e5904 (by exact plugCorrect [e5723] rfl e5904 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4758 (s : Reads G) : Core.DefEq G.1 G.2 e5965 e5904 true :=
  baseFull (.defeq_red e5965 e5904 e5904 true true false (h4757 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e5904 [] (Spine.spine_head e5904 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4759 (s : Reads G) : Core.DefEq G.1 G.2 e5972 e5907 true :=
  baseFull (.defeq_pi e5906 e5906 e5965 e5904 e5965 e5904 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5995] rfl e5965 0 (by decide)) (by exact plugCorrect [e5995] rfl e5904 0 (by decide)) (fun _ => h4758 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4760 (s : Reads G) : Core.DefEq G.1 G.2 e5973 e5908 true :=
  baseFull (.defeq_pi e5905 e5905 e5972 e5907 e5972 e5907 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5947] rfl e5972 0 (by decide)) (by exact plugCorrect [e5947] rfl e5907 0 (by decide)) (fun _ => h4759 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4761 (s : Reads G) : Core.DefEq G.1 G.2 e5976 e5909 true :=
  baseFull (.defeq_pi e5699 e5699 e5975 e5908 e5973 e5908 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5723] rfl e5975 0 (by decide)) (by exact plugCorrect [e5723] rfl e5908 0 (by decide)) (fun _ => h4760 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4762 (s : Reads G) : Core.DefEq G.1 G.2 e5981 e5903 true :=
  baseFull (.defeq_pi e9 e9 e5980 e5902 e5976 e5909 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5904] rfl e5980 0 (by decide)) (by exact plugCorrect [e5904] rfl e5902 0 (by decide)) (fun _ => h4761 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4763 (s : Reads G) : Core.DefEq G.1 G.2 e5987 e5898 true :=
  baseFull (.defeq_pi e9 e9 e5986 e5897 e5981 e5903 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5698] rfl e5986 0 (by decide)) (by exact plugCorrect [e5698] rfl e5897 0 (by decide)) (fun _ => h4762 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4764 (s : Reads G) : Core.DefEq G.1 G.2 e5994 e554 true :=
  baseFull (.defeq_pi e9 e9 e5993 e553 e5987 e5898 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4413] rfl e5993 0 (by decide)) (by exact plugCorrect [e4413] rfl e553 0 (by decide)) (fun _ => h4763 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e554
def declValue : Expr := e568
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "elim"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h4552 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h4735 s,.inr (relax (h4764 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 337 => (ConLeche.Name.str .anonymous "Or")
  | 1118 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Or") "elim") "match_1_1")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1119).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1119)) := by decide

end VLean.TermAdmission.StringRealOrElim
