/- The exported And.casesOn value. The proof fields are projected under
   the Prop projection guard and the motive is aligned by proof irrelevance. -/
import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatBoolDispatchAt
import Proof.TermAdmission.NatAddOneUnfold
import Proof.TermAdmission.RecordedProjection
import Proof.TermAdmission.RecordedAndProjection
import Spec.ArithmeticCertificate.Data

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofAndCasesOn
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
private abbrev e760 : Expr := (Expr.pi e9 e9)
private abbrev e2789 : Expr := (Expr.pi e9 e760)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e2790 : Expr := (Expr.const 334 [])
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e2791 : Expr := (Expr.app e2790 e45)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e2792 : Expr := (Expr.app e2791 e8)
private abbrev e2793 : Expr := (Expr.pi e7 e2792)
private abbrev e2794 : Expr := (Expr.pi e7 e2793)
private abbrev e2795 : Expr := (Expr.pi e9 e2794)
private abbrev e2796 : Expr := (Expr.pi e9 e2795)
private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e6638 : Expr := (Expr.fvar 0 e9)
private abbrev e15752 : Expr := (Expr.fvar 1 e9)
private abbrev e15747 : Expr := (Expr.app e2790 e6638)
private abbrev e15753 : Expr := (Expr.app e15747 e15752)
private abbrev e15843 : Expr := (Expr.pi e15753 e256)
private abbrev e15853 : Expr := (Expr.fvar 2 e15753)
private abbrev e15854 : Expr := (Expr.fvar 2 e15843)
private abbrev e2800 : Expr := (Expr.const 335 [])
private abbrev e15748 : Expr := (Expr.app e15747 e8)
private abbrev e15749 : Expr := (Expr.pi e7 e15748)
private abbrev e15750 : Expr := (Expr.pi e6638 e15749)
private abbrev e15751 : Expr := (Expr.pi e9 e15750)
private abbrev e15832 : Expr := (Expr.app e2800 e6638)
private abbrev e15754 : Expr := (Expr.pi e15752 e15753)
private abbrev e15755 : Expr := (Expr.pi e6638 e15754)
private abbrev e15844 : Expr := (Expr.app e15832 e15752)
private abbrev e15861 : Expr := (Expr.fvar 3 e6638)
private abbrev e15862 : Expr := (Expr.app e15844 e15861)
private abbrev e15866 : Expr := (Expr.fvar 4 e15752)
private abbrev e15867 : Expr := (Expr.app e15862 e15866)
private abbrev e15868 : Expr := (Expr.app e15854 e15867)
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e15863 : Expr := (Expr.app e15862 e5)
private abbrev e15864 : Expr := (Expr.app e15854 e15863)
private abbrev e15865 : Expr := (Expr.pi e15752 e15864)
private abbrev e15845 : Expr := (Expr.app e15844 e7)
private abbrev e15846 : Expr := (Expr.app e15845 e5)
private abbrev e15855 : Expr := (Expr.app e15854 e15846)
private abbrev e15856 : Expr := (Expr.pi e15752 e15855)
private abbrev e15857 : Expr := (Expr.pi e6638 e15856)
private abbrev e15870 : Expr := (Expr.fvar 3 e15753)
private abbrev e15871 : Expr := (Expr.app e15854 e15870)
private abbrev e15893 : Expr := (Expr.pi e15857 e15871)
private abbrev e15894 : Expr := (Expr.fvar 4 e15857)
private abbrev e15890 : Expr := (Expr.app e15854 e7)
private abbrev e15891 : Expr := (Expr.pi e15857 e15890)
private abbrev e15892 : Expr := (Expr.pi e15753 e15891)
private abbrev e6648 : Expr := (Expr.sort (Level.imax (Level.succ (Level.param 0)) (Level.param 0)))
private abbrev e15884 : Expr := (Expr.app e45 e15846)
private abbrev e15885 : Expr := (Expr.pi e15752 e15884)
private abbrev e15886 : Expr := (Expr.pi e6638 e15885)
private abbrev e90 : Expr := (Expr.app e8 e7)
private abbrev e15887 : Expr := (Expr.pi e15886 e90)
private abbrev e15888 : Expr := (Expr.pi e15753 e15887)
private abbrev e15889 : Expr := (Expr.pi e15843 e15888)
private abbrev e15830 : Expr := (Expr.app e15747 e5)
private abbrev e15831 : Expr := (Expr.pi e15830 e256)
private abbrev e15873 : Expr := (Expr.app e15747 e7)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e15874 : Expr := (Expr.app e15832 e50)
private abbrev e15875 : Expr := (Expr.app e15874 e7)
private abbrev e15876 : Expr := (Expr.app e15875 e5)
private abbrev e15877 : Expr := (Expr.app e45 e15876)
private abbrev e15878 : Expr := (Expr.pi e45 e15877)
private abbrev e15879 : Expr := (Expr.pi e6638 e15878)
private abbrev e15880 : Expr := (Expr.pi e15879 e90)
private abbrev e15881 : Expr := (Expr.pi e15873 e15880)
private abbrev e15882 : Expr := (Expr.pi e15831 e15881)
private abbrev e15883 : Expr := (Expr.pi e9 e15882)
private abbrev e2797 : Expr := (Expr.app e2790 e7)
private abbrev e2798 : Expr := (Expr.app e2797 e5)
private abbrev e2799 : Expr := (Expr.pi e2798 e256)
private abbrev e2813 : Expr := (Expr.app e2790 e8)
private abbrev e2814 : Expr := (Expr.app e2813 e7)
private abbrev e69 : Expr := (Expr.bvar 5)
private abbrev e2815 : Expr := (Expr.app e2800 e69)
private abbrev e2816 : Expr := (Expr.app e2815 e50)
private abbrev e2817 : Expr := (Expr.app e2816 e7)
private abbrev e2818 : Expr := (Expr.app e2817 e5)
private abbrev e2819 : Expr := (Expr.app e45 e2818)
private abbrev e2820 : Expr := (Expr.pi e45 e2819)
private abbrev e2821 : Expr := (Expr.pi e45 e2820)
private abbrev e2822 : Expr := (Expr.pi e2821 e90)
private abbrev e2823 : Expr := (Expr.pi e2814 e2822)
private abbrev e2824 : Expr := (Expr.pi e2799 e2823)
private abbrev e2825 : Expr := (Expr.pi e9 e2824)
private abbrev e2826 : Expr := (Expr.pi e9 e2825)
private abbrev e15904 : Expr := (Expr.proj 334 0 e15870)
private abbrev e15921 : Expr := (Expr.app e15844 e15904)
private abbrev e15922 : Expr := (Expr.app e15921 e5)
private abbrev e15923 : Expr := (Expr.app e15854 e15922)
private abbrev e15924 : Expr := (Expr.pi e15752 e15923)
private abbrev e15909 : Expr := (Expr.app e15894 e15904)
private abbrev e15906 : Expr := (Expr.proj 334 1 e15870)
private abbrev e15936 : Expr := (Expr.app e15921 e15906)
private abbrev e15937 : Expr := (Expr.app e15854 e15936)
private abbrev e15910 : Expr := (Expr.app e15909 e15906)
private abbrev e15938 : Expr := (Expr.pi e15857 e15937)
private abbrev e15905 : Expr := (Expr.app e5 e15904)
private abbrev e15907 : Expr := (Expr.app e15905 e15906)
private abbrev e15908 : Expr := (Expr.lam e15857 e15907)
private abbrev e2827 : Expr := (Expr.proj 334 0 e7)
private abbrev e15939 : Expr := (Expr.app e15844 e2827)
private abbrev e2829 : Expr := (Expr.proj 334 1 e7)
private abbrev e15940 : Expr := (Expr.app e15939 e2829)
private abbrev e15941 : Expr := (Expr.app e15854 e15940)
private abbrev e15942 : Expr := (Expr.pi e15857 e15941)
private abbrev e15943 : Expr := (Expr.pi e15753 e15942)
private abbrev e2828 : Expr := (Expr.app e5 e2827)
private abbrev e2830 : Expr := (Expr.app e2828 e2829)
private abbrev e15902 : Expr := (Expr.lam e15857 e2830)
private abbrev e15903 : Expr := (Expr.lam e15753 e15902)
private abbrev e15944 : Expr := (Expr.app e8 e15940)
private abbrev e15945 : Expr := (Expr.pi e15886 e15944)
private abbrev e15946 : Expr := (Expr.pi e15753 e15945)
private abbrev e15947 : Expr := (Expr.pi e15843 e15946)
private abbrev e15899 : Expr := (Expr.lam e15886 e2830)
private abbrev e15900 : Expr := (Expr.lam e15753 e15899)
private abbrev e15901 : Expr := (Expr.lam e15843 e15900)
private abbrev e15833 : Expr := (Expr.app e15832 e45)
private abbrev e15948 : Expr := (Expr.app e15833 e2827)
private abbrev e15949 : Expr := (Expr.app e15948 e2829)
private abbrev e15950 : Expr := (Expr.app e8 e15949)
private abbrev e15951 : Expr := (Expr.pi e15879 e15950)
private abbrev e15952 : Expr := (Expr.pi e15873 e15951)
private abbrev e15953 : Expr := (Expr.pi e15831 e15952)
private abbrev e15954 : Expr := (Expr.pi e9 e15953)
private abbrev e15895 : Expr := (Expr.lam e15879 e2830)
private abbrev e15896 : Expr := (Expr.lam e15873 e15895)
private abbrev e15897 : Expr := (Expr.lam e15831 e15896)
private abbrev e15898 : Expr := (Expr.lam e9 e15897)
private abbrev e2801 : Expr := (Expr.app e2800 e50)
private abbrev e2802 : Expr := (Expr.app e2801 e45)
private abbrev e15955 : Expr := (Expr.app e2802 e2827)
private abbrev e15956 : Expr := (Expr.app e15955 e2829)
private abbrev e15957 : Expr := (Expr.app e8 e15956)
private abbrev e15958 : Expr := (Expr.pi e2821 e15957)
private abbrev e15959 : Expr := (Expr.pi e2814 e15958)
private abbrev e15960 : Expr := (Expr.pi e2799 e15959)
private abbrev e15961 : Expr := (Expr.pi e9 e15960)
private abbrev e15962 : Expr := (Expr.pi e9 e15961)
private abbrev e2831 : Expr := (Expr.lam e2821 e2830)
private abbrev e2832 : Expr := (Expr.lam e2814 e2831)
private abbrev e2833 : Expr := (Expr.lam e2799 e2832)
private abbrev e2834 : Expr := (Expr.lam e9 e2833)
private abbrev e2835 : Expr := (Expr.lam e9 e2834)

structure Reads (G : Context) : Prop where
  c123 : G.1.constType 334 0 e2789 0
  c124 : G.1.constType 335 0 e2796 0
  plain124 : G.1.natOpClass 335 = 0
  elim124 : G.1.eliminator 335 = false
  class124 : G.1.natOpClass 335 = 0
  andProj : RecordedAndProjection.Slots G

private theorem h222 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h4270 (s : Reads G) : Core.Check G.1 G.2 e256 e2 :=
  baseFull (.check_sort (Level.param 0) ⟨by decide, by decide⟩)

private theorem h4277 (s : Reads G) : Core.Check G.1 G.2 e6638 e9 :=
  baseFull (.check_fvar 0 e9 ⟨by decide, by decide⟩)

private theorem h28536 (s : Reads G) : Core.Check G.1 G.2 e15752 e9 :=
  baseFull (.check_fvar 1 e9 ⟨by decide, by decide⟩)

private theorem h28539 (s : Reads G) : Core.Check G.1 G.2 e2790 e2789 :=
  baseFull (.check_const 334 0 0 [] e2789 e2789 rfl s.c123 (by lv) ⟨by decide, by decide⟩)

private theorem h28540 (s : Reads G) : Core.Check G.1 G.2 e15747 e760 :=
  baseFull (.check_app e2790 e6638 e2789 e9 e760 e9 e760 (h28539 s) (.inl rfl) (h4277 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6638] rfl e760 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28542 (s : Reads G) : Core.Check G.1 G.2 e15753 e9 :=
  baseFull (.check_app e15747 e15752 e760 e9 e9 e9 e9 (h28540 s) (.inl rfl) (h28536 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15752] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28818 (s : Reads G) : Core.Check G.1 G.2 e15843 e2 :=
  baseFull (.check_pi e15753 e256 e256 e9 e2 2 Level.zero (Level.succ (Level.param 0)) (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e15853] rfl e256 0 (by decide)) (h28542 s) (.inl rfl) (h4270 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28848 (s : Reads G) : Core.Check G.1 G.2 e15854 e15843 :=
  baseFull (.check_fvar 2 e15843 ⟨by decide, by decide⟩)

private theorem h28850 (s : Reads G) : Core.Check G.1 G.2 e2800 e2796 :=
  baseFull (.check_const 335 0 0 [] e2796 e2796 rfl s.c124 (by lv) ⟨by decide, by decide⟩)

private theorem h28851 (s : Reads G) : Core.Check G.1 G.2 e15832 e15751 :=
  baseFull (.check_app e2800 e6638 e2796 e9 e2795 e9 e15751 (h28850 s) (.inl rfl) (h4277 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6638] rfl e2795 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28852 (s : Reads G) : Core.Check G.1 G.2 e15844 e15755 :=
  baseFull (.check_app e15832 e15752 e15751 e9 e15750 e9 e15755 (h28851 s) (.inl rfl) (h28536 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15752] rfl e15750 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28853 (s : Reads G) : Core.Check G.1 G.2 e15861 e6638 :=
  baseFull (.check_fvar 3 e6638 ⟨by decide, by decide⟩)

private theorem h28855 (s : Reads G) : Core.Check G.1 G.2 e15862 e15754 :=
  baseFull (.check_app e15844 e15861 e15755 e6638 e15754 e6638 e15754 (h28852 s) (.inl rfl) (h28853 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15861] rfl e15754 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28856 (s : Reads G) : Core.Check G.1 G.2 e15866 e15752 :=
  baseFull (.check_fvar 4 e15752 ⟨by decide, by decide⟩)

private theorem h28858 (s : Reads G) : Core.Check G.1 G.2 e15867 e15753 :=
  baseFull (.check_app e15862 e15866 e15754 e15752 e15753 e15752 e15753 (h28855 s) (.inl rfl) (h28856 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15866] rfl e15753 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28860 (s : Reads G) : Core.Check G.1 G.2 e15868 e256 :=
  baseFull (.check_app e15854 e15867 e15843 e15753 e256 e15753 e256 (h28848 s) (.inl rfl) (h28858 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15867] rfl e256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28861 (s : Reads G) : Core.Check G.1 G.2 e15865 e256 :=
  baseFull (.check_pi e15752 e15864 e15868 e9 e256 4 Level.zero (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e15866] rfl e15864 0 (by decide)) (h28536 s) (.inl rfl) (h28860 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28862 (s : Reads G) : Core.Check G.1 G.2 e15857 e256 :=
  baseFull (.check_pi e6638 e15856 e15865 e9 e256 3 Level.zero (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e15861] rfl e15856 0 (by decide)) (h4277 s) (.inl rfl) (h28861 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28868 (s : Reads G) : Core.Check G.1 G.2 e15870 e15753 :=
  baseFull (.check_fvar 3 e15753 ⟨by decide, by decide⟩)

private theorem h28870 (s : Reads G) : Core.Check G.1 G.2 e15871 e256 :=
  baseFull (.check_app e15854 e15870 e15843 e15753 e256 e15753 e256 (h28848 s) (.inl rfl) (h28868 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15870] rfl e256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29089 (s : Reads G) : Core.Check G.1 G.2 e15893 e256 :=
  baseFull (.check_pi e15857 e15871 e15871 e256 e256 4 (Level.param 0) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e15894] rfl e15871 0 (by decide)) (h28862 s) (.inl rfl) (h28870 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29090 (s : Reads G) : Core.Check G.1 G.2 e15892 e256 :=
  baseFull (.check_pi e15753 e15891 e15893 e9 e256 3 Level.zero (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e15870] rfl e15891 0 (by decide)) (h28542 s) (.inl rfl) (h29089 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29091 (s : Reads G) : Core.Check G.1 G.2 e15889 e6648 :=
  baseFull (.check_pi e15843 e15888 e15892 e2 e256 2 (Level.succ (Level.param 0)) (Level.param 0) (Level.imax (Level.succ (Level.param 0)) (Level.param 0)) (by decide) (by exact plugCorrect [e15854] rfl e15888 0 (by decide)) (h28818 s) (.inl rfl) (h29090 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29092 (s : Reads G) : Core.Check G.1 G.2 e15883 e6648 :=
  baseFull (.check_pi e9 e15882 e15889 e0 e6648 1 (Level.succ Level.zero) (Level.imax (Level.succ (Level.param 0)) (Level.param 0)) (Level.imax (Level.succ (Level.param 0)) (Level.param 0)) (by decide) (by exact plugCorrect [e15752] rfl e15882 0 (by decide)) (h222 s) (.inl rfl) (h29091 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29093 (s : Reads G) : Core.Check G.1 G.2 e2826 e6648 :=
  baseFull (.check_pi e9 e2825 e15883 e0 e6648 0 (Level.succ Level.zero) (Level.imax (Level.succ (Level.param 0)) (Level.param 0)) (Level.imax (Level.succ (Level.param 0)) (Level.param 0)) (by decide) (by exact plugCorrect [e6638] rfl e2825 0 (by decide)) (h222 s) (.inl rfl) (h29092 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29118 (s : Reads G) : Core.Check G.1 G.2 e15894 e15857 :=
  baseFull (.check_fvar 4 e15857 ⟨by decide, by decide⟩)

private theorem h29122 (s : Reads G) : Core.Infer G.1 G.2 e2790 e2789 :=
  baseFull (.infer_const 334 0 0 [] e2789 e2789 rfl s.c123 (by lv) ⟨by decide, by decide⟩)

private theorem h29123 (s : Reads G) : Core.Infer G.1 G.2 e15747 e760 :=
  baseFull (.infer_app e2790 e6638 e2789 e9 e760 e760 (h29122 s) (.inl rfl) (by exact plugCorrect [e6638] rfl e760 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29124 (s : Reads G) : Core.Infer G.1 G.2 e15753 e9 :=
  baseFull (.infer_app e15747 e15752 e760 e9 e9 e9 (h29123 s) (.inl rfl) (by exact plugCorrect [e15752] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29156 (s : Reads G) : Core.Check G.1 G.2 e15904 e6638 :=
  RecordedAndProjection.left s.andProj (h28868 s) rfl

private theorem h29167 (s : Reads G) : Core.Check G.1 G.2 e15909 e15924 :=
  baseFull (.check_app e15894 e15904 e15857 e6638 e15856 e6638 e15924 (h29118 s) (.inl rfl) (h29156 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15904] rfl e15856 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29199 (s : Reads G) : Core.Check G.1 G.2 e15906 e15752 :=
  RecordedAndProjection.right s.andProj (h28868 s) rfl

private theorem h29206 (s : Reads G) : Core.Check G.1 G.2 e15910 e15937 :=
  baseFull (.check_app e15909 e15906 e15924 e15752 e15923 e15752 e15937 (h29167 s) (.inl rfl) (h29199 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15906] rfl e15923 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29208 (s : Reads G) : Core.Check G.1 G.2 e15908 e15938 :=
  baseFull (.check_lam e15857 e15907 e15910 e15937 e15937 e256 4 (Level.param 0) (by decide) (by exact plugCorrect [e15894] rfl e15907 0 (by decide)) (h28862 s) (.inl rfl) (h29206 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29219 (s : Reads G) : Core.Check G.1 G.2 e15903 e15943 :=
  baseFull (.check_lam e15753 e15902 e15908 e15938 e15942 e9 3 Level.zero (by decide) (by exact plugCorrect [e15870] rfl e15902 0 (by decide)) (h28542 s) (.inl rfl) (h29208 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29233 (s : Reads G) : Core.Check G.1 G.2 e15901 e15947 :=
  baseFull (.check_lam e15843 e15900 e15903 e15943 e15946 e2 2 (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e15854] rfl e15900 0 (by decide)) (h28818 s) (.inl rfl) (h29219 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29266 (s : Reads G) : Core.Check G.1 G.2 e15898 e15954 :=
  baseFull (.check_lam e9 e15897 e15901 e15947 e15953 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e15752] rfl e15897 0 (by decide)) (h222 s) (.inl rfl) (h29233 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29307 (s : Reads G) : Core.Check G.1 G.2 e2835 e15962 :=
  baseFull (.check_lam e9 e2834 e15898 e15954 e15961 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6638] rfl e2834 0 (by decide)) (h222 s) (.inl rfl) (h29266 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29335 (s : Reads G) : Core.Infer G.1 G.2 e2800 e2796 :=
  baseFull (.infer_const 335 0 0 [] e2796 e2796 rfl s.c124 (by lv) ⟨by decide, by decide⟩)

private theorem h29336 (s : Reads G) : Core.Infer G.1 G.2 e15832 e15751 :=
  baseFull (.infer_app e2800 e6638 e2796 e9 e2795 e15751 (h29335 s) (.inl rfl) (by exact plugCorrect [e6638] rfl e2795 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29337 (s : Reads G) : Core.Infer G.1 G.2 e15844 e15755 :=
  baseFull (.infer_app e15832 e15752 e15751 e9 e15750 e15755 (h29336 s) (.inl rfl) (by exact plugCorrect [e15752] rfl e15750 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29338 (s : Reads G) : Core.Infer G.1 G.2 e15921 e15754 :=
  baseFull (.infer_app e15844 e15904 e15755 e6638 e15754 e15754 (h29337 s) (.inl rfl) (by exact plugCorrect [e15904] rfl e15754 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29340 (s : Reads G) : Core.Infer G.1 G.2 e15936 e15753 :=
  baseFull (.infer_app e15921 e15906 e15754 e15752 e15753 e15753 (h29338 s) (.inl rfl) (by exact plugCorrect [e15906] rfl e15753 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29341 (s : Reads G) : Core.Infer G.1 G.2 e15870 e15753 :=
  baseFull (.infer_fvar 3 e15753 ⟨by decide, by decide⟩)

private theorem h29348 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e15936 1 :=
  baseFull (.normal_shape e15936 1 (.inl rfl) (NatAddGo.shapeConst (IotaWitness.spine 335 [] [e6638,e15752,e15904,e15906]) s.elim124 s.plain124))

private theorem h29351 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e15870 1 :=
  baseFull (.normal_shape e15870 1 (.inl rfl) (.shape_other _ e15870 [] (Spine.spine_head e15870 (fun _ _ h => nomatch h)) (by trivial)))

private theorem h29352 (s : Reads G) : Core.DefEq G.1 G.2 e15936 e15870 true :=
  baseFull (.defeq_irrel e15936 e15870 e15753 e9 e15753 Level.zero true true (by decide) (by decide) (h29340 s) (h29124 s) (.inl rfl) rfl (h29341 s) (fun h => (h rfl).elim) (h29348 s) (h29351 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h29358 (s : Reads G) : Core.DefEq G.1 G.2 e15937 e15871 true :=
  baseFull (.defeq_app e15854 e15936 e15854 e15870 true true (fun h => (h rfl).elim) (fun _ => h29352 s) (.shape_other _ e15854 [e15936] (Spine.spine_app _ e15936 _ [] (Spine.spine_head e15854 (fun _ _ h => nomatch h))) (by trivial)) (.shape_other _ e15854 [e15870] (Spine.spine_app _ e15870 _ [] (Spine.spine_head e15854 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h29359 (s : Reads G) : Core.DefEq G.1 G.2 e15938 e15893 true :=
  baseFull (.defeq_pi e15857 e15857 e15937 e15871 e15937 e15871 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e15894] rfl e15937 0 (by decide)) (by exact plugCorrect [e15894] rfl e15871 0 (by decide)) (fun _ => h29358 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h29360 (s : Reads G) : Core.DefEq G.1 G.2 e15943 e15892 true :=
  baseFull (.defeq_pi e15753 e15753 e15942 e15891 e15938 e15893 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e15870] rfl e15942 0 (by decide)) (by exact plugCorrect [e15870] rfl e15891 0 (by decide)) (fun _ => h29359 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h29361 (s : Reads G) : Core.DefEq G.1 G.2 e15947 e15889 true :=
  baseFull (.defeq_pi e15843 e15843 e15946 e15888 e15943 e15892 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e15854] rfl e15946 0 (by decide)) (by exact plugCorrect [e15854] rfl e15888 0 (by decide)) (fun _ => h29360 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h29362 (s : Reads G) : Core.DefEq G.1 G.2 e15954 e15883 true :=
  baseFull (.defeq_pi e9 e9 e15953 e15882 e15947 e15889 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e15752] rfl e15953 0 (by decide)) (by exact plugCorrect [e15752] rfl e15882 0 (by decide)) (fun _ => h29361 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h29363 (s : Reads G) : Core.DefEq G.1 G.2 e15962 e2826 true :=
  baseFull (.defeq_pi e9 e9 e15961 e2825 e15954 e15883 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6638] rfl e15961 0 (by decide)) (by exact plugCorrect [e6638] rfl e2825 0 (by decide)) (fun _ => h29362 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e2826
def declValue : Expr := e2835
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "And") "casesOn"),1,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 1; decide⟩ (Level.imax (Level.succ (Level.param 0)) (Level.param 0))
    ⟨_,h29093 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 1; decide⟩,_,h29307 s,.inr (relax (h29363 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 334 => (ConLeche.Name.str .anonymous "And")
  | 335 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "And") "intro")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 1000).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1000)) := by decide

end VLean.TermAdmission.NatProofAndCasesOn
