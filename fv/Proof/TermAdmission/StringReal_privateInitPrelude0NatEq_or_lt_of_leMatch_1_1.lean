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

namespace VLean.TermAdmission.StringReal_privateInitPrelude0NatEq_or_lt_of_leMatch_1_1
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


private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e4 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e6 : Expr := (Expr.app e4 e5)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e12 : Expr := (Expr.pi e6 e11)
private abbrev e13 : Expr := (Expr.pi e2 e12)
private abbrev e19 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e20 : Expr := (Expr.app e19 e1)
private abbrev e467 : Expr := (Expr.const 337 [])
private abbrev e468 : Expr := (Expr.app e467 e7)
private abbrev e469 : Expr := (Expr.app e468 e5)
private abbrev e470 : Expr := (Expr.pi e469 e9)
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
private abbrev e123 : Expr := (Expr.pi e9 e9)
private abbrev e466 : Expr := (Expr.pi e9 e123)
private abbrev e473 : Expr := (Expr.pi e7 e472)
private abbrev e474 : Expr := (Expr.pi e9 e473)
private abbrev e475 : Expr := (Expr.pi e9 e474)
private abbrev e482 : Expr := (Expr.pi e5 e472)
private abbrev e483 : Expr := (Expr.pi e9 e482)
private abbrev e484 : Expr := (Expr.pi e9 e483)
private abbrev e119 : Expr := (Expr.sort (Level.param 0))
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e735 : Expr := (Expr.pi e119 e22)
private abbrev e4355 : Expr := (Expr.app e19 e5)
private abbrev e4356 : Expr := (Expr.pi e4355 e11)
private abbrev e4357 : Expr := (Expr.pi e0 e4356)
private abbrev e17 : Expr := (Expr.const 79 [Level.zero])
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4358 : Expr := (Expr.pi e20 e29)
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e40 : Expr := (Expr.const 80 [])
private abbrev e41 : Expr := (Expr.app e18 e40)
private abbrev e4352 : Expr := (Expr.fvar 0 e1)
private abbrev e4522 : Expr := (Expr.fvar 1 e1)
private abbrev e5229 : Expr := (Expr.app e41 e4352)
private abbrev e531 : Expr := (Expr.const 1115 [])
private abbrev e6180 : Expr := (Expr.app e5229 e4522)
private abbrev e6213 : Expr := (Expr.fvar 3 e6180)
private abbrev e6418 : Expr := (Expr.pi e0 e22)
private abbrev e736 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e737 : Expr := (Expr.app e736 e1)
private abbrev e6942 : Expr := (Expr.app e737 e4352)
private abbrev e6968 : Expr := (Expr.app e6942 e4522)
private abbrev e6969 : Expr := (Expr.app e467 e6968)
private abbrev e6970 : Expr := (Expr.app e6969 e6180)
private abbrev e6971 : Expr := (Expr.pi e6970 e9)
private abbrev e6986 : Expr := (Expr.fvar 2 e6970)
private abbrev e6987 : Expr := (Expr.fvar 2 e6971)
private abbrev e7003 : Expr := (Expr.app e6969 e7)
private abbrev e7004 : Expr := (Expr.pi e6968 e7003)
private abbrev e7005 : Expr := (Expr.pi e9 e7004)
private abbrev e6972 : Expr := (Expr.app e476 e6968)
private abbrev e7006 : Expr := (Expr.pi e6968 e6970)
private abbrev e6973 : Expr := (Expr.app e6972 e6180)
private abbrev e7000 : Expr := (Expr.fvar 3 e6968)
private abbrev e7001 : Expr := (Expr.app e6973 e7000)
private abbrev e7002 : Expr := (Expr.app e6987 e7001)
private abbrev e6974 : Expr := (Expr.app e6973 e5)
private abbrev e6988 : Expr := (Expr.app e6987 e6974)
private abbrev e6989 : Expr := (Expr.pi e6968 e6988)
private abbrev e7010 : Expr := (Expr.pi e5 e7003)
private abbrev e7011 : Expr := (Expr.pi e9 e7010)
private abbrev e6977 : Expr := (Expr.app e485 e6968)
private abbrev e7012 : Expr := (Expr.pi e6180 e6970)
private abbrev e6978 : Expr := (Expr.app e6977 e6180)
private abbrev e7008 : Expr := (Expr.app e6978 e6213)
private abbrev e7009 : Expr := (Expr.app e6987 e7008)
private abbrev e6979 : Expr := (Expr.app e6978 e5)
private abbrev e6990 : Expr := (Expr.app e6987 e6979)
private abbrev e6991 : Expr := (Expr.pi e6180 e6990)
private abbrev e6996 : Expr := (Expr.fvar 3 e6970)
private abbrev e6997 : Expr := (Expr.app e6987 e6996)
private abbrev e6998 : Expr := (Expr.pi e6991 e6997)
private abbrev e7013 : Expr := (Expr.fvar 4 e6991)
private abbrev e6999 : Expr := (Expr.pi e6989 e6998)
private abbrev e7007 : Expr := (Expr.fvar 4 e6989)
private abbrev e6992 : Expr := (Expr.app e6987 e8)
private abbrev e6993 : Expr := (Expr.pi e6991 e6992)
private abbrev e6994 : Expr := (Expr.pi e6989 e6993)
private abbrev e6995 : Expr := (Expr.pi e6970 e6994)
private abbrev e6975 : Expr := (Expr.app e8 e6974)
private abbrev e6976 : Expr := (Expr.pi e6968 e6975)
private abbrev e6980 : Expr := (Expr.app e127 e6979)
private abbrev e6981 : Expr := (Expr.pi e6180 e6980)
private abbrev e6982 : Expr := (Expr.pi e6981 e147)
private abbrev e6983 : Expr := (Expr.pi e6976 e6982)
private abbrev e6984 : Expr := (Expr.pi e6970 e6983)
private abbrev e6985 : Expr := (Expr.pi e6971 e6984)
private abbrev e6943 : Expr := (Expr.app e6942 e5)
private abbrev e6944 : Expr := (Expr.app e467 e6943)
private abbrev e6150 : Expr := (Expr.app e5229 e5)
private abbrev e6945 : Expr := (Expr.app e6944 e6150)
private abbrev e6946 : Expr := (Expr.pi e6945 e9)
private abbrev e6947 : Expr := (Expr.app e6942 e7)
private abbrev e6948 : Expr := (Expr.app e467 e6947)
private abbrev e6156 : Expr := (Expr.app e5229 e7)
private abbrev e6949 : Expr := (Expr.app e6948 e6156)
private abbrev e6950 : Expr := (Expr.app e6942 e8)
private abbrev e6951 : Expr := (Expr.app e6942 e127)
private abbrev e6952 : Expr := (Expr.app e476 e6951)
private abbrev e6161 : Expr := (Expr.app e5229 e127)
private abbrev e6953 : Expr := (Expr.app e6952 e6161)
private abbrev e6954 : Expr := (Expr.app e6953 e5)
private abbrev e6955 : Expr := (Expr.app e8 e6954)
private abbrev e6956 : Expr := (Expr.pi e6950 e6955)
private abbrev e6957 : Expr := (Expr.app e6942 e132)
private abbrev e6958 : Expr := (Expr.app e485 e6957)
private abbrev e6168 : Expr := (Expr.app e5229 e132)
private abbrev e6959 : Expr := (Expr.app e6958 e6168)
private abbrev e6960 : Expr := (Expr.app e6959 e5)
private abbrev e6961 : Expr := (Expr.app e127 e6960)
private abbrev e6962 : Expr := (Expr.pi e6161 e6961)
private abbrev e6963 : Expr := (Expr.pi e6962 e147)
private abbrev e6964 : Expr := (Expr.pi e6956 e6963)
private abbrev e6965 : Expr := (Expr.pi e6949 e6964)
private abbrev e6966 : Expr := (Expr.pi e6946 e6965)
private abbrev e6967 : Expr := (Expr.pi e1 e6966)
private abbrev e744 : Expr := (Expr.app e737 e7)
private abbrev e892 : Expr := (Expr.app e744 e5)
private abbrev e893 : Expr := (Expr.app e467 e892)
private abbrev e658 : Expr := (Expr.app e41 e7)
private abbrev e659 : Expr := (Expr.app e658 e5)
private abbrev e894 : Expr := (Expr.app e893 e659)
private abbrev e895 : Expr := (Expr.pi e894 e9)
private abbrev e749 : Expr := (Expr.app e737 e8)
private abbrev e896 : Expr := (Expr.app e749 e7)
private abbrev e897 : Expr := (Expr.app e467 e896)
private abbrev e668 : Expr := (Expr.app e41 e8)
private abbrev e669 : Expr := (Expr.app e668 e7)
private abbrev e898 : Expr := (Expr.app e897 e669)
private abbrev e751 : Expr := (Expr.app e737 e127)
private abbrev e899 : Expr := (Expr.app e751 e8)
private abbrev e759 : Expr := (Expr.app e737 e132)
private abbrev e900 : Expr := (Expr.app e759 e127)
private abbrev e901 : Expr := (Expr.app e476 e900)
private abbrev e676 : Expr := (Expr.app e41 e132)
private abbrev e677 : Expr := (Expr.app e676 e127)
private abbrev e902 : Expr := (Expr.app e901 e677)
private abbrev e903 : Expr := (Expr.app e902 e5)
private abbrev e904 : Expr := (Expr.app e8 e903)
private abbrev e905 : Expr := (Expr.pi e899 e904)
private abbrev e906 : Expr := (Expr.app e737 e169)
private abbrev e907 : Expr := (Expr.app e906 e132)
private abbrev e908 : Expr := (Expr.app e485 e907)
private abbrev e685 : Expr := (Expr.app e41 e169)
private abbrev e686 : Expr := (Expr.app e685 e132)
private abbrev e909 : Expr := (Expr.app e908 e686)
private abbrev e910 : Expr := (Expr.app e909 e5)
private abbrev e911 : Expr := (Expr.app e127 e910)
private abbrev e912 : Expr := (Expr.pi e677 e911)
private abbrev e913 : Expr := (Expr.pi e912 e147)
private abbrev e914 : Expr := (Expr.pi e905 e913)
private abbrev e915 : Expr := (Expr.pi e898 e914)
private abbrev e916 : Expr := (Expr.pi e895 e915)
private abbrev e917 : Expr := (Expr.pi e1 e916)
private abbrev e918 : Expr := (Expr.pi e1 e917)
private abbrev e7066 : Expr := (Expr.app e6969 e5)
private abbrev e7067 : Expr := (Expr.pi e7066 e9)
private abbrev e7068 : Expr := (Expr.app e6972 e127)
private abbrev e7069 : Expr := (Expr.app e7068 e5)
private abbrev e7070 : Expr := (Expr.app e8 e7069)
private abbrev e7071 : Expr := (Expr.pi e6968 e7070)
private abbrev e7072 : Expr := (Expr.app e6977 e132)
private abbrev e7073 : Expr := (Expr.app e7072 e5)
private abbrev e7074 : Expr := (Expr.app e127 e7073)
private abbrev e7075 : Expr := (Expr.pi e127 e7074)
private abbrev e7076 : Expr := (Expr.pi e7075 e147)
private abbrev e7077 : Expr := (Expr.pi e7071 e7076)
private abbrev e7078 : Expr := (Expr.pi e7003 e7077)
private abbrev e7079 : Expr := (Expr.pi e7067 e7078)
private abbrev e7080 : Expr := (Expr.pi e9 e7079)
private abbrev e7030 : Expr := (Expr.app e531 e6968)
private abbrev e7031 : Expr := (Expr.app e7030 e6180)
private abbrev e7043 : Expr := (Expr.app e6987 e5)
private abbrev e7044 : Expr := (Expr.lam e6970 e7043)
private abbrev e7081 : Expr := (Expr.app e7044 e6974)
private abbrev e7082 : Expr := (Expr.pi e6968 e7081)
private abbrev e7083 : Expr := (Expr.app e7044 e6979)
private abbrev e7084 : Expr := (Expr.pi e6180 e7083)
private abbrev e7085 : Expr := (Expr.app e7044 e8)
private abbrev e7086 : Expr := (Expr.pi e7084 e7085)
private abbrev e7087 : Expr := (Expr.pi e7082 e7086)
private abbrev e7088 : Expr := (Expr.pi e6970 e7087)
private abbrev e7045 : Expr := (Expr.app e7031 e7044)
private abbrev e7089 : Expr := (Expr.app e7044 e6996)
private abbrev e7090 : Expr := (Expr.pi e7084 e7089)
private abbrev e7091 : Expr := (Expr.pi e7082 e7090)
private abbrev e7052 : Expr := (Expr.app e7045 e6996)
private abbrev e7092 : Expr := (Expr.fvar 5 e6968)
private abbrev e7094 : Expr := (Expr.app e6973 e7092)
private abbrev e7095 : Expr := (Expr.app e6987 e7094)
private abbrev e7093 : Expr := (Expr.app e7007 e7092)
private abbrev e7057 : Expr := (Expr.app e7007 e5)
private abbrev e7058 : Expr := (Expr.lam e6968 e7057)
private abbrev e7096 : Expr := (Expr.app e7044 e7001)
private abbrev e7059 : Expr := (Expr.app e7052 e7058)
private abbrev e7062 : Expr := (Expr.fvar 5 e6991)
private abbrev e7097 : Expr := (Expr.fvar 6 e6180)
private abbrev e7099 : Expr := (Expr.app e6978 e7097)
private abbrev e7100 : Expr := (Expr.app e6987 e7099)
private abbrev e7098 : Expr := (Expr.app e7062 e7097)
private abbrev e7063 : Expr := (Expr.app e7062 e5)
private abbrev e7064 : Expr := (Expr.lam e6180 e7063)
private abbrev e7101 : Expr := (Expr.app e7044 e7008)
private abbrev e7065 : Expr := (Expr.app e7059 e7064)
private abbrev e7102 : Expr := (Expr.pi e6991 e7089)
private abbrev e521 : Expr := (Expr.app e7 e5)
private abbrev e7037 : Expr := (Expr.lam e6180 e521)
private abbrev e7060 : Expr := (Expr.app e7059 e7037)
private abbrev e7061 : Expr := (Expr.lam e6991 e7060)
private abbrev e7103 : Expr := (Expr.pi e6989 e7102)
private abbrev e228 : Expr := (Expr.app e8 e5)
private abbrev e7035 : Expr := (Expr.lam e6968 e228)
private abbrev e7053 : Expr := (Expr.app e7052 e7035)
private abbrev e7054 : Expr := (Expr.app e7053 e7037)
private abbrev e7055 : Expr := (Expr.lam e6991 e7054)
private abbrev e7056 : Expr := (Expr.lam e6989 e7055)
private abbrev e7104 : Expr := (Expr.pi e6991 e7085)
private abbrev e7105 : Expr := (Expr.pi e6989 e7104)
private abbrev e7106 : Expr := (Expr.pi e6970 e7105)
private abbrev e7046 : Expr := (Expr.app e7045 e8)
private abbrev e7047 : Expr := (Expr.app e7046 e7035)
private abbrev e7048 : Expr := (Expr.app e7047 e7037)
private abbrev e7049 : Expr := (Expr.lam e6991 e7048)
private abbrev e7050 : Expr := (Expr.lam e6989 e7049)
private abbrev e7051 : Expr := (Expr.lam e6970 e7050)
private abbrev e281 : Expr := (Expr.app e132 e5)
private abbrev e7032 : Expr := (Expr.lam e6970 e281)
private abbrev e7107 : Expr := (Expr.app e7032 e8)
private abbrev e7108 : Expr := (Expr.pi e6981 e7107)
private abbrev e7109 : Expr := (Expr.pi e6976 e7108)
private abbrev e7110 : Expr := (Expr.pi e6970 e7109)
private abbrev e7111 : Expr := (Expr.pi e6971 e7110)
private abbrev e7033 : Expr := (Expr.app e7031 e7032)
private abbrev e7034 : Expr := (Expr.app e7033 e8)
private abbrev e7036 : Expr := (Expr.app e7034 e7035)
private abbrev e7038 : Expr := (Expr.app e7036 e7037)
private abbrev e7039 : Expr := (Expr.lam e6981 e7038)
private abbrev e7040 : Expr := (Expr.lam e6976 e7039)
private abbrev e7041 : Expr := (Expr.lam e6970 e7040)
private abbrev e7042 : Expr := (Expr.lam e6971 e7041)
private abbrev e7016 : Expr := (Expr.app e467 e6957)
private abbrev e7017 : Expr := (Expr.app e7016 e6168)
private abbrev e7018 : Expr := (Expr.lam e7017 e281)
private abbrev e7112 : Expr := (Expr.app e7018 e8)
private abbrev e7113 : Expr := (Expr.pi e6962 e7112)
private abbrev e7114 : Expr := (Expr.pi e6956 e7113)
private abbrev e7115 : Expr := (Expr.pi e6949 e7114)
private abbrev e7116 : Expr := (Expr.pi e6946 e7115)
private abbrev e7117 : Expr := (Expr.pi e1 e7116)
private abbrev e7014 : Expr := (Expr.app e531 e6957)
private abbrev e7015 : Expr := (Expr.app e7014 e6168)
private abbrev e7019 : Expr := (Expr.app e7015 e7018)
private abbrev e7020 : Expr := (Expr.app e7019 e8)
private abbrev e7021 : Expr := (Expr.lam e6957 e228)
private abbrev e7022 : Expr := (Expr.app e7020 e7021)
private abbrev e7023 : Expr := (Expr.lam e6168 e521)
private abbrev e7024 : Expr := (Expr.app e7022 e7023)
private abbrev e7025 : Expr := (Expr.lam e6962 e7024)
private abbrev e7026 : Expr := (Expr.lam e6956 e7025)
private abbrev e7027 : Expr := (Expr.lam e6949 e7026)
private abbrev e7028 : Expr := (Expr.lam e6946 e7027)
private abbrev e7029 : Expr := (Expr.lam e1 e7028)
private abbrev e921 : Expr := (Expr.app e467 e907)
private abbrev e922 : Expr := (Expr.app e921 e686)
private abbrev e923 : Expr := (Expr.lam e922 e281)
private abbrev e7118 : Expr := (Expr.app e923 e8)
private abbrev e7119 : Expr := (Expr.pi e912 e7118)
private abbrev e7120 : Expr := (Expr.pi e905 e7119)
private abbrev e7121 : Expr := (Expr.pi e898 e7120)
private abbrev e7122 : Expr := (Expr.pi e895 e7121)
private abbrev e7123 : Expr := (Expr.pi e1 e7122)
private abbrev e7124 : Expr := (Expr.pi e1 e7123)
private abbrev e919 : Expr := (Expr.app e531 e907)
private abbrev e920 : Expr := (Expr.app e919 e686)
private abbrev e924 : Expr := (Expr.app e920 e923)
private abbrev e925 : Expr := (Expr.app e924 e8)
private abbrev e926 : Expr := (Expr.lam e907 e228)
private abbrev e927 : Expr := (Expr.app e925 e926)
private abbrev e928 : Expr := (Expr.lam e686 e521)
private abbrev e929 : Expr := (Expr.app e927 e928)
private abbrev e930 : Expr := (Expr.lam e912 e929)
private abbrev e931 : Expr := (Expr.lam e905 e930)
private abbrev e932 : Expr := (Expr.lam e898 e931)
private abbrev e933 : Expr := (Expr.lam e895 e932)
private abbrev e934 : Expr := (Expr.lam e1 e933)
private abbrev e935 : Expr := (Expr.lam e1 e934)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 79 1 e13 0
  c4 : G.1.constType 80 0 e20 0
  c38 : G.1.constType 1115 0 e496 0
  c39 : G.1.constType 337 0 e466 0
  c40 : G.1.constType 338 0 e475 0
  c41 : G.1.constType 339 0 e484 0
  c59 : G.1.constType 170 1 e735 0

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h20 (s : Reads G) : Core.Check G.1 G.2 e17 e4357 :=
  baseFull (.check_const 79 1 0 [Level.zero] e13 e4357 rfl s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h31 (s : Reads G) : Core.Check G.1 G.2 e18 e4358 :=
  baseFull (.check_app e17 e1 e4357 e0 e4356 e0 e4358 (h20 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4356 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33 (s : Reads G) : Core.Check G.1 G.2 e40 e20 :=
  baseFull (.check_const 80 0 0 [] e20 e20 rfl s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h35 (s : Reads G) : Core.Check G.1 G.2 e41 e29 :=
  baseFull (.check_app e18 e40 e4358 e20 e29 e20 e29 (h31 s) (.inl rfl) (h33 s) (fun h => (h rfl).elim) (by exact plugCorrect [e40] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h71 (s : Reads G) : Core.Check G.1 G.2 e4352 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h221 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h659 (s : Reads G) : Core.Check G.1 G.2 e4522 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h2722 (s : Reads G) : Core.Check G.1 G.2 e5229 e28 :=
  baseFull (.check_app e41 e4352 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3971 (s : Reads G) : Core.Check G.1 G.2 e467 e466 :=
  baseFull (.check_const 337 0 0 [] e466 e466 rfl s.c39 (by lv) ⟨by decide, by decide⟩)

private theorem h4012 (s : Reads G) : Core.Check G.1 G.2 e476 e475 :=
  baseFull (.check_const 338 0 0 [] e475 e475 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h4033 (s : Reads G) : Core.Check G.1 G.2 e485 e484 :=
  baseFull (.check_const 339 0 0 [] e484 e484 rfl s.c41 (by lv) ⟨by decide, by decide⟩)

private theorem h4383 (s : Reads G) : Core.Check G.1 G.2 e531 e496 :=
  baseFull (.check_const 1115 0 0 [] e496 e496 rfl s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h5340 (s : Reads G) : Core.Check G.1 G.2 e6180 e9 :=
  baseFull (.check_app e5229 e4522 e28 e1 e9 e1 e9 (h2722 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5402 (s : Reads G) : Core.Check G.1 G.2 e6213 e6180 :=
  baseFull (.check_fvar 3 e6180 ⟨by decide, by decide⟩)

private theorem h6011 (s : Reads G) : Core.Check G.1 G.2 e736 e6418 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e735 e6418 rfl s.c59 (by lv) ⟨by decide, by decide⟩)

private theorem h6015 (s : Reads G) : Core.Check G.1 G.2 e737 e29 :=
  baseFull (.check_app e736 e1 e6418 e0 e22 e0 e29 (h6011 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7726 (s : Reads G) : Core.Check G.1 G.2 e6942 e28 :=
  baseFull (.check_app e737 e4352 e29 e1 e28 e1 e28 (h6015 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7727 (s : Reads G) : Core.Check G.1 G.2 e6968 e9 :=
  baseFull (.check_app e6942 e4522 e28 e1 e9 e1 e9 (h7726 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7729 (s : Reads G) : Core.Check G.1 G.2 e6969 e123 :=
  baseFull (.check_app e467 e6968 e466 e9 e123 e9 e123 (h3971 s) (.inl rfl) (h7727 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6968] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7730 (s : Reads G) : Core.Check G.1 G.2 e6970 e9 :=
  baseFull (.check_app e6969 e6180 e123 e9 e9 e9 e9 (h7729 s) (.inl rfl) (h5340 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6180] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7732 (s : Reads G) : Core.Check G.1 G.2 e6971 e0 :=
  baseFull (.check_pi e6970 e9 e9 e9 e0 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6986] rfl e9 0 (by decide)) (h7730 s) (.inl rfl) (h221 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h7764 (s : Reads G) : Core.Check G.1 G.2 e6987 e6971 :=
  baseFull (.check_fvar 2 e6971 ⟨by decide, by decide⟩)

private theorem h7775 (s : Reads G) : Core.Check G.1 G.2 e6972 e7005 :=
  baseFull (.check_app e476 e6968 e475 e9 e474 e9 e7005 (h4012 s) (.inl rfl) (h7727 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6968] rfl e474 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7780 (s : Reads G) : Core.Check G.1 G.2 e6973 e7006 :=
  baseFull (.check_app e6972 e6180 e7005 e9 e7004 e9 e7006 (h7775 s) (.inl rfl) (h5340 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6180] rfl e7004 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7781 (s : Reads G) : Core.Check G.1 G.2 e7000 e6968 :=
  baseFull (.check_fvar 3 e6968 ⟨by decide, by decide⟩)

private theorem h7783 (s : Reads G) : Core.Check G.1 G.2 e7001 e6970 :=
  baseFull (.check_app e6973 e7000 e7006 e6968 e6970 e6968 e6970 (h7780 s) (.inl rfl) (h7781 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7000] rfl e6970 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7785 (s : Reads G) : Core.Check G.1 G.2 e7002 e9 :=
  baseFull (.check_app e6987 e7001 e6971 e6970 e9 e6970 e9 (h7764 s) (.inl rfl) (h7783 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7001] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7786 (s : Reads G) : Core.Check G.1 G.2 e6989 e9 :=
  baseFull (.check_pi e6968 e6988 e7002 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e7000] rfl e6988 0 (by decide)) (h7727 s) (.inl rfl) (h7785 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h7795 (s : Reads G) : Core.Check G.1 G.2 e6977 e7011 :=
  baseFull (.check_app e485 e6968 e484 e9 e483 e9 e7011 (h4033 s) (.inl rfl) (h7727 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6968] rfl e483 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7798 (s : Reads G) : Core.Check G.1 G.2 e6978 e7012 :=
  baseFull (.check_app e6977 e6180 e7011 e9 e7010 e9 e7012 (h7795 s) (.inl rfl) (h5340 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6180] rfl e7010 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7800 (s : Reads G) : Core.Check G.1 G.2 e7008 e6970 :=
  baseFull (.check_app e6978 e6213 e7012 e6180 e6970 e6180 e6970 (h7798 s) (.inl rfl) (h5402 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6213] rfl e6970 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7802 (s : Reads G) : Core.Check G.1 G.2 e7009 e9 :=
  baseFull (.check_app e6987 e7008 e6971 e6970 e9 e6970 e9 (h7764 s) (.inl rfl) (h7800 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7008] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7803 (s : Reads G) : Core.Check G.1 G.2 e6991 e9 :=
  baseFull (.check_pi e6180 e6990 e7009 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6213] rfl e6990 0 (by decide)) (h5340 s) (.inl rfl) (h7802 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h7805 (s : Reads G) : Core.Check G.1 G.2 e6996 e6970 :=
  baseFull (.check_fvar 3 e6970 ⟨by decide, by decide⟩)

private theorem h7807 (s : Reads G) : Core.Check G.1 G.2 e6997 e9 :=
  baseFull (.check_app e6987 e6996 e6971 e6970 e9 e6970 e9 (h7764 s) (.inl rfl) (h7805 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6996] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7808 (s : Reads G) : Core.Check G.1 G.2 e6998 e9 :=
  baseFull (.check_pi e6991 e6997 e6997 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e7013] rfl e6997 0 (by decide)) (h7803 s) (.inl rfl) (h7807 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h7809 (s : Reads G) : Core.Check G.1 G.2 e6999 e9 :=
  baseFull (.check_pi e6989 e6998 e6998 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e7007] rfl e6998 0 (by decide)) (h7786 s) (.inl rfl) (h7808 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h7810 (s : Reads G) : Core.Check G.1 G.2 e6995 e9 :=
  baseFull (.check_pi e6970 e6994 e6999 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6996] rfl e6994 0 (by decide)) (h7730 s) (.inl rfl) (h7809 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h7811 (s : Reads G) : Core.Check G.1 G.2 e6985 e9 :=
  baseFull (.check_pi e6971 e6984 e6995 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6987] rfl e6984 0 (by decide)) (h7732 s) (.inl rfl) (h7810 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h7812 (s : Reads G) : Core.Check G.1 G.2 e6967 e9 :=
  baseFull (.check_pi e1 e6966 e6985 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e6966 0 (by decide)) (h1 s) (.inl rfl) (h7811 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h7813 (s : Reads G) : Core.Check G.1 G.2 e918 e9 :=
  baseFull (.check_pi e1 e917 e6967 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e917 0 (by decide)) (h1 s) (.inl rfl) (h7812 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h7920 (s : Reads G) : Core.Check G.1 G.2 e7030 e7080 :=
  baseFull (.check_app e531 e6968 e496 e9 e495 e9 e7080 (h4383 s) (.inl rfl) (h7727 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6968] rfl e495 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7943 (s : Reads G) : Core.Check G.1 G.2 e7031 e6985 :=
  baseFull (.check_app e7030 e6180 e7080 e9 e7079 e9 e6985 (h7920 s) (.inl rfl) (h5340 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6180] rfl e7079 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7948 (s : Reads G) : Core.Check G.1 G.2 e7044 e6971 :=
  baseFull (.check_lam e6970 e7043 e6997 e9 e9 e9 3 Level.zero (by decide) (by exact plugCorrect [e6996] rfl e7043 0 (by decide)) (h7730 s) (.inl rfl) (h7807 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7966 (s : Reads G) : Core.Check G.1 G.2 e7045 e7088 :=
  baseFull (.check_app e7031 e7044 e6985 e6971 e6984 e6971 e7088 (h7943 s) (.inl rfl) (h7948 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7044] rfl e6984 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7973 (s : Reads G) : Core.Check G.1 G.2 e7052 e7091 :=
  baseFull (.check_app e7045 e6996 e7088 e6970 e7087 e6970 e7091 (h7966 s) (.inl rfl) (h7805 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6996] rfl e7087 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7978 (s : Reads G) : Core.Check G.1 G.2 e7007 e6989 :=
  baseFull (.check_fvar 4 e6989 ⟨by decide, by decide⟩)

private theorem h7979 (s : Reads G) : Core.Check G.1 G.2 e7092 e6968 :=
  baseFull (.check_fvar 5 e6968 ⟨by decide, by decide⟩)

private theorem h7984 (s : Reads G) : Core.Check G.1 G.2 e7093 e7095 :=
  baseFull (.check_app e7007 e7092 e6989 e6968 e6988 e6968 e7095 (h7978 s) (.inl rfl) (h7979 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7092] rfl e6988 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7990 (s : Reads G) : Core.Check G.1 G.2 e7058 e6989 :=
  baseFull (.check_lam e6968 e7057 e7093 e7095 e6988 e9 5 Level.zero (by decide) (by exact plugCorrect [e7092] rfl e7057 0 (by decide)) (h7727 s) (.inl rfl) (h7984 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7997 (s : Reads G) : Core.Red G.1 G.2 e7096 e7002 :=
  baseFull (.red_beta e6970 e7043 e7001 e7002 (by exact plugCorrect [e7001] rfl e7043 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8001 (s : Reads G) : Core.DefEq G.1 G.2 e7096 e7002 true :=
  baseFull (.defeq_red e7096 e7002 e7002 true true false (h7997 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6987 [e7001] (Spine.spine_app _ e7001 _ [] (Spine.spine_head e6987 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8002 (s : Reads G) : Core.DefEq G.1 G.2 e7002 e7096 true :=
  baseFull (.defeq_symm e7002 e7096 true true (h8001 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8003 (s : Reads G) : Core.DefEq G.1 G.2 e6989 e7082 true :=
  baseFull (.defeq_pi e6968 e6968 e6988 e7081 e7002 e7096 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e7000] rfl e6988 0 (by decide)) (by exact plugCorrect [e7000] rfl e7081 0 (by decide)) (fun _ => h8002 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h8005 (s : Reads G) : Core.Check G.1 G.2 e7059 e7090 :=
  baseFull (.check_app e7052 e7058 e7091 e7082 e7090 e6989 e7090 (h7973 s) (.inl rfl) (h7990 s) (fun _ => h8003 s) (by exact plugCorrect [e7058] rfl e7090 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8010 (s : Reads G) : Core.Check G.1 G.2 e7062 e6991 :=
  baseFull (.check_fvar 5 e6991 ⟨by decide, by decide⟩)

private theorem h8011 (s : Reads G) : Core.Check G.1 G.2 e7097 e6180 :=
  baseFull (.check_fvar 6 e6180 ⟨by decide, by decide⟩)

private theorem h8016 (s : Reads G) : Core.Check G.1 G.2 e7098 e7100 :=
  baseFull (.check_app e7062 e7097 e6991 e6180 e6990 e6180 e7100 (h8010 s) (.inl rfl) (h8011 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7097] rfl e6990 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8022 (s : Reads G) : Core.Check G.1 G.2 e7064 e6991 :=
  baseFull (.check_lam e6180 e7063 e7098 e7100 e6990 e9 6 Level.zero (by decide) (by exact plugCorrect [e7097] rfl e7063 0 (by decide)) (h5340 s) (.inl rfl) (h8016 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8029 (s : Reads G) : Core.Red G.1 G.2 e7101 e7009 :=
  baseFull (.red_beta e6970 e7043 e7008 e7009 (by exact plugCorrect [e7008] rfl e7043 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8032 (s : Reads G) : Core.DefEq G.1 G.2 e7101 e7009 true :=
  baseFull (.defeq_red e7101 e7009 e7009 true true false (h8029 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6987 [e7008] (Spine.spine_app _ e7008 _ [] (Spine.spine_head e6987 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8033 (s : Reads G) : Core.DefEq G.1 G.2 e7009 e7101 true :=
  baseFull (.defeq_symm e7009 e7101 true true (h8032 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8034 (s : Reads G) : Core.DefEq G.1 G.2 e6991 e7084 true :=
  baseFull (.defeq_pi e6180 e6180 e6990 e7083 e7009 e7101 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6213] rfl e6990 0 (by decide)) (by exact plugCorrect [e6213] rfl e7083 0 (by decide)) (fun _ => h8033 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h8036 (s : Reads G) : Core.Check G.1 G.2 e7065 e7089 :=
  baseFull (.check_app e7059 e7064 e7090 e7084 e7089 e6991 e7089 (h8005 s) (.inl rfl) (h8022 s) (fun _ => h8034 s) (by exact plugCorrect [e7064] rfl e7089 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8038 (s : Reads G) : Core.Check G.1 G.2 e7061 e7102 :=
  baseFull (.check_lam e6991 e7060 e7065 e7089 e7089 e9 5 Level.zero (by decide) (by exact plugCorrect [e7062] rfl e7060 0 (by decide)) (h7803 s) (.inl rfl) (h8036 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8040 (s : Reads G) : Core.Check G.1 G.2 e7056 e7103 :=
  baseFull (.check_lam e6989 e7055 e7061 e7102 e7102 e9 4 Level.zero (by decide) (by exact plugCorrect [e7007] rfl e7055 0 (by decide)) (h7786 s) (.inl rfl) (h8038 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8048 (s : Reads G) : Core.Check G.1 G.2 e7051 e7106 :=
  baseFull (.check_lam e6970 e7050 e7056 e7103 e7105 e9 3 Level.zero (by decide) (by exact plugCorrect [e6996] rfl e7050 0 (by decide)) (h7730 s) (.inl rfl) (h8040 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8070 (s : Reads G) : Core.Check G.1 G.2 e7042 e7111 :=
  baseFull (.check_lam e6971 e7041 e7051 e7106 e7110 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6987] rfl e7041 0 (by decide)) (h7732 s) (.inl rfl) (h8048 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8104 (s : Reads G) : Core.Check G.1 G.2 e7029 e7117 :=
  baseFull (.check_lam e1 e7028 e7042 e7111 e7116 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e7028 0 (by decide)) (h1 s) (.inl rfl) (h8070 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8144 (s : Reads G) : Core.Check G.1 G.2 e935 e7124 :=
  baseFull (.check_lam e1 e934 e7029 e7117 e7123 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e934 0 (by decide)) (h1 s) (.inl rfl) (h8104 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8164 (s : Reads G) : Core.Red G.1 G.2 e7089 e6997 :=
  baseFull (.red_beta e6970 e7043 e6996 e6997 (by exact plugCorrect [e6996] rfl e7043 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8167 (s : Reads G) : Core.DefEq G.1 G.2 e7089 e6997 true :=
  baseFull (.defeq_red e7089 e6997 e6997 true true false (h8164 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6987 [e6996] (Spine.spine_app _ e6996 _ [] (Spine.spine_head e6987 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8168 (s : Reads G) : Core.DefEq G.1 G.2 e7102 e6998 true :=
  baseFull (.defeq_pi e6991 e6991 e7089 e6997 e7089 e6997 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e7013] rfl e7089 0 (by decide)) (by exact plugCorrect [e7013] rfl e6997 0 (by decide)) (fun _ => h8167 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h8169 (s : Reads G) : Core.DefEq G.1 G.2 e7103 e6999 true :=
  baseFull (.defeq_pi e6989 e6989 e7102 e6998 e7102 e6998 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e7007] rfl e7102 0 (by decide)) (by exact plugCorrect [e7007] rfl e6998 0 (by decide)) (fun _ => h8168 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h8170 (s : Reads G) : Core.DefEq G.1 G.2 e7106 e6995 true :=
  baseFull (.defeq_pi e6970 e6970 e7105 e6994 e7103 e6999 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6996] rfl e7105 0 (by decide)) (by exact plugCorrect [e6996] rfl e6994 0 (by decide)) (fun _ => h8169 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h8171 (s : Reads G) : Core.DefEq G.1 G.2 e7111 e6985 true :=
  baseFull (.defeq_pi e6971 e6971 e7110 e6984 e7106 e6995 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6987] rfl e7110 0 (by decide)) (by exact plugCorrect [e6987] rfl e6984 0 (by decide)) (fun _ => h8170 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h8172 (s : Reads G) : Core.DefEq G.1 G.2 e7117 e6967 true :=
  baseFull (.defeq_pi e1 e1 e7116 e6966 e7111 e6985 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e7116 0 (by decide)) (by exact plugCorrect [e4522] rfl e6966 0 (by decide)) (fun _ => h8171 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h8173 (s : Reads G) : Core.DefEq G.1 G.2 e7124 e918 true :=
  baseFull (.defeq_pi e1 e1 e7123 e917 e7117 e6967 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e7123 0 (by decide)) (by exact plugCorrect [e4352] rfl e917 0 (by decide)) (fun _ => h8172 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e918
def declValue : Expr := e935
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "eq_or_lt_of_le") "match_1_1"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h7813 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h8144 s,.inr (relax (h8173 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 337 => (ConLeche.Name.str .anonymous "Or")
  | 1115 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "casesOn")
  | 338 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "inl")
  | 339 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "inr")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1125).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1125)) := by decide

end VLean.TermAdmission.StringReal_privateInitPrelude0NatEq_or_lt_of_leMatch_1_1
