/- Recorded K and literal-Boolean reductions in the exported order
   prerequisites. Each proof checks both the rows and its export identity. -/
import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatBoolDispatchAt
import Proof.TermAdmission.NatAddOneUnfold
import Proof.TermAdmission.RecordedProjection
import Spec.ArithmeticCertificate.Data

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofEqOfHeq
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


private abbrev e0 : Expr := (Expr.sort (Level.param 0))
private abbrev e1 : Expr := (Expr.bvar 0)
private abbrev e2 : Expr := (Expr.bvar 1)
private abbrev e3 : Expr := (Expr.sort Level.zero)
private abbrev e4 : Expr := (Expr.pi e2 e3)
private abbrev e5 : Expr := (Expr.pi e1 e4)
private abbrev e6 : Expr := (Expr.pi e0 e5)
private abbrev e7 : Expr := (Expr.const 170 [(Level.param 0)])
private abbrev e8 : Expr := (Expr.app e7 e2)
private abbrev e9 : Expr := (Expr.app e8 e1)
private abbrev e10 : Expr := (Expr.app e9 e1)
private abbrev e11 : Expr := (Expr.pi e1 e10)
private abbrev e12 : Expr := (Expr.pi e0 e11)
private abbrev e914 : Expr := (Expr.pi e1 e3)
private abbrev e915 : Expr := (Expr.pi e0 e914)
private abbrev e916 : Expr := (Expr.pi e1 e915)
private abbrev e917 : Expr := (Expr.pi e0 e916)
private abbrev e13 : Expr := (Expr.sort (Level.param 1))
private abbrev e925 : Expr := (Expr.const 173 [(Level.param 1)])
private abbrev e26 : Expr := (Expr.bvar 3)
private abbrev e926 : Expr := (Expr.app e925 e26)
private abbrev e15 : Expr := (Expr.bvar 2)
private abbrev e927 : Expr := (Expr.app e926 e15)
private abbrev e928 : Expr := (Expr.app e927 e2)
private abbrev e929 : Expr := (Expr.app e928 e1)
private abbrev e930 : Expr := (Expr.pi e929 e0)
private abbrev e931 : Expr := (Expr.pi e1 e930)
private abbrev e932 : Expr := (Expr.pi e13 e931)
private abbrev e599 : Expr := (Expr.app e1 e15)
private abbrev e933 : Expr := (Expr.app e599 e2)
private abbrev e934 : Expr := (Expr.const 174 [(Level.param 1)])
private abbrev e935 : Expr := (Expr.app e934 e15)
private abbrev e936 : Expr := (Expr.app e935 e2)
private abbrev e937 : Expr := (Expr.app e933 e936)
private abbrev e210 : Expr := (Expr.bvar 5)
private abbrev e938 : Expr := (Expr.app e925 e210)
private abbrev e27 : Expr := (Expr.bvar 4)
private abbrev e939 : Expr := (Expr.app e938 e27)
private abbrev e940 : Expr := (Expr.app e939 e2)
private abbrev e941 : Expr := (Expr.app e940 e1)
private abbrev e942 : Expr := (Expr.app e27 e15)
private abbrev e943 : Expr := (Expr.app e942 e2)
private abbrev e944 : Expr := (Expr.app e943 e1)
private abbrev e945 : Expr := (Expr.pi e941 e944)
private abbrev e946 : Expr := (Expr.pi e1 e945)
private abbrev e947 : Expr := (Expr.pi e13 e946)
private abbrev e948 : Expr := (Expr.pi e937 e947)
private abbrev e949 : Expr := (Expr.pi e932 e948)
private abbrev e950 : Expr := (Expr.pi e1 e949)
private abbrev e951 : Expr := (Expr.pi e13 e950)
private abbrev e1526 : Expr := (Expr.const 170 [(Level.succ (Level.param 0))])
private abbrev e1527 : Expr := (Expr.app e1526 e0)
private abbrev e1528 : Expr := (Expr.app e1527 e2)
private abbrev e1529 : Expr := (Expr.app e1528 e1)
private abbrev e1530 : Expr := (Expr.pi e15 e15)
private abbrev e1531 : Expr := (Expr.pi e1529 e1530)
private abbrev e1532 : Expr := (Expr.pi e0 e1531)
private abbrev e1533 : Expr := (Expr.pi e0 e1532)
private abbrev e1534 : Expr := (Expr.const 172 [(Level.param 0),(Level.succ (Level.param 0))])
private abbrev e1535 : Expr := (Expr.app e1534 e0)
private abbrev e1536 : Expr := (Expr.app e1535 e26)
private abbrev e1537 : Expr := (Expr.app e1527 e27)
private abbrev e1538 : Expr := (Expr.app e1537 e1)
private abbrev e1539 : Expr := (Expr.lam e1538 e2)
private abbrev e1540 : Expr := (Expr.lam e0 e1539)
private abbrev e1541 : Expr := (Expr.app e1536 e1540)
private abbrev e1542 : Expr := (Expr.app e1541 e1)
private abbrev e1543 : Expr := (Expr.app e1542 e15)
private abbrev e1544 : Expr := (Expr.app e1543 e2)
private abbrev e1545 : Expr := (Expr.lam e15 e1544)
private abbrev e1546 : Expr := (Expr.lam e1529 e1545)
private abbrev e1547 : Expr := (Expr.lam e0 e1546)
private abbrev e1548 : Expr := (Expr.lam e0 e1547)
private abbrev e14 : Expr := (Expr.const 170 [(Level.param 1)])
private abbrev e16 : Expr := (Expr.app e14 e15)
private abbrev e17 : Expr := (Expr.app e16 e2)
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e19 : Expr := (Expr.pi e18 e0)
private abbrev e20 : Expr := (Expr.pi e2 e19)
private abbrev e21 : Expr := (Expr.app e1 e2)
private abbrev e22 : Expr := (Expr.const 171 [(Level.param 1)])
private abbrev e23 : Expr := (Expr.app e22 e15)
private abbrev e24 : Expr := (Expr.app e23 e2)
private abbrev e25 : Expr := (Expr.app e21 e24)
private abbrev e2289 : Expr := (Expr.lam e25 e1)
private abbrev e2290 : Expr := (Expr.lam e20 e2289)
private abbrev e2292 : Expr := (Expr.lam e1 e2290)
private abbrev e2293 : Expr := (Expr.lam e13 e2292)
private abbrev e28 : Expr := (Expr.app e14 e27)
private abbrev e29 : Expr := (Expr.app e28 e26)
private abbrev e30 : Expr := (Expr.app e29 e1)
private abbrev e31 : Expr := (Expr.app e26 e2)
private abbrev e32 : Expr := (Expr.app e31 e1)
private abbrev e33 : Expr := (Expr.pi e30 e32)
private abbrev e34 : Expr := (Expr.pi e26 e33)
private abbrev e35 : Expr := (Expr.pi e25 e34)
private abbrev e36 : Expr := (Expr.pi e20 e35)
private abbrev e37 : Expr := (Expr.pi e1 e36)
private abbrev e38 : Expr := (Expr.pi e13 e37)
private abbrev e311 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e2210 : Expr := (Expr.fvar 0 e0)
private abbrev e2211 : Expr := (Expr.pi e2210 e3)
private abbrev e2212 : Expr := (Expr.pi e2210 e2211)
private abbrev e2231 : Expr := (Expr.app e7 e2210)
private abbrev e2213 : Expr := (Expr.fvar 1 e2210)
private abbrev e2235 : Expr := (Expr.app e2231 e2213)
private abbrev e918 : Expr := (Expr.const 173 [(Level.param 0)])
private abbrev e5358 : Expr := (Expr.pi e2210 e915)
private abbrev e5385 : Expr := (Expr.app e918 e2210)
private abbrev e5390 : Expr := (Expr.app e5385 e2213)
private abbrev e5391 : Expr := (Expr.app e5390 e2210)
private abbrev e2548 : Expr := (Expr.fvar 2 e2210)
private abbrev e8748 : Expr := (Expr.app e2235 e2548)
private abbrev e1516 : Expr := (Expr.const 397 [(Level.param 0)])
private abbrev e2232 : Expr := (Expr.app e2231 e1)
private abbrev e2233 : Expr := (Expr.app e2232 e1)
private abbrev e2234 : Expr := (Expr.pi e2210 e2233)
private abbrev e8757 : Expr := (Expr.app e1516 e2210)
private abbrev e8823 : Expr := (Expr.pi e311 e5)
private abbrev e8824 : Expr := (Expr.pi e0 e3)
private abbrev e8825 : Expr := (Expr.pi e0 e8824)
private abbrev e8814 : Expr := (Expr.app e1527 e2210)
private abbrev e8819 : Expr := (Expr.fvar 1 e0)
private abbrev e8820 : Expr := (Expr.app e8814 e8819)
private abbrev e8928 : Expr := (Expr.app e5391 e2548)
private abbrev e8929 : Expr := (Expr.pi e8928 e8748)
private abbrev e8930 : Expr := (Expr.fvar 3 e8928)
private abbrev e8924 : Expr := (Expr.app e5391 e1)
private abbrev e8925 : Expr := (Expr.app e2235 e2)
private abbrev e8926 : Expr := (Expr.pi e8924 e8925)
private abbrev e8927 : Expr := (Expr.pi e2210 e8926)
private abbrev e8918 : Expr := (Expr.app e5385 e2)
private abbrev e8919 : Expr := (Expr.app e8918 e2210)
private abbrev e8920 : Expr := (Expr.app e8919 e1)
private abbrev e6256 : Expr := (Expr.app e2231 e15)
private abbrev e6257 : Expr := (Expr.app e6256 e2)
private abbrev e8921 : Expr := (Expr.pi e8920 e6257)
private abbrev e8922 : Expr := (Expr.pi e2210 e8921)
private abbrev e8923 : Expr := (Expr.pi e2210 e8922)
private abbrev e1549 : Expr := (Expr.app e918 e15)
private abbrev e1550 : Expr := (Expr.app e1549 e2)
private abbrev e1551 : Expr := (Expr.app e1550 e15)
private abbrev e1552 : Expr := (Expr.app e1551 e1)
private abbrev e1049 : Expr := (Expr.app e7 e26)
private abbrev e1553 : Expr := (Expr.app e1049 e15)
private abbrev e1554 : Expr := (Expr.app e1553 e2)
private abbrev e1555 : Expr := (Expr.pi e1552 e1554)
private abbrev e1556 : Expr := (Expr.pi e2 e1555)
private abbrev e1557 : Expr := (Expr.pi e1 e1556)
private abbrev e1558 : Expr := (Expr.pi e0 e1557)
private abbrev e8982 : Expr := (Expr.app e5385 e2548)
private abbrev e8996 : Expr := (Expr.pi e8819 e3)
private abbrev e8983 : Expr := (Expr.app e8982 e8819)
private abbrev e8991 : Expr := (Expr.fvar 3 e8819)
private abbrev e8992 : Expr := (Expr.app e8983 e8991)
private abbrev e9003 : Expr := (Expr.pi e8819 e8996)
private abbrev e8972 : Expr := (Expr.app e7 e8819)
private abbrev e1564 : Expr := (Expr.const 968 [(Level.param 0)])
private abbrev e8815 : Expr := (Expr.app e8814 e1)
private abbrev e8816 : Expr := (Expr.pi e2210 e15)
private abbrev e8817 : Expr := (Expr.pi e8815 e8816)
private abbrev e8818 : Expr := (Expr.pi e0 e8817)
private abbrev e8959 : Expr := (Expr.app e1564 e2210)
private abbrev e8821 : Expr := (Expr.pi e2210 e8819)
private abbrev e8822 : Expr := (Expr.pi e8820 e8821)
private abbrev e8973 : Expr := (Expr.app e8959 e8819)
private abbrev e8998 : Expr := (Expr.fvar 4 e8820)
private abbrev e8999 : Expr := (Expr.app e8973 e8998)
private abbrev e9000 : Expr := (Expr.app e8999 e2548)
private abbrev e9001 : Expr := (Expr.app e8972 e9000)
private abbrev e9002 : Expr := (Expr.app e9001 e8991)
private abbrev e8974 : Expr := (Expr.app e8973 e1)
private abbrev e8985 : Expr := (Expr.app e8974 e2548)
private abbrev e8986 : Expr := (Expr.app e8972 e8985)
private abbrev e8993 : Expr := (Expr.app e8986 e8991)
private abbrev e8994 : Expr := (Expr.pi e8820 e8993)
private abbrev e8995 : Expr := (Expr.pi e8992 e8994)
private abbrev e8997 : Expr := (Expr.fvar 4 e8992)
private abbrev e8984 : Expr := (Expr.app e8983 e1)
private abbrev e8987 : Expr := (Expr.app e8986 e15)
private abbrev e8988 : Expr := (Expr.pi e8820 e8987)
private abbrev e8989 : Expr := (Expr.pi e8984 e8988)
private abbrev e8990 : Expr := (Expr.pi e8819 e8989)
private abbrev e8970 : Expr := (Expr.app e8918 e8819)
private abbrev e8971 : Expr := (Expr.app e8970 e1)
private abbrev e8975 : Expr := (Expr.app e8974 e26)
private abbrev e8976 : Expr := (Expr.app e8972 e8975)
private abbrev e8977 : Expr := (Expr.app e8976 e15)
private abbrev e8978 : Expr := (Expr.pi e8820 e8977)
private abbrev e8979 : Expr := (Expr.pi e8971 e8978)
private abbrev e8980 : Expr := (Expr.pi e8819 e8979)
private abbrev e8981 : Expr := (Expr.pi e2210 e8980)
private abbrev e8956 : Expr := (Expr.app e8918 e15)
private abbrev e8957 : Expr := (Expr.app e8956 e1)
private abbrev e8958 : Expr := (Expr.app e8814 e26)
private abbrev e1012 : Expr := (Expr.app e7 e27)
private abbrev e8960 : Expr := (Expr.app e8959 e27)
private abbrev e8961 : Expr := (Expr.app e8960 e1)
private abbrev e8962 : Expr := (Expr.app e8961 e26)
private abbrev e8963 : Expr := (Expr.app e1012 e8962)
private abbrev e8964 : Expr := (Expr.app e8963 e15)
private abbrev e8965 : Expr := (Expr.pi e8958 e8964)
private abbrev e8966 : Expr := (Expr.pi e8957 e8965)
private abbrev e8967 : Expr := (Expr.pi e2 e8966)
private abbrev e8968 : Expr := (Expr.pi e2210 e8967)
private abbrev e8969 : Expr := (Expr.pi e0 e8968)
private abbrev e1559 : Expr := (Expr.app e918 e26)
private abbrev e1560 : Expr := (Expr.app e1559 e2)
private abbrev e1561 : Expr := (Expr.app e1560 e15)
private abbrev e1562 : Expr := (Expr.app e1561 e1)
private abbrev e1563 : Expr := (Expr.app e1537 e26)
private abbrev e1565 : Expr := (Expr.app e1564 e210)
private abbrev e1566 : Expr := (Expr.app e1565 e27)
private abbrev e1567 : Expr := (Expr.app e1566 e1)
private abbrev e1568 : Expr := (Expr.app e1567 e26)
private abbrev e1569 : Expr := (Expr.app e1012 e1568)
private abbrev e1570 : Expr := (Expr.app e1569 e15)
private abbrev e1571 : Expr := (Expr.pi e1563 e1570)
private abbrev e1572 : Expr := (Expr.pi e1562 e1571)
private abbrev e1573 : Expr := (Expr.pi e2 e1572)
private abbrev e1574 : Expr := (Expr.pi e2 e1573)
private abbrev e1575 : Expr := (Expr.pi e0 e1574)
private abbrev e1576 : Expr := (Expr.pi e0 e1575)
private abbrev e9063 : Expr := (Expr.app e1559 e15)
private abbrev e9064 : Expr := (Expr.app e9063 e2)
private abbrev e9065 : Expr := (Expr.app e9064 e1)
private abbrev e9066 : Expr := (Expr.pi e9065 e3)
private abbrev e9067 : Expr := (Expr.pi e1 e9066)
private abbrev e9068 : Expr := (Expr.pi e0 e9067)
private abbrev e9069 : Expr := (Expr.const 174 [(Level.param 0)])
private abbrev e9070 : Expr := (Expr.app e9069 e15)
private abbrev e9071 : Expr := (Expr.app e9070 e2)
private abbrev e9072 : Expr := (Expr.app e933 e9071)
private abbrev e9073 : Expr := (Expr.app e918 e210)
private abbrev e9074 : Expr := (Expr.app e9073 e27)
private abbrev e9075 : Expr := (Expr.app e9074 e2)
private abbrev e9076 : Expr := (Expr.app e9075 e1)
private abbrev e9077 : Expr := (Expr.pi e9076 e944)
private abbrev e9078 : Expr := (Expr.pi e1 e9077)
private abbrev e9079 : Expr := (Expr.pi e0 e9078)
private abbrev e9080 : Expr := (Expr.pi e9072 e9079)
private abbrev e9081 : Expr := (Expr.pi e9068 e9080)
private abbrev e9082 : Expr := (Expr.pi e1 e9081)
private abbrev e9083 : Expr := (Expr.pi e0 e9082)
private abbrev e1577 : Expr := (Expr.const 175 [Level.zero,(Level.param 0)])
private abbrev e9084 : Expr := (Expr.app e5385 e15)
private abbrev e9085 : Expr := (Expr.app e9084 e2)
private abbrev e9086 : Expr := (Expr.app e9085 e1)
private abbrev e9087 : Expr := (Expr.pi e9086 e3)
private abbrev e9088 : Expr := (Expr.pi e1 e9087)
private abbrev e9089 : Expr := (Expr.pi e0 e9088)
private abbrev e8879 : Expr := (Expr.app e1 e2210)
private abbrev e9090 : Expr := (Expr.app e8879 e2)
private abbrev e9091 : Expr := (Expr.app e9069 e2210)
private abbrev e9092 : Expr := (Expr.app e9091 e2)
private abbrev e9093 : Expr := (Expr.app e9090 e9092)
private abbrev e9006 : Expr := (Expr.app e5385 e27)
private abbrev e9007 : Expr := (Expr.app e9006 e2)
private abbrev e9008 : Expr := (Expr.app e9007 e1)
private abbrev e9094 : Expr := (Expr.pi e9008 e944)
private abbrev e9095 : Expr := (Expr.pi e1 e9094)
private abbrev e9096 : Expr := (Expr.pi e0 e9095)
private abbrev e9097 : Expr := (Expr.pi e9093 e9096)
private abbrev e9098 : Expr := (Expr.pi e9089 e9097)
private abbrev e9099 : Expr := (Expr.pi e2210 e9098)
private abbrev e9004 : Expr := (Expr.app e1577 e2210)
private abbrev e9040 : Expr := (Expr.app e8982 e2)
private abbrev e9041 : Expr := (Expr.app e9040 e1)
private abbrev e9100 : Expr := (Expr.pi e9041 e3)
private abbrev e9101 : Expr := (Expr.pi e1 e9100)
private abbrev e9102 : Expr := (Expr.pi e0 e9101)
private abbrev e9103 : Expr := (Expr.app e8879 e2548)
private abbrev e9104 : Expr := (Expr.app e9091 e2548)
private abbrev e9105 : Expr := (Expr.app e9103 e9104)
private abbrev e9106 : Expr := (Expr.pi e9041 e944)
private abbrev e9107 : Expr := (Expr.pi e1 e9106)
private abbrev e9108 : Expr := (Expr.pi e0 e9107)
private abbrev e9109 : Expr := (Expr.pi e9105 e9108)
private abbrev e9110 : Expr := (Expr.pi e9102 e9109)
private abbrev e9039 : Expr := (Expr.app e9004 e2548)
private abbrev e9111 : Expr := (Expr.fvar 3 e0)
private abbrev e9129 : Expr := (Expr.pi e9111 e3)
private abbrev e9112 : Expr := (Expr.app e8982 e9111)
private abbrev e9124 : Expr := (Expr.fvar 4 e9111)
private abbrev e9125 : Expr := (Expr.app e9112 e9124)
private abbrev e9114 : Expr := (Expr.app e8814 e9111)
private abbrev e9136 : Expr := (Expr.pi e9111 e9129)
private abbrev e9115 : Expr := (Expr.app e7 e9111)
private abbrev e9137 : Expr := (Expr.pi e2210 e9111)
private abbrev e9138 : Expr := (Expr.pi e9114 e9137)
private abbrev e9116 : Expr := (Expr.app e8959 e9111)
private abbrev e9131 : Expr := (Expr.fvar 5 e9114)
private abbrev e9132 : Expr := (Expr.app e9116 e9131)
private abbrev e9133 : Expr := (Expr.app e9132 e2548)
private abbrev e9134 : Expr := (Expr.app e9115 e9133)
private abbrev e9135 : Expr := (Expr.app e9134 e9124)
private abbrev e9117 : Expr := (Expr.app e9116 e1)
private abbrev e9118 : Expr := (Expr.app e9117 e2548)
private abbrev e9119 : Expr := (Expr.app e9115 e9118)
private abbrev e9126 : Expr := (Expr.app e9119 e9124)
private abbrev e9127 : Expr := (Expr.pi e9114 e9126)
private abbrev e9139 : Expr := (Expr.pi e9125 e3)
private abbrev e9128 : Expr := (Expr.lam e9125 e9127)
private abbrev e9130 : Expr := (Expr.fvar 5 e9125)
private abbrev e9113 : Expr := (Expr.app e9112 e1)
private abbrev e9140 : Expr := (Expr.pi e9113 e3)
private abbrev e9141 : Expr := (Expr.pi e9111 e9140)
private abbrev e9120 : Expr := (Expr.app e9119 e15)
private abbrev e9121 : Expr := (Expr.pi e9114 e9120)
private abbrev e9122 : Expr := (Expr.lam e9113 e9121)
private abbrev e9123 : Expr := (Expr.lam e9111 e9122)
private abbrev e9009 : Expr := (Expr.app e8814 e15)
private abbrev e9010 : Expr := (Expr.app e8959 e26)
private abbrev e9011 : Expr := (Expr.app e9010 e1)
private abbrev e9042 : Expr := (Expr.app e9011 e2548)
private abbrev e9043 : Expr := (Expr.app e1049 e9042)
private abbrev e9044 : Expr := (Expr.app e9043 e15)
private abbrev e9045 : Expr := (Expr.pi e9009 e9044)
private abbrev e9046 : Expr := (Expr.lam e9041 e9045)
private abbrev e9047 : Expr := (Expr.lam e1 e9046)
private abbrev e9048 : Expr := (Expr.lam e0 e9047)
private abbrev e9142 : Expr := (Expr.app e9048 e2210)
private abbrev e9143 : Expr := (Expr.app e9142 e2548)
private abbrev e9144 : Expr := (Expr.app e9143 e9104)
private abbrev e9145 : Expr := (Expr.app e9048 e15)
private abbrev e9146 : Expr := (Expr.app e9145 e2)
private abbrev e9147 : Expr := (Expr.app e9146 e1)
private abbrev e9148 : Expr := (Expr.pi e9041 e9147)
private abbrev e9149 : Expr := (Expr.pi e1 e9148)
private abbrev e9150 : Expr := (Expr.pi e0 e9149)
private abbrev e9151 : Expr := (Expr.pi e9144 e9150)
private abbrev e9049 : Expr := (Expr.app e9039 e9048)
private abbrev e8895 : Expr := (Expr.app e8814 e2210)
private abbrev e9156 : Expr := (Expr.pi e2210 e2210)
private abbrev e9157 : Expr := (Expr.pi e8895 e9156)
private abbrev e9020 : Expr := (Expr.app e8959 e2210)
private abbrev e9152 : Expr := (Expr.fvar 3 e8895)
private abbrev e9153 : Expr := (Expr.app e9020 e9152)
private abbrev e9154 : Expr := (Expr.app e9153 e2548)
private abbrev e9158 : Expr := (Expr.app e2231 e9154)
private abbrev e9159 : Expr := (Expr.app e9158 e9154)
private abbrev e9155 : Expr := (Expr.app e8757 e9154)
private abbrev e9021 : Expr := (Expr.app e9020 e1)
private abbrev e9050 : Expr := (Expr.app e9021 e2548)
private abbrev e9160 : Expr := (Expr.app e2231 e9050)
private abbrev e9161 : Expr := (Expr.app e9160 e9050)
private abbrev e9162 : Expr := (Expr.pi e8895 e9161)
private abbrev e9051 : Expr := (Expr.app e8757 e9050)
private abbrev e9052 : Expr := (Expr.lam e8895 e9051)
private abbrev e9163 : Expr := (Expr.app e8982 e2210)
private abbrev e9164 : Expr := (Expr.app e9163 e1)
private abbrev e9165 : Expr := (Expr.app e9160 e15)
private abbrev e9166 : Expr := (Expr.pi e8895 e9165)
private abbrev e9167 : Expr := (Expr.lam e9164 e9166)
private abbrev e9168 : Expr := (Expr.lam e2210 e9167)
private abbrev e9169 : Expr := (Expr.app e9168 e2548)
private abbrev e9170 : Expr := (Expr.app e9163 e2548)
private abbrev e9171 : Expr := (Expr.app e9160 e2548)
private abbrev e9172 : Expr := (Expr.pi e8895 e9171)
private abbrev e9173 : Expr := (Expr.lam e9170 e9172)
private abbrev e9174 : Expr := (Expr.app e9173 e9104)
private abbrev e9176 : Expr := (Expr.app e1548 e2210)
private abbrev e9177 : Expr := (Expr.app e9176 e2210)
private abbrev e9178 : Expr := (Expr.app e9177 e9152)
private abbrev e9179 : Expr := (Expr.app e9178 e2548)
private abbrev e8828 : Expr := (Expr.app e1535 e2210)
private abbrev e8829 : Expr := (Expr.lam e8815 e2)
private abbrev e8830 : Expr := (Expr.lam e0 e8829)
private abbrev e8831 : Expr := (Expr.app e8828 e8830)
private abbrev e8832 : Expr := (Expr.app e8831 e1)
private abbrev e8833 : Expr := (Expr.app e8832 e15)
private abbrev e8834 : Expr := (Expr.app e8833 e2)
private abbrev e8835 : Expr := (Expr.lam e2210 e8834)
private abbrev e8836 : Expr := (Expr.lam e8815 e8835)
private abbrev e8837 : Expr := (Expr.lam e0 e8836)
private abbrev e9180 : Expr := (Expr.app e8837 e2210)
private abbrev e9181 : Expr := (Expr.app e8832 e2210)
private abbrev e9182 : Expr := (Expr.app e9181 e2)
private abbrev e9183 : Expr := (Expr.lam e2210 e9182)
private abbrev e9184 : Expr := (Expr.lam e8895 e9183)
private abbrev e9185 : Expr := (Expr.app e9184 e9152)
private abbrev e9186 : Expr := (Expr.app e9181 e9152)
private abbrev e9187 : Expr := (Expr.lam e2210 e9186)
private abbrev e9188 : Expr := (Expr.app e9187 e2548)
private abbrev e9189 : Expr := (Expr.app e8831 e2548)
private abbrev e9190 : Expr := (Expr.app e9189 e2210)
private abbrev e9191 : Expr := (Expr.app e9190 e9152)
private abbrev e9200 : Expr := (Expr.app e1526 e2)
private abbrev e9201 : Expr := (Expr.app e9200 e1)
private abbrev e9202 : Expr := (Expr.app e9201 e1)
private abbrev e9203 : Expr := (Expr.pi e1 e9202)
private abbrev e9204 : Expr := (Expr.pi e311 e9203)
private abbrev e8852 : Expr := (Expr.const 171 [(Level.succ (Level.param 0))])
private abbrev e9205 : Expr := (Expr.app e1527 e1)
private abbrev e9206 : Expr := (Expr.app e9205 e1)
private abbrev e9207 : Expr := (Expr.pi e0 e9206)
private abbrev e8867 : Expr := (Expr.app e8852 e0)
private abbrev e8880 : Expr := (Expr.app e8867 e2210)
private abbrev e8847 : Expr := (Expr.app e1526 e15)
private abbrev e8848 : Expr := (Expr.app e8847 e2)
private abbrev e8849 : Expr := (Expr.app e8848 e1)
private abbrev e8850 : Expr := (Expr.pi e8849 e0)
private abbrev e8851 : Expr := (Expr.pi e2 e8850)
private abbrev e8853 : Expr := (Expr.app e8852 e15)
private abbrev e8854 : Expr := (Expr.app e8853 e2)
private abbrev e8855 : Expr := (Expr.app e21 e8854)
private abbrev e9192 : Expr := (Expr.lam e8855 e1)
private abbrev e9193 : Expr := (Expr.lam e8851 e9192)
private abbrev e9194 : Expr := (Expr.lam e1 e9193)
private abbrev e9195 : Expr := (Expr.lam e311 e9194)
private abbrev e9196 : Expr := (Expr.app e9195 e0)
private abbrev e9197 : Expr := (Expr.app e9196 e2210)
private abbrev e9198 : Expr := (Expr.app e9197 e8830)
private abbrev e9199 : Expr := (Expr.app e9198 e2548)
private abbrev e8865 : Expr := (Expr.pi e1529 e0)
private abbrev e8866 : Expr := (Expr.pi e0 e8865)
private abbrev e8868 : Expr := (Expr.app e8867 e2)
private abbrev e8869 : Expr := (Expr.app e21 e8868)
private abbrev e9208 : Expr := (Expr.lam e8869 e1)
private abbrev e9209 : Expr := (Expr.lam e8866 e9208)
private abbrev e9210 : Expr := (Expr.lam e0 e9209)
private abbrev e9211 : Expr := (Expr.app e9210 e2210)
private abbrev e8877 : Expr := (Expr.pi e8815 e0)
private abbrev e8878 : Expr := (Expr.pi e0 e8877)
private abbrev e8881 : Expr := (Expr.app e8879 e8880)
private abbrev e9212 : Expr := (Expr.lam e8881 e1)
private abbrev e9213 : Expr := (Expr.lam e8878 e9212)
private abbrev e9214 : Expr := (Expr.app e9213 e8830)
private abbrev e8888 : Expr := (Expr.app e8830 e2210)
private abbrev e8889 : Expr := (Expr.app e8888 e8880)
private abbrev e9215 : Expr := (Expr.lam e8889 e1)
private abbrev e9216 : Expr := (Expr.app e9215 e2548)
private abbrev e9175 : Expr := (Expr.app e9158 e2548)
private abbrev e9053 : Expr := (Expr.app e9049 e9052)
private abbrev e9217 : Expr := (Expr.app e9048 e8819)
private abbrev e9218 : Expr := (Expr.app e9217 e2)
private abbrev e9219 : Expr := (Expr.app e9218 e1)
private abbrev e9220 : Expr := (Expr.pi e8984 e9219)
private abbrev e9221 : Expr := (Expr.pi e8819 e9220)
private abbrev e9054 : Expr := (Expr.app e9053 e8819)
private abbrev e9222 : Expr := (Expr.app e9217 e8991)
private abbrev e9223 : Expr := (Expr.app e9222 e1)
private abbrev e9224 : Expr := (Expr.pi e8992 e9223)
private abbrev e9059 : Expr := (Expr.app e9054 e8991)
private abbrev e9225 : Expr := (Expr.app e9222 e8997)
private abbrev e9062 : Expr := (Expr.app e9059 e8997)
private abbrev e9060 : Expr := (Expr.app e9059 e1)
private abbrev e9061 : Expr := (Expr.lam e8992 e9060)
private abbrev e9055 : Expr := (Expr.app e9054 e2)
private abbrev e9056 : Expr := (Expr.app e9055 e1)
private abbrev e9057 : Expr := (Expr.lam e8984 e9056)
private abbrev e9058 : Expr := (Expr.lam e8819 e9057)
private abbrev e219 : Expr := (Expr.bvar 6)
private abbrev e9012 : Expr := (Expr.app e9011 e219)
private abbrev e9013 : Expr := (Expr.app e1049 e9012)
private abbrev e9014 : Expr := (Expr.app e9013 e15)
private abbrev e9015 : Expr := (Expr.pi e9009 e9014)
private abbrev e9016 : Expr := (Expr.lam e9008 e9015)
private abbrev e9017 : Expr := (Expr.lam e1 e9016)
private abbrev e9018 : Expr := (Expr.lam e0 e9017)
private abbrev e9226 : Expr := (Expr.app e9018 e8819)
private abbrev e9227 : Expr := (Expr.app e9226 e2)
private abbrev e9228 : Expr := (Expr.app e9227 e1)
private abbrev e9229 : Expr := (Expr.pi e8971 e9228)
private abbrev e9230 : Expr := (Expr.pi e8819 e9229)
private abbrev e9231 : Expr := (Expr.pi e2210 e9230)
private abbrev e9005 : Expr := (Expr.app e9004 e15)
private abbrev e9019 : Expr := (Expr.app e9005 e9018)
private abbrev e9022 : Expr := (Expr.app e9021 e26)
private abbrev e9023 : Expr := (Expr.app e8757 e9022)
private abbrev e9024 : Expr := (Expr.lam e8895 e9023)
private abbrev e9025 : Expr := (Expr.app e9019 e9024)
private abbrev e9033 : Expr := (Expr.app e9025 e8819)
private abbrev e9034 : Expr := (Expr.app e9033 e2)
private abbrev e9035 : Expr := (Expr.app e9034 e1)
private abbrev e9036 : Expr := (Expr.lam e8971 e9035)
private abbrev e9037 : Expr := (Expr.lam e8819 e9036)
private abbrev e9038 : Expr := (Expr.lam e2210 e9037)
private abbrev e9232 : Expr := (Expr.app e9018 e26)
private abbrev e9233 : Expr := (Expr.app e9232 e2)
private abbrev e9234 : Expr := (Expr.app e9233 e1)
private abbrev e9235 : Expr := (Expr.pi e8957 e9234)
private abbrev e9236 : Expr := (Expr.pi e2 e9235)
private abbrev e9237 : Expr := (Expr.pi e2210 e9236)
private abbrev e9238 : Expr := (Expr.pi e0 e9237)
private abbrev e9026 : Expr := (Expr.app e9025 e26)
private abbrev e9027 : Expr := (Expr.app e9026 e2)
private abbrev e9028 : Expr := (Expr.app e9027 e1)
private abbrev e9029 : Expr := (Expr.lam e8957 e9028)
private abbrev e9030 : Expr := (Expr.lam e2 e9029)
private abbrev e9031 : Expr := (Expr.lam e2210 e9030)
private abbrev e9032 : Expr := (Expr.lam e0 e9031)
private abbrev e1580 : Expr := (Expr.app e918 e219)
private abbrev e1581 : Expr := (Expr.app e1580 e27)
private abbrev e1582 : Expr := (Expr.app e1581 e2)
private abbrev e1583 : Expr := (Expr.app e1582 e1)
private abbrev e214 : Expr := (Expr.bvar 7)
private abbrev e1584 : Expr := (Expr.app e1527 e214)
private abbrev e1585 : Expr := (Expr.app e1584 e15)
private abbrev e246 : Expr := (Expr.bvar 8)
private abbrev e1586 : Expr := (Expr.app e1564 e246)
private abbrev e1587 : Expr := (Expr.app e1586 e26)
private abbrev e1588 : Expr := (Expr.app e1587 e1)
private abbrev e1589 : Expr := (Expr.app e1588 e219)
private abbrev e1590 : Expr := (Expr.app e1049 e1589)
private abbrev e1591 : Expr := (Expr.app e1590 e15)
private abbrev e1592 : Expr := (Expr.pi e1585 e1591)
private abbrev e1593 : Expr := (Expr.lam e1583 e1592)
private abbrev e1594 : Expr := (Expr.lam e1 e1593)
private abbrev e1595 : Expr := (Expr.lam e0 e1594)
private abbrev e9239 : Expr := (Expr.app e1595 e26)
private abbrev e9240 : Expr := (Expr.app e9239 e2)
private abbrev e9241 : Expr := (Expr.app e9240 e1)
private abbrev e9242 : Expr := (Expr.pi e1562 e9241)
private abbrev e9243 : Expr := (Expr.pi e2 e9242)
private abbrev e9244 : Expr := (Expr.pi e2 e9243)
private abbrev e9245 : Expr := (Expr.pi e0 e9244)
private abbrev e9246 : Expr := (Expr.pi e0 e9245)
private abbrev e1578 : Expr := (Expr.app e1577 e27)
private abbrev e1579 : Expr := (Expr.app e1578 e15)
private abbrev e1596 : Expr := (Expr.app e1579 e1595)
private abbrev e1597 : Expr := (Expr.app e1537 e27)
private abbrev e1598 : Expr := (Expr.app e1516 e210)
private abbrev e1599 : Expr := (Expr.app e1565 e210)
private abbrev e1600 : Expr := (Expr.app e1599 e1)
private abbrev e1601 : Expr := (Expr.app e1600 e26)
private abbrev e1602 : Expr := (Expr.app e1598 e1601)
private abbrev e1603 : Expr := (Expr.lam e1597 e1602)
private abbrev e1604 : Expr := (Expr.app e1596 e1603)
private abbrev e1605 : Expr := (Expr.app e1604 e26)
private abbrev e1606 : Expr := (Expr.app e1605 e2)
private abbrev e1607 : Expr := (Expr.app e1606 e1)
private abbrev e1608 : Expr := (Expr.lam e1562 e1607)
private abbrev e1609 : Expr := (Expr.lam e2 e1608)
private abbrev e1610 : Expr := (Expr.lam e2 e1609)
private abbrev e1611 : Expr := (Expr.lam e0 e1610)
private abbrev e1612 : Expr := (Expr.lam e0 e1611)
private abbrev e9247 : Expr := (Expr.lam e8984 e8988)
private abbrev e9248 : Expr := (Expr.lam e8819 e9247)
private abbrev e9249 : Expr := (Expr.app e9248 e8991)
private abbrev e9250 : Expr := (Expr.lam e8992 e8994)
private abbrev e9251 : Expr := (Expr.app e9250 e8997)
private abbrev e9252 : Expr := (Expr.app e1612 e2210)
private abbrev e9258 : Expr := (Expr.app e9018 e2210)
private abbrev e9259 : Expr := (Expr.app e9258 e2)
private abbrev e9260 : Expr := (Expr.app e9259 e1)
private abbrev e9261 : Expr := (Expr.pi e8920 e9260)
private abbrev e9262 : Expr := (Expr.pi e2210 e9261)
private abbrev e9263 : Expr := (Expr.pi e2210 e9262)
private abbrev e9253 : Expr := (Expr.app e9252 e2210)
private abbrev e9264 : Expr := (Expr.app e5390 e2)
private abbrev e9265 : Expr := (Expr.app e9264 e1)
private abbrev e9266 : Expr := (Expr.app e9011 e2213)
private abbrev e9267 : Expr := (Expr.app e1049 e9266)
private abbrev e9268 : Expr := (Expr.app e9267 e15)
private abbrev e9269 : Expr := (Expr.pi e9009 e9268)
private abbrev e9270 : Expr := (Expr.lam e9265 e9269)
private abbrev e9271 : Expr := (Expr.lam e1 e9270)
private abbrev e9272 : Expr := (Expr.lam e0 e9271)
private abbrev e9273 : Expr := (Expr.app e9272 e2210)
private abbrev e9274 : Expr := (Expr.app e9273 e2)
private abbrev e9275 : Expr := (Expr.app e9274 e1)
private abbrev e9276 : Expr := (Expr.pi e8924 e9275)
private abbrev e9277 : Expr := (Expr.pi e2210 e9276)
private abbrev e9254 : Expr := (Expr.app e9253 e2213)
private abbrev e9278 : Expr := (Expr.app e9273 e2548)
private abbrev e9279 : Expr := (Expr.app e9278 e1)
private abbrev e9280 : Expr := (Expr.pi e8928 e9279)
private abbrev e9255 : Expr := (Expr.app e9254 e2548)
private abbrev e9281 : Expr := (Expr.app e9278 e8930)
private abbrev e9256 : Expr := (Expr.app e9255 e8930)
private abbrev e9282 : Expr := (Expr.app e9021 e2213)
private abbrev e9283 : Expr := (Expr.app e2231 e9282)
private abbrev e9284 : Expr := (Expr.app e9283 e15)
private abbrev e9285 : Expr := (Expr.pi e8895 e9284)
private abbrev e9286 : Expr := (Expr.lam e8924 e9285)
private abbrev e9287 : Expr := (Expr.lam e2210 e9286)
private abbrev e9288 : Expr := (Expr.app e9287 e2548)
private abbrev e9289 : Expr := (Expr.app e9283 e2548)
private abbrev e9290 : Expr := (Expr.pi e8895 e9289)
private abbrev e9291 : Expr := (Expr.lam e8928 e9290)
private abbrev e9292 : Expr := (Expr.app e9291 e8930)
private abbrev e1618 : Expr := (Expr.const 397 [(Level.succ (Level.param 0))])
private abbrev e1619 : Expr := (Expr.app e1618 e0)
private abbrev e8935 : Expr := (Expr.app e1619 e2210)
private abbrev e9293 : Expr := (Expr.app e9020 e8935)
private abbrev e9294 : Expr := (Expr.app e9293 e2213)
private abbrev e9295 : Expr := (Expr.app e2231 e9294)
private abbrev e9296 : Expr := (Expr.app e9295 e2548)
private abbrev e9257 : Expr := (Expr.app e9256 e8935)
private abbrev e8931 : Expr := (Expr.app e8879 e2210)
private abbrev e8941 : Expr := (Expr.app e8931 e2213)
private abbrev e8948 : Expr := (Expr.app e8941 e2548)
private abbrev e8953 : Expr := (Expr.app e8948 e8930)
private abbrev e8954 : Expr := (Expr.app e8953 e8935)
private abbrev e8955 : Expr := (Expr.letE e1576 e1612 e8954)
private abbrev e9297 : Expr := (Expr.pi e8928 e9296)
private abbrev e8949 : Expr := (Expr.app e8948 e2)
private abbrev e8950 : Expr := (Expr.app e8949 e8935)
private abbrev e8951 : Expr := (Expr.letE e1576 e1612 e8950)
private abbrev e8952 : Expr := (Expr.lam e8928 e8951)
private abbrev e9298 : Expr := (Expr.app e9295 e2)
private abbrev e9299 : Expr := (Expr.pi e8924 e9298)
private abbrev e9300 : Expr := (Expr.pi e2210 e9299)
private abbrev e8942 : Expr := (Expr.app e8941 e15)
private abbrev e8943 : Expr := (Expr.app e8942 e2)
private abbrev e8944 : Expr := (Expr.app e8943 e8935)
private abbrev e8945 : Expr := (Expr.letE e1576 e1612 e8944)
private abbrev e8946 : Expr := (Expr.lam e8924 e8945)
private abbrev e8947 : Expr := (Expr.lam e2210 e8946)
private abbrev e9301 : Expr := (Expr.app e9293 e15)
private abbrev e9302 : Expr := (Expr.app e2231 e9301)
private abbrev e9303 : Expr := (Expr.app e9302 e2)
private abbrev e9304 : Expr := (Expr.pi e8920 e9303)
private abbrev e9305 : Expr := (Expr.pi e2210 e9304)
private abbrev e9306 : Expr := (Expr.pi e2210 e9305)
private abbrev e8932 : Expr := (Expr.app e8931 e26)
private abbrev e8933 : Expr := (Expr.app e8932 e15)
private abbrev e8934 : Expr := (Expr.app e8933 e2)
private abbrev e8936 : Expr := (Expr.app e8934 e8935)
private abbrev e8937 : Expr := (Expr.letE e1576 e1612 e8936)
private abbrev e8938 : Expr := (Expr.lam e8920 e8937)
private abbrev e8939 : Expr := (Expr.lam e2210 e8938)
private abbrev e8940 : Expr := (Expr.lam e2210 e8939)
private abbrev e9307 : Expr := (Expr.app e1564 e26)
private abbrev e9308 : Expr := (Expr.app e9307 e26)
private abbrev e9309 : Expr := (Expr.app e1619 e26)
private abbrev e9310 : Expr := (Expr.app e9308 e9309)
private abbrev e9311 : Expr := (Expr.app e9310 e15)
private abbrev e9312 : Expr := (Expr.app e1049 e9311)
private abbrev e9313 : Expr := (Expr.app e9312 e2)
private abbrev e9314 : Expr := (Expr.pi e1552 e9313)
private abbrev e9315 : Expr := (Expr.pi e2 e9314)
private abbrev e9316 : Expr := (Expr.pi e1 e9315)
private abbrev e9317 : Expr := (Expr.pi e0 e9316)
private abbrev e1613 : Expr := (Expr.app e1 e27)
private abbrev e1614 : Expr := (Expr.app e1613 e27)
private abbrev e1615 : Expr := (Expr.app e1614 e26)
private abbrev e1616 : Expr := (Expr.app e1615 e15)
private abbrev e1617 : Expr := (Expr.app e1616 e2)
private abbrev e1620 : Expr := (Expr.app e1619 e27)
private abbrev e1621 : Expr := (Expr.app e1617 e1620)
private abbrev e1622 : Expr := (Expr.letE e1576 e1612 e1621)
private abbrev e1623 : Expr := (Expr.lam e1552 e1622)
private abbrev e1624 : Expr := (Expr.lam e2 e1623)
private abbrev e1625 : Expr := (Expr.lam e1 e1624)
private abbrev e1626 : Expr := (Expr.lam e0 e1625)
private abbrev e9318 : Expr := (Expr.app e9177 e8935)
private abbrev e9319 : Expr := (Expr.app e9318 e2213)
private abbrev e9320 : Expr := (Expr.app e9184 e8935)
private abbrev e9321 : Expr := (Expr.app e9181 e8935)
private abbrev e9322 : Expr := (Expr.lam e2210 e9321)
private abbrev e9323 : Expr := (Expr.app e9322 e2213)
private abbrev e9324 : Expr := (Expr.app e8831 e2213)
private abbrev e9325 : Expr := (Expr.app e9324 e2210)
private abbrev e9326 : Expr := (Expr.app e9325 e8935)
private abbrev e9327 : Expr := (Expr.app e9198 e2213)
private abbrev e9328 : Expr := (Expr.app e9215 e2213)

structure Reads (G : Context) : Prop where
  c0 : G.1.constType 170 1 e6 0
  c1 : G.1.constType 171 1 e12 0
  c31 : G.1.constType 397 1 e12 0
  c80 : G.1.constType 173 1 e917 0
  c82 : G.1.constType 175 2 e951 0
  c104 : G.1.constType 968 1 e1533 0
  v104 : G.1.constValue 968 e1548 0
  plain0 : G.1.natOpClass 170 = 0
  elim0 : G.1.eliminator 170 = false
  plain1 : G.1.natOpClass 171 = 0
  elim1 : G.1.eliminator 171 = false
  plain31 : G.1.natOpClass 397 = 0
  elim31 : G.1.eliminator 397 = false
  plain104 : G.1.natOpClass 968 = 0
  elim104 : G.1.eliminator 968 = false
  class0 : G.1.natOpClass 170 = 0
  class1 : G.1.natOpClass 171 = 0
  class31 : G.1.natOpClass 397 = 0
  kindEqRec : G.1.kind 172 = .recursorSlot
  kindEqCtor : G.1.kind 171 = .ctorSlot
  privateEqRec : G.1.slotPrivate 172 = false
  privateEqCtor : G.1.slotPrivate 171 = false
  privateRhs : G.2.exprPrivate e2293 = false
  univEqRec : G.2.universeCount 172 = 2
  recDataEq : G.1.recData 172 4 1 0
  kEqRec : G.2.recK 172 2 0
  isEq : G.2.isInd 170 = true
  parentEq : G.2.ctorOf 171 170 0
  dataEq : G.2.ctorData 171 2 0 0
  eqItem : G.2.recItem 172 0 0 171 e2293
  eqRecType : G.1.constType 172 2 e38 0

private theorem h7 (s : Reads G) : Core.Check G.1 G.2 e0 e311 :=
  baseFull (.check_sort (Level.param 0) ⟨by decide, by decide⟩)

private theorem h14 (s : Reads G) : Core.Check G.1 G.2 e2210 e0 :=
  baseFull (.check_fvar 0 e0 ⟨by decide, by decide⟩)

private theorem h103 (s : Reads G) : Core.Check G.1 G.2 e7 e6 :=
  baseFull (.check_const 170 1 0 [(Level.param 0)] e6 e6 rfl s.c0 (by lv) ⟨by decide, by decide⟩)

private theorem h104 (s : Reads G) : Core.Check G.1 G.2 e2231 e2212 :=
  baseFull (.check_app e7 e2210 e6 e0 e5 e0 e2212 (h103 s) (.inl rfl) (h14 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2210] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h105 (s : Reads G) : Core.Check G.1 G.2 e2213 e2210 :=
  baseFull (.check_fvar 1 e2210 ⟨by decide, by decide⟩)

private theorem h106 (s : Reads G) : Core.Check G.1 G.2 e2235 e2211 :=
  baseFull (.check_app e2231 e2213 e2212 e2210 e2211 e2210 e2211 (h104 s) (.inl rfl) (h105 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2213] rfl e2211 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11304 (s : Reads G) : Core.Check G.1 G.2 e918 e917 :=
  baseFull (.check_const 173 1 0 [(Level.param 0)] e917 e917 rfl s.c80 (by lv) ⟨by decide, by decide⟩)

private theorem h11305 (s : Reads G) : Core.Check G.1 G.2 e5385 e5358 :=
  baseFull (.check_app e918 e2210 e917 e0 e916 e0 e5358 (h11304 s) (.inl rfl) (h14 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2210] rfl e916 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11306 (s : Reads G) : Core.Check G.1 G.2 e5390 e915 :=
  baseFull (.check_app e5385 e2213 e5358 e2210 e915 e2210 e915 (h11305 s) (.inl rfl) (h105 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2213] rfl e915 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11307 (s : Reads G) : Core.Check G.1 G.2 e5391 e2211 :=
  baseFull (.check_app e5390 e2210 e915 e0 e914 e0 e2211 (h11306 s) (.inl rfl) (h14 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2210] rfl e914 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13763 (s : Reads G) : Core.Check G.1 G.2 e2548 e2210 :=
  baseFull (.check_fvar 2 e2210 ⟨by decide, by decide⟩)

private theorem h21030 (s : Reads G) : Core.Check G.1 G.2 e8748 e3 :=
  baseFull (.check_app e2235 e2548 e2211 e2210 e3 e2210 e3 (h106 s) (.inl rfl) (h13763 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2548] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21128 (s : Reads G) : Core.Check G.1 G.2 e1516 e12 :=
  baseFull (.check_const 397 1 0 [(Level.param 0)] e12 e12 rfl s.c31 (by lv) ⟨by decide, by decide⟩)

private theorem h21129 (s : Reads G) : Core.Check G.1 G.2 e8757 e2234 :=
  baseFull (.check_app e1516 e2210 e12 e0 e11 e0 e2234 (h21128 s) (.inl rfl) (h14 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2210] rfl e11 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21255 (s : Reads G) : Core.Check G.1 G.2 e1526 e8823 :=
  baseFull (.check_const 170 1 0 [(Level.succ (Level.param 0))] e6 e8823 rfl s.c0 (by lv) ⟨by decide, by decide⟩)

private theorem h21262 (s : Reads G) : Core.Check G.1 G.2 e1527 e8825 :=
  baseFull (.check_app e1526 e0 e8823 e311 e5 e311 e8825 (h21255 s) (.inl rfl) (h7 s) (fun h => (h rfl).elim) (by exact plugCorrect [e0] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21264 (s : Reads G) : Core.Check G.1 G.2 e8814 e8824 :=
  baseFull (.check_app e1527 e2210 e8825 e0 e8824 e0 e8824 (h21262 s) (.inl rfl) (h14 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2210] rfl e8824 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21265 (s : Reads G) : Core.Check G.1 G.2 e8819 e0 :=
  baseFull (.check_fvar 1 e0 ⟨by decide, by decide⟩)

private theorem h21267 (s : Reads G) : Core.Check G.1 G.2 e8820 e3 :=
  baseFull (.check_app e8814 e8819 e8824 e0 e3 e0 e3 (h21264 s) (.inl rfl) (h21265 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8819] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21527 (s : Reads G) : Core.Check G.1 G.2 e8928 e3 :=
  baseFull (.check_app e5391 e2548 e2211 e2210 e3 e2210 e3 (h11307 s) (.inl rfl) (h13763 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2548] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21529 (s : Reads G) : Core.Check G.1 G.2 e8929 e3 :=
  baseFull (.check_pi e8928 e8748 e8748 e3 e3 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8930] rfl e8748 0 (by decide)) (h21527 s) (.inl rfl) (h21030 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21530 (s : Reads G) : Core.Check G.1 G.2 e8927 e3 :=
  baseFull (.check_pi e2210 e8926 e8929 e0 e3 2 (Level.param 0) Level.zero Level.zero (by decide) (by exact plugCorrect [e2548] rfl e8926 0 (by decide)) (h14 s) (.inl rfl) (h21529 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21531 (s : Reads G) : Core.Check G.1 G.2 e8923 e3 :=
  baseFull (.check_pi e2210 e8922 e8927 e0 e3 1 (Level.param 0) Level.zero Level.zero (by decide) (by exact plugCorrect [e2213] rfl e8922 0 (by decide)) (h14 s) (.inl rfl) (h21530 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21532 (s : Reads G) : Core.Check G.1 G.2 e1558 e3 :=
  baseFull (.check_pi e0 e1557 e8923 e311 e3 0 (Level.succ (Level.param 0)) Level.zero Level.zero (by decide) (by exact plugCorrect [e2210] rfl e1557 0 (by decide)) (h7 s) (.inl rfl) (h21531 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21646 (s : Reads G) : Core.Check G.1 G.2 e8982 e915 :=
  baseFull (.check_app e5385 e2548 e5358 e2210 e915 e2210 e915 (h11305 s) (.inl rfl) (h13763 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2548] rfl e915 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21649 (s : Reads G) : Core.Check G.1 G.2 e8983 e8996 :=
  baseFull (.check_app e8982 e8819 e915 e0 e914 e0 e8996 (h21646 s) (.inl rfl) (h21265 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8819] rfl e914 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21650 (s : Reads G) : Core.Check G.1 G.2 e8991 e8819 :=
  baseFull (.check_fvar 3 e8819 ⟨by decide, by decide⟩)

private theorem h21652 (s : Reads G) : Core.Check G.1 G.2 e8992 e3 :=
  baseFull (.check_app e8983 e8991 e8996 e8819 e3 e8819 e3 (h21649 s) (.inl rfl) (h21650 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8991] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21667 (s : Reads G) : Core.Check G.1 G.2 e8972 e9003 :=
  baseFull (.check_app e7 e8819 e6 e0 e5 e0 e9003 (h103 s) (.inl rfl) (h21265 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8819] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21677 (s : Reads G) : Core.Check G.1 G.2 e1564 e1533 :=
  baseFull (.check_const 968 1 0 [(Level.param 0)] e1533 e1533 rfl s.c104 (by lv) ⟨by decide, by decide⟩)

private theorem h21678 (s : Reads G) : Core.Check G.1 G.2 e8959 e8818 :=
  baseFull (.check_app e1564 e2210 e1533 e0 e1532 e0 e8818 (h21677 s) (.inl rfl) (h14 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2210] rfl e1532 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21679 (s : Reads G) : Core.Check G.1 G.2 e8973 e8822 :=
  baseFull (.check_app e8959 e8819 e8818 e0 e8817 e0 e8822 (h21678 s) (.inl rfl) (h21265 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8819] rfl e8817 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21680 (s : Reads G) : Core.Check G.1 G.2 e8998 e8820 :=
  baseFull (.check_fvar 4 e8820 ⟨by decide, by decide⟩)

private theorem h21682 (s : Reads G) : Core.Check G.1 G.2 e8999 e8821 :=
  baseFull (.check_app e8973 e8998 e8822 e8820 e8821 e8820 e8821 (h21679 s) (.inl rfl) (h21680 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8998] rfl e8821 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21683 (s : Reads G) : Core.Check G.1 G.2 e9000 e8819 :=
  baseFull (.check_app e8999 e2548 e8821 e2210 e8819 e2210 e8819 (h21682 s) (.inl rfl) (h13763 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2548] rfl e8819 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21685 (s : Reads G) : Core.Check G.1 G.2 e9001 e8996 :=
  baseFull (.check_app e8972 e9000 e9003 e8819 e8996 e8819 e8996 (h21667 s) (.inl rfl) (h21683 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9000] rfl e8996 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21686 (s : Reads G) : Core.Check G.1 G.2 e9002 e3 :=
  baseFull (.check_app e9001 e8991 e8996 e8819 e3 e8819 e3 (h21685 s) (.inl rfl) (h21650 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8991] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21687 (s : Reads G) : Core.Check G.1 G.2 e8994 e3 :=
  baseFull (.check_pi e8820 e8993 e9002 e3 e3 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8998] rfl e8993 0 (by decide)) (h21267 s) (.inl rfl) (h21686 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21688 (s : Reads G) : Core.Check G.1 G.2 e8995 e3 :=
  baseFull (.check_pi e8992 e8994 e8994 e3 e3 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8997] rfl e8994 0 (by decide)) (h21652 s) (.inl rfl) (h21687 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21689 (s : Reads G) : Core.Check G.1 G.2 e8990 e3 :=
  baseFull (.check_pi e8819 e8989 e8995 e0 e3 3 (Level.param 0) Level.zero Level.zero (by decide) (by exact plugCorrect [e8991] rfl e8989 0 (by decide)) (h21265 s) (.inl rfl) (h21688 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21690 (s : Reads G) : Core.Check G.1 G.2 e8981 e3 :=
  baseFull (.check_pi e2210 e8980 e8990 e0 e3 2 (Level.param 0) Level.zero Level.zero (by decide) (by exact plugCorrect [e2548] rfl e8980 0 (by decide)) (h14 s) (.inl rfl) (h21689 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21691 (s : Reads G) : Core.Check G.1 G.2 e8969 e3 :=
  baseFull (.check_pi e0 e8968 e8981 e311 e3 1 (Level.succ (Level.param 0)) Level.zero Level.zero (by decide) (by exact plugCorrect [e8819] rfl e8968 0 (by decide)) (h7 s) (.inl rfl) (h21690 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21692 (s : Reads G) : Core.Check G.1 G.2 e1576 e3 :=
  baseFull (.check_pi e0 e1575 e8969 e311 e3 0 (Level.succ (Level.param 0)) Level.zero Level.zero (by decide) (by exact plugCorrect [e2210] rfl e1575 0 (by decide)) (h7 s) (.inl rfl) (h21691 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21820 (s : Reads G) : Core.Check G.1 G.2 e1577 e9083 :=
  baseFull (.check_const 175 2 0 [Level.zero,(Level.param 0)] e951 e9083 rfl s.c82 (by lv) ⟨by decide, by decide⟩)

private theorem h21847 (s : Reads G) : Core.Check G.1 G.2 e9004 e9099 :=
  baseFull (.check_app e1577 e2210 e9083 e0 e9082 e0 e9099 (h21820 s) (.inl rfl) (h14 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2210] rfl e9082 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21868 (s : Reads G) : Core.Check G.1 G.2 e9039 e9110 :=
  baseFull (.check_app e9004 e2548 e9099 e2210 e9098 e2210 e9110 (h21847 s) (.inl rfl) (h13763 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2548] rfl e9098 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21894 (s : Reads G) : Core.Check G.1 G.2 e9111 e0 :=
  baseFull (.check_fvar 3 e0 ⟨by decide, by decide⟩)

private theorem h21907 (s : Reads G) : Core.Check G.1 G.2 e9112 e9129 :=
  baseFull (.check_app e8982 e9111 e915 e0 e914 e0 e9129 (h21646 s) (.inl rfl) (h21894 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9111] rfl e914 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21908 (s : Reads G) : Core.Check G.1 G.2 e9124 e9111 :=
  baseFull (.check_fvar 4 e9111 ⟨by decide, by decide⟩)

private theorem h21910 (s : Reads G) : Core.Check G.1 G.2 e9125 e3 :=
  baseFull (.check_app e9112 e9124 e9129 e9111 e3 e9111 e3 (h21907 s) (.inl rfl) (h21908 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9124] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21913 (s : Reads G) : Core.Check G.1 G.2 e9114 e3 :=
  baseFull (.check_app e8814 e9111 e8824 e0 e3 e0 e3 (h21264 s) (.inl rfl) (h21894 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9111] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21927 (s : Reads G) : Core.Check G.1 G.2 e9115 e9136 :=
  baseFull (.check_app e7 e9111 e6 e0 e5 e0 e9136 (h103 s) (.inl rfl) (h21894 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9111] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21933 (s : Reads G) : Core.Check G.1 G.2 e9116 e9138 :=
  baseFull (.check_app e8959 e9111 e8818 e0 e8817 e0 e9138 (h21678 s) (.inl rfl) (h21894 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9111] rfl e8817 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21934 (s : Reads G) : Core.Check G.1 G.2 e9131 e9114 :=
  baseFull (.check_fvar 5 e9114 ⟨by decide, by decide⟩)

private theorem h21936 (s : Reads G) : Core.Check G.1 G.2 e9132 e9137 :=
  baseFull (.check_app e9116 e9131 e9138 e9114 e9137 e9114 e9137 (h21933 s) (.inl rfl) (h21934 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9131] rfl e9137 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21938 (s : Reads G) : Core.Check G.1 G.2 e9133 e9111 :=
  baseFull (.check_app e9132 e2548 e9137 e2210 e9111 e2210 e9111 (h21936 s) (.inl rfl) (h13763 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2548] rfl e9111 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21940 (s : Reads G) : Core.Check G.1 G.2 e9134 e9129 :=
  baseFull (.check_app e9115 e9133 e9136 e9111 e9129 e9111 e9129 (h21927 s) (.inl rfl) (h21938 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9133] rfl e9129 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21941 (s : Reads G) : Core.Check G.1 G.2 e9135 e3 :=
  baseFull (.check_app e9134 e9124 e9129 e9111 e3 e9111 e3 (h21940 s) (.inl rfl) (h21908 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9124] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21942 (s : Reads G) : Core.Check G.1 G.2 e9127 e3 :=
  baseFull (.check_pi e9114 e9126 e9135 e3 e3 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e9131] rfl e9126 0 (by decide)) (h21913 s) (.inl rfl) (h21941 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21944 (s : Reads G) : Core.Check G.1 G.2 e9128 e9139 :=
  baseFull (.check_lam e9125 e9127 e9127 e3 e3 e3 5 Level.zero (by decide) (by exact plugCorrect [e9130] rfl e9127 0 (by decide)) (h21910 s) (.inl rfl) (h21942 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h21950 (s : Reads G) : Core.Check G.1 G.2 e9123 e9141 :=
  baseFull (.check_lam e9111 e9122 e9128 e9139 e9140 e0 4 (Level.param 0) (by decide) (by exact plugCorrect [e9124] rfl e9122 0 (by decide)) (h21894 s) (.inl rfl) (h21944 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h21960 (s : Reads G) : Core.Check G.1 G.2 e9048 e9102 :=
  baseFull (.check_lam e0 e9047 e9123 e9141 e9101 e311 3 (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e9111] rfl e9047 0 (by decide)) (h7 s) (.inl rfl) (h21950 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h21983 (s : Reads G) : Core.Check G.1 G.2 e9049 e9151 :=
  baseFull (.check_app e9039 e9048 e9110 e9102 e9109 e9102 e9151 (h21868 s) (.inl rfl) (h21960 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9048] rfl e9109 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21984 (s : Reads G) : Core.Check G.1 G.2 e8895 e3 :=
  baseFull (.check_app e8814 e2210 e8824 e0 e3 e0 e3 (h21264 s) (.inl rfl) (h14 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2210] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21996 (s : Reads G) : Core.Check G.1 G.2 e9020 e9157 :=
  baseFull (.check_app e8959 e2210 e8818 e0 e8817 e0 e9157 (h21678 s) (.inl rfl) (h14 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2210] rfl e8817 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21997 (s : Reads G) : Core.Check G.1 G.2 e9152 e8895 :=
  baseFull (.check_fvar 3 e8895 ⟨by decide, by decide⟩)

private theorem h21999 (s : Reads G) : Core.Check G.1 G.2 e9153 e9156 :=
  baseFull (.check_app e9020 e9152 e9157 e8895 e9156 e8895 e9156 (h21996 s) (.inl rfl) (h21997 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9152] rfl e9156 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22000 (s : Reads G) : Core.Check G.1 G.2 e9154 e2210 :=
  baseFull (.check_app e9153 e2548 e9156 e2210 e2210 e2210 e2210 (h21999 s) (.inl rfl) (h13763 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2548] rfl e2210 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22006 (s : Reads G) : Core.Check G.1 G.2 e9155 e9159 :=
  baseFull (.check_app e8757 e9154 e2234 e2210 e2233 e2210 e9159 (h21129 s) (.inl rfl) (h22000 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9154] rfl e2233 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22015 (s : Reads G) : Core.Check G.1 G.2 e9052 e9162 :=
  baseFull (.check_lam e8895 e9051 e9155 e9159 e9161 e3 3 Level.zero (by decide) (by exact plugCorrect [e9152] rfl e9051 0 (by decide)) (h21984 s) (.inl rfl) (h22006 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22031 (s : Reads G) : Core.Red G.1 G.2 e9142 e9168 :=
  baseFull (.red_beta e0 e9047 e2210 e9168 (by exact plugCorrect [e2210] rfl e9047 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22032 (s : Reads G) : Core.Red G.1 G.2 e9143 e9169 :=
  baseFull (.red_app e9142 e9168 e2548 (h22031 s) ⟨by decide, by decide⟩)

private theorem h22040 (s : Reads G) : Core.Red G.1 G.2 e9169 e9173 :=
  baseFull (.red_beta e2210 e9167 e2548 e9173 (by exact plugCorrect [e2548] rfl e9167 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22041 (s : Reads G) : Core.Red G.1 G.2 e9143 e9173 :=
  baseFull (.red_trans e9143 e9169 e9173 (h22032 s) (h22040 s) ⟨by decide, by decide⟩)

private theorem h22042 (s : Reads G) : Core.Red G.1 G.2 e9144 e9174 :=
  baseFull (.red_app e9143 e9173 e9104 (h22041 s) ⟨by decide, by decide⟩)

private theorem h22044 (s : Reads G) : Core.Red G.1 G.2 e9174 e9172 :=
  baseFull (.red_beta e9170 e9172 e9104 e9172 (by exact plugCorrect [e9104] rfl e9172 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22045 (s : Reads G) : Core.Red G.1 G.2 e9144 e9172 :=
  baseFull (.red_trans e9144 e9174 e9172 (h22042 s) (h22044 s) ⟨by decide, by decide⟩)

private theorem h22067 (s : Reads G) : Core.Red G.1 G.2 e1564 e1548 :=
  baseFull (.red_delta 968 1 0 [(Level.param 0)] e1548 e1533 e1548 rfl s.plain104 s.elim104 s.v104 s.c104 (by lv) ⟨by decide, by decide⟩)

private theorem h22068 (s : Reads G) : Core.Red G.1 G.2 e8959 e9176 :=
  baseFull (.red_app e1564 e1548 e2210 (h22067 s) ⟨by decide, by decide⟩)

private theorem h22069 (s : Reads G) : Core.Red G.1 G.2 e9020 e9177 :=
  baseFull (.red_app e8959 e9176 e2210 (h22068 s) ⟨by decide, by decide⟩)

private theorem h22070 (s : Reads G) : Core.Red G.1 G.2 e9153 e9178 :=
  baseFull (.red_app e9020 e9177 e9152 (h22069 s) ⟨by decide, by decide⟩)

private theorem h22071 (s : Reads G) : Core.Red G.1 G.2 e9154 e9179 :=
  baseFull (.red_app e9153 e9178 e2548 (h22070 s) ⟨by decide, by decide⟩)

private theorem h22072 (s : Reads G) : Core.Red G.1 G.2 e9176 e8837 :=
  baseFull (.red_beta e0 e1547 e2210 e8837 (by exact plugCorrect [e2210] rfl e1547 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22073 (s : Reads G) : Core.Red G.1 G.2 e9177 e9180 :=
  baseFull (.red_app e9176 e8837 e2210 (h22072 s) ⟨by decide, by decide⟩)

private theorem h22079 (s : Reads G) : Core.Red G.1 G.2 e9180 e9184 :=
  baseFull (.red_beta e0 e8836 e2210 e9184 (by exact plugCorrect [e2210] rfl e8836 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22080 (s : Reads G) : Core.Red G.1 G.2 e9177 e9184 :=
  baseFull (.red_trans e9177 e9180 e9184 (h22073 s) (h22079 s) ⟨by decide, by decide⟩)

private theorem h22081 (s : Reads G) : Core.Red G.1 G.2 e9178 e9185 :=
  baseFull (.red_app e9177 e9184 e9152 (h22080 s) ⟨by decide, by decide⟩)

private theorem h22087 (s : Reads G) : Core.Red G.1 G.2 e9185 e9187 :=
  baseFull (.red_beta e8895 e9183 e9152 e9187 (by exact plugCorrect [e9152] rfl e9183 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22088 (s : Reads G) : Core.Red G.1 G.2 e9178 e9187 :=
  baseFull (.red_trans e9178 e9185 e9187 (h22081 s) (h22087 s) ⟨by decide, by decide⟩)

private theorem h22089 (s : Reads G) : Core.Red G.1 G.2 e9179 e9188 :=
  baseFull (.red_app e9178 e9187 e2548 (h22088 s) ⟨by decide, by decide⟩)

private theorem h22095 (s : Reads G) : Core.Red G.1 G.2 e9188 e9191 :=
  baseFull (.red_beta e2210 e9186 e2548 e9191 (by exact plugCorrect [e2548] rfl e9186 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22096 (s : Reads G) : Core.Infer G.1 G.2 e9152 e8895 :=
  baseFull (.infer_fvar 3 e8895 ⟨by decide, by decide⟩)

private theorem h22126 (s : Reads G) : Core.Infer G.1 G.2 e1526 e8823 :=
  baseFull (.infer_const 170 1 0 [(Level.succ (Level.param 0))] e6 e8823 rfl s.c0 (by lv) ⟨by decide, by decide⟩)

private theorem h22127 (s : Reads G) : Core.Infer G.1 G.2 e1527 e8825 :=
  baseFull (.infer_app e1526 e0 e8823 e311 e5 e8825 (h22126 s) (.inl rfl) (by exact plugCorrect [e0] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22128 (s : Reads G) : Core.Infer G.1 G.2 e8814 e8824 :=
  baseFull (.infer_app e1527 e2210 e8825 e0 e8824 e8824 (h22127 s) (.inl rfl) (by exact plugCorrect [e2210] rfl e8824 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22129 (s : Reads G) : Core.Infer G.1 G.2 e8895 e3 :=
  baseFull (.infer_app e8814 e2210 e8824 e0 e3 e3 (h22128 s) (.inl rfl) (by exact plugCorrect [e2210] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22140 (s : Reads G) : Core.Infer G.1 G.2 e8852 e9204 :=
  baseFull (.infer_const 171 1 0 [(Level.succ (Level.param 0))] e12 e9204 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h22147 (s : Reads G) : Core.Infer G.1 G.2 e8867 e9207 :=
  baseFull (.infer_app e8852 e0 e9204 e311 e9203 e9207 (h22140 s) (.inl rfl) (by exact plugCorrect [e0] rfl e9203 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22151 (s : Reads G) : Core.Infer G.1 G.2 e8880 e8895 :=
  baseFull (.infer_app e8867 e2210 e9207 e0 e9206 e8895 (h22147 s) (.inl rfl) (by exact plugCorrect [e2210] rfl e9206 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22154 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e9152 1 :=
  baseFull (.normal_shape e9152 1 (.inl rfl) (.shape_other _ e9152 [] (Spine.spine_head e9152 (fun _ _ h => nomatch h)) (by trivial)))

private theorem h22156 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e8880 1 :=
  baseFull (.normal_shape e8880 1 (.inl rfl) (NatAddGo.shapeConst (IotaWitness.spine 171 [(Level.succ (Level.param 0))] [e0,e2210]) s.elim1 s.plain1))

private theorem h22157 (s : Reads G) : Core.DefEq G.1 G.2 e9152 e8880 true :=
  baseFull (.defeq_irrel e9152 e8880 e8895 e3 e8895 Level.zero true true (by decide) (by decide) (h22096 s) (h22129 s) (.inl rfl) rfl (h22151 s) (fun h => (h rfl).elim) (h22154 s) (h22156 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22166 (s : Reads G) : Core.Red G.1 G.2 e9191 e9199 := by
  let row : RecursorRows.Row := ⟨172,171,0,0,[(Level.param 0),(Level.succ (Level.param 0))],[(Level.succ (Level.param 0))],[e0,e2210,e8830,e2548],[e2210],[],e9152,
    e8880,[e0,e2210],[],e2293,e9195⟩
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota_k _ _ row
    (ty := e8895) (family := e8895) (c := 170) (is := [e2210])
  · exact ⟨s.kindEqRec,s.univEqRec.symm,(Spine.spine_app _ e9152 _ [e0,e2210,e8830,e2548,e2210] (Spine.spine_app _ e2210 _ [e0,e2210,e8830,e2548] (Spine.spine_app _ e2548 _ [e0,e2210,e8830] (Spine.spine_app _ e8830 _ [e0,e2210] (Spine.spine_app _ e2210 _ [e0] (Spine.spine_app _ e0 _ [] (Spine.spine_head e1534 (fun _ _ h => nomatch h)))))))),s.recDataEq⟩
  · exact ⟨s.kindEqCtor,s.privateEqRec,s.privateEqCtor,s.privateRhs⟩
  · exact (Spine.spine_app _ e2210 _ [e0] (Spine.spine_app _ e0 _ [] (Spine.spine_head e8852 (fun _ _ h => nomatch h))))
  · exact s.kEqRec
  · rfl
  · exact h22096 s
  · exact (.inl rfl)
  · exact (fun _ => h22157 s)
  · exact s.isEq
  · exact s.parentEq
  · exact (Spine.spine_app _ e2210 _ [e0,e2210] (Spine.spine_app _ e2210 _ [e0] (Spine.spine_app _ e0 _ [] (Spine.spine_head e1526 (fun _ _ h => nomatch h)))))
  · rfl
  · rfl
  · refine ⟨rfl,rfl,?_,s.eqItem,by lv,rfl⟩
    rw [s.univEqRec]
    decide
  · refine ⟨0,s.dataEq,e38,e32,s.eqRecType,?_,e3,(h22129 s),
      Level.zero,(.inl rfl),rfl⟩
    repeat' first | exact .pi_tail_nil _ | apply PiTail.pi_tail_step
  · exact ⟨rfl,rfl⟩

private theorem h22171 (s : Reads G) : Core.Red G.1 G.2 e9196 e9210 :=
  baseFull (.red_beta e311 e9194 e0 e9210 (by exact plugCorrect [e0] rfl e9194 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22172 (s : Reads G) : Core.Red G.1 G.2 e9197 e9211 :=
  baseFull (.red_app e9196 e9210 e2210 (h22171 s) ⟨by decide, by decide⟩)

private theorem h22175 (s : Reads G) : Core.Red G.1 G.2 e9211 e9213 :=
  baseFull (.red_beta e0 e9209 e2210 e9213 (by exact plugCorrect [e2210] rfl e9209 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22176 (s : Reads G) : Core.Red G.1 G.2 e9197 e9213 :=
  baseFull (.red_trans e9197 e9211 e9213 (h22172 s) (h22175 s) ⟨by decide, by decide⟩)

private theorem h22177 (s : Reads G) : Core.Red G.1 G.2 e9198 e9214 :=
  baseFull (.red_app e9197 e9213 e8830 (h22176 s) ⟨by decide, by decide⟩)

private theorem h22180 (s : Reads G) : Core.Red G.1 G.2 e9214 e9215 :=
  baseFull (.red_beta e8878 e9212 e8830 e9215 (by exact plugCorrect [e8830] rfl e9212 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22181 (s : Reads G) : Core.Red G.1 G.2 e9198 e9215 :=
  baseFull (.red_trans e9198 e9214 e9215 (h22177 s) (h22180 s) ⟨by decide, by decide⟩)

private theorem h22182 (s : Reads G) : Core.Red G.1 G.2 e9199 e9216 :=
  baseFull (.red_app e9198 e9215 e2548 (h22181 s) ⟨by decide, by decide⟩)

private theorem h22183 (s : Reads G) : Core.Red G.1 G.2 e9216 e2548 :=
  baseFull (.red_beta e8889 e1 e2548 e2548 (by exact plugCorrect [e2548] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22184 (s : Reads G) : Core.Red G.1 G.2 e9199 e2548 :=
  baseFull (.red_trans e9199 e9216 e2548 (h22182 s) (h22183 s) ⟨by decide, by decide⟩)

private theorem h22185 (s : Reads G) : Core.Red G.1 G.2 e9191 e2548 :=
  baseFull (.red_trans e9191 e9199 e2548 (h22166 s) (h22184 s) ⟨by decide, by decide⟩)

private theorem h22186 (s : Reads G) : Core.Red G.1 G.2 e9188 e2548 :=
  baseFull (.red_trans e9188 e9191 e2548 (h22095 s) (h22185 s) ⟨by decide, by decide⟩)

private theorem h22187 (s : Reads G) : Core.Red G.1 G.2 e9179 e2548 :=
  baseFull (.red_trans e9179 e9188 e2548 (h22089 s) (h22186 s) ⟨by decide, by decide⟩)

private theorem h22190 (s : Reads G) : Core.DefEq G.1 G.2 e9179 e2548 true :=
  baseFull (.defeq_red e9179 e2548 e2548 true true false (h22187 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e2548 [] (Spine.spine_head e2548 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22191 (s : Reads G) : Core.DefEq G.1 G.2 e9154 e2548 true :=
  baseFull (.defeq_red e9154 e9179 e2548 true true true (h22071 s) (fun _ => h22190 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22192 (s : Reads G) : Core.DefEq G.1 G.2 e2548 e9154 true :=
  baseFull (.defeq_symm e2548 e9154 true true (h22191 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22198 (s : Reads G) : Core.DefEq G.1 G.2 e9175 e9159 true :=
  baseFull (.defeq_app e9158 e2548 e9158 e9154 true true (fun h => (h rfl).elim) (fun _ => h22192 s) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.param 0)] [e2210,e9154,e2548]) s.elim0 s.plain0) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.param 0)] [e2210,e9154,e9154]) s.elim0 s.plain0) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22199 (s : Reads G) : Core.DefEq G.1 G.2 e9172 e9162 true :=
  baseFull (.defeq_pi e8895 e8895 e9171 e9161 e9175 e9159 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e9152] rfl e9171 0 (by decide)) (by exact plugCorrect [e9152] rfl e9161 0 (by decide)) (fun _ => h22198 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22200 (s : Reads G) : Core.DefEq G.1 G.2 e9144 e9162 true :=
  baseFull (.defeq_red e9144 e9172 e9162 true true true (h22045 s) (fun _ => h22199 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22201 (s : Reads G) : Core.DefEq G.1 G.2 e9162 e9144 true :=
  baseFull (.defeq_symm e9162 e9144 true true (h22200 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22203 (s : Reads G) : Core.Check G.1 G.2 e9053 e9150 :=
  baseFull (.check_app e9049 e9052 e9151 e9144 e9150 e9162 e9150 (h21983 s) (.inl rfl) (h22015 s) (fun _ => h22201 s) (by exact plugCorrect [e9052] rfl e9150 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22213 (s : Reads G) : Core.Check G.1 G.2 e9054 e9221 :=
  baseFull (.check_app e9053 e8819 e9150 e0 e9149 e0 e9221 (h22203 s) (.inl rfl) (h21265 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8819] rfl e9149 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22218 (s : Reads G) : Core.Check G.1 G.2 e9059 e9224 :=
  baseFull (.check_app e9054 e8991 e9221 e8819 e9220 e8819 e9224 (h22213 s) (.inl rfl) (h21650 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8991] rfl e9220 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22219 (s : Reads G) : Core.Check G.1 G.2 e8997 e8992 :=
  baseFull (.check_fvar 4 e8992 ⟨by decide, by decide⟩)

private theorem h22222 (s : Reads G) : Core.Check G.1 G.2 e9062 e9225 :=
  baseFull (.check_app e9059 e8997 e9224 e8992 e9223 e8992 e9225 (h22218 s) (.inl rfl) (h22219 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8997] rfl e9223 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22226 (s : Reads G) : Core.Check G.1 G.2 e9061 e9224 :=
  baseFull (.check_lam e8992 e9060 e9062 e9225 e9223 e3 4 Level.zero (by decide) (by exact plugCorrect [e8997] rfl e9060 0 (by decide)) (h21652 s) (.inl rfl) (h22222 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22236 (s : Reads G) : Core.Check G.1 G.2 e9058 e9221 :=
  baseFull (.check_lam e8819 e9057 e9061 e9224 e9220 e0 3 (Level.param 0) (by decide) (by exact plugCorrect [e8991] rfl e9057 0 (by decide)) (h21265 s) (.inl rfl) (h22226 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22266 (s : Reads G) : Core.Check G.1 G.2 e9038 e9231 :=
  baseFull (.check_lam e2210 e9037 e9058 e9221 e9230 e0 2 (Level.param 0) (by decide) (by exact plugCorrect [e2548] rfl e9037 0 (by decide)) (h14 s) (.inl rfl) (h22236 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22283 (s : Reads G) : Core.Check G.1 G.2 e9032 e9238 :=
  baseFull (.check_lam e0 e9031 e9038 e9231 e9237 e311 1 (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e8819] rfl e9031 0 (by decide)) (h7 s) (.inl rfl) (h22266 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22325 (s : Reads G) : Core.Check G.1 G.2 e1612 e9246 :=
  baseFull (.check_lam e0 e1611 e9032 e9238 e9245 e311 0 (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e2210] rfl e1611 0 (by decide)) (h7 s) (.inl rfl) (h22283 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22360 (s : Reads G) : Core.Red G.1 G.2 e9217 e9248 :=
  baseFull (.red_beta e0 e9047 e8819 e9248 (by exact plugCorrect [e8819] rfl e9047 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22361 (s : Reads G) : Core.Red G.1 G.2 e9222 e9249 :=
  baseFull (.red_app e9217 e9248 e8991 (h22360 s) ⟨by decide, by decide⟩)

private theorem h22363 (s : Reads G) : Core.Red G.1 G.2 e9249 e9250 :=
  baseFull (.red_beta e8819 e9247 e8991 e9250 (by exact plugCorrect [e8991] rfl e9247 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22364 (s : Reads G) : Core.Red G.1 G.2 e9222 e9250 :=
  baseFull (.red_trans e9222 e9249 e9250 (h22361 s) (h22363 s) ⟨by decide, by decide⟩)

private theorem h22365 (s : Reads G) : Core.Red G.1 G.2 e9225 e9251 :=
  baseFull (.red_app e9222 e9250 e8997 (h22364 s) ⟨by decide, by decide⟩)

private theorem h22366 (s : Reads G) : Core.Red G.1 G.2 e9251 e8994 :=
  baseFull (.red_beta e8992 e8994 e8997 e8994 (by exact plugCorrect [e8997] rfl e8994 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22367 (s : Reads G) : Core.Red G.1 G.2 e9225 e8994 :=
  baseFull (.red_trans e9225 e9251 e8994 (h22365 s) (h22366 s) ⟨by decide, by decide⟩)

private theorem h22370 (s : Reads G) : Core.DefEq G.1 G.2 e9225 e8994 true :=
  baseFull (.defeq_red e9225 e8994 e8994 true true false (h22367 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e8994 [] (Spine.spine_head e8994 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22371 (s : Reads G) : Core.DefEq G.1 G.2 e9224 e8995 true :=
  baseFull (.defeq_pi e8992 e8992 e9223 e8994 e9225 e8994 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8997] rfl e9223 0 (by decide)) (by exact plugCorrect [e8997] rfl e8994 0 (by decide)) (fun _ => h22370 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22372 (s : Reads G) : Core.DefEq G.1 G.2 e9221 e8990 true :=
  baseFull (.defeq_pi e8819 e8819 e9220 e8989 e9224 e8995 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8991] rfl e9220 0 (by decide)) (by exact plugCorrect [e8991] rfl e8989 0 (by decide)) (fun _ => h22371 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22373 (s : Reads G) : Core.DefEq G.1 G.2 e9231 e8981 true :=
  baseFull (.defeq_pi e2210 e2210 e9230 e8980 e9221 e8990 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e2548] rfl e9230 0 (by decide)) (by exact plugCorrect [e2548] rfl e8980 0 (by decide)) (fun _ => h22372 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22374 (s : Reads G) : Core.DefEq G.1 G.2 e9238 e8969 true :=
  baseFull (.defeq_pi e0 e0 e9237 e8968 e9231 e8981 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8819] rfl e9237 0 (by decide)) (by exact plugCorrect [e8819] rfl e8968 0 (by decide)) (fun _ => h22373 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22375 (s : Reads G) : Core.DefEq G.1 G.2 e9246 e1576 true :=
  baseFull (.defeq_pi e0 e0 e9245 e1575 e9238 e8969 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e2210] rfl e9245 0 (by decide)) (by exact plugCorrect [e2210] rfl e1575 0 (by decide)) (fun _ => h22374 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22389 (s : Reads G) : Core.Check G.1 G.2 e9252 e9238 :=
  baseFull (.check_app e1612 e2210 e9246 e0 e9245 e0 e9238 (h22325 s) (.inl rfl) (h14 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2210] rfl e9245 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22401 (s : Reads G) : Core.Check G.1 G.2 e9253 e9263 :=
  baseFull (.check_app e9252 e2210 e9238 e0 e9237 e0 e9263 (h22389 s) (.inl rfl) (h14 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2210] rfl e9237 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22426 (s : Reads G) : Core.Check G.1 G.2 e9254 e9277 :=
  baseFull (.check_app e9253 e2213 e9263 e2210 e9262 e2210 e9277 (h22401 s) (.inl rfl) (h105 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2213] rfl e9262 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22431 (s : Reads G) : Core.Check G.1 G.2 e9255 e9280 :=
  baseFull (.check_app e9254 e2548 e9277 e2210 e9276 e2210 e9280 (h22426 s) (.inl rfl) (h13763 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2548] rfl e9276 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22432 (s : Reads G) : Core.Check G.1 G.2 e8930 e8928 :=
  baseFull (.check_fvar 3 e8928 ⟨by decide, by decide⟩)

private theorem h22436 (s : Reads G) : Core.Check G.1 G.2 e9256 e9281 :=
  baseFull (.check_app e9255 e8930 e9280 e8928 e9279 e8928 e9281 (h22431 s) (.inl rfl) (h22432 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8930] rfl e9279 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22447 (s : Reads G) : Core.Red G.1 G.2 e9273 e9287 :=
  baseFull (.red_beta e0 e9271 e2210 e9287 (by exact plugCorrect [e2210] rfl e9271 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22448 (s : Reads G) : Core.Red G.1 G.2 e9278 e9288 :=
  baseFull (.red_app e9273 e9287 e2548 (h22447 s) ⟨by decide, by decide⟩)

private theorem h22453 (s : Reads G) : Core.Red G.1 G.2 e9288 e9291 :=
  baseFull (.red_beta e2210 e9286 e2548 e9291 (by exact plugCorrect [e2548] rfl e9286 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22454 (s : Reads G) : Core.Red G.1 G.2 e9278 e9291 :=
  baseFull (.red_trans e9278 e9288 e9291 (h22448 s) (h22453 s) ⟨by decide, by decide⟩)

private theorem h22455 (s : Reads G) : Core.Red G.1 G.2 e9281 e9292 :=
  baseFull (.red_app e9278 e9291 e8930 (h22454 s) ⟨by decide, by decide⟩)

private theorem h22457 (s : Reads G) : Core.Red G.1 G.2 e9292 e9290 :=
  baseFull (.red_beta e8928 e9290 e8930 e9290 (by exact plugCorrect [e8930] rfl e9290 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22458 (s : Reads G) : Core.Red G.1 G.2 e9281 e9290 :=
  baseFull (.red_trans e9281 e9292 e9290 (h22455 s) (h22457 s) ⟨by decide, by decide⟩)

private theorem h22459 (s : Reads G) : Core.Check G.1 G.2 e1618 e9204 :=
  baseFull (.check_const 397 1 0 [(Level.succ (Level.param 0))] e12 e9204 rfl s.c31 (by lv) ⟨by decide, by decide⟩)

private theorem h22460 (s : Reads G) : Core.Check G.1 G.2 e1619 e9207 :=
  baseFull (.check_app e1618 e0 e9204 e311 e9203 e311 e9207 (h22459 s) (.inl rfl) (h7 s) (fun h => (h rfl).elim) (by exact plugCorrect [e0] rfl e9203 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22461 (s : Reads G) : Core.Check G.1 G.2 e8935 e8895 :=
  baseFull (.check_app e1619 e2210 e9207 e0 e9206 e0 e8895 (h22460 s) (.inl rfl) (h14 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2210] rfl e9206 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22472 (s : Reads G) : Core.Check G.1 G.2 e9257 e9296 :=
  baseFull (.check_app e9256 e8935 e9281 e8895 e9289 e8895 e9296 (h22436 s) (.inr (h22458 s)) (h22461 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8935] rfl e9289 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22473 (s : Reads G) : Core.Check G.1 G.2 e8955 e9296 :=
  baseFull (.check_let e1576 e1612 e8954 e9257 e9296 e3 e9246 Level.zero (by exact plugCorrect [e1612] rfl e8954 0 (by decide)) (h21692 s) (.inl rfl) (h22325 s) (fun _ => relax (h22375 s) (by decide) (by decide)) (h22472 s) ⟨by decide, by decide⟩)

private theorem h22475 (s : Reads G) : Core.Check G.1 G.2 e8952 e9297 :=
  baseFull (.check_lam e8928 e8951 e8955 e9296 e9296 e3 3 Level.zero (by decide) (by exact plugCorrect [e8930] rfl e8951 0 (by decide)) (h21527 s) (.inl rfl) (h22473 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22481 (s : Reads G) : Core.Check G.1 G.2 e8947 e9300 :=
  baseFull (.check_lam e2210 e8946 e8952 e9297 e9299 e0 2 (Level.param 0) (by decide) (by exact plugCorrect [e2548] rfl e8946 0 (by decide)) (h14 s) (.inl rfl) (h22475 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22495 (s : Reads G) : Core.Check G.1 G.2 e8940 e9306 :=
  baseFull (.check_lam e2210 e8939 e8947 e9300 e9305 e0 1 (Level.param 0) (by decide) (by exact plugCorrect [e2213] rfl e8939 0 (by decide)) (h14 s) (.inl rfl) (h22481 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22513 (s : Reads G) : Core.Check G.1 G.2 e1626 e9317 :=
  baseFull (.check_lam e0 e1625 e8940 e9306 e9316 e311 0 (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e2210] rfl e1625 0 (by decide)) (h7 s) (.inl rfl) (h22495 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22536 (s : Reads G) : Core.Red G.1 G.2 e9293 e9318 :=
  baseFull (.red_app e9020 e9177 e8935 (h22069 s) ⟨by decide, by decide⟩)

private theorem h22537 (s : Reads G) : Core.Red G.1 G.2 e9294 e9319 :=
  baseFull (.red_app e9293 e9318 e2213 (h22536 s) ⟨by decide, by decide⟩)

private theorem h22538 (s : Reads G) : Core.Red G.1 G.2 e9318 e9320 :=
  baseFull (.red_app e9177 e9184 e8935 (h22080 s) ⟨by decide, by decide⟩)

private theorem h22544 (s : Reads G) : Core.Red G.1 G.2 e9320 e9322 :=
  baseFull (.red_beta e8895 e9183 e8935 e9322 (by exact plugCorrect [e8935] rfl e9183 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22545 (s : Reads G) : Core.Red G.1 G.2 e9318 e9322 :=
  baseFull (.red_trans e9318 e9320 e9322 (h22538 s) (h22544 s) ⟨by decide, by decide⟩)

private theorem h22546 (s : Reads G) : Core.Red G.1 G.2 e9319 e9323 :=
  baseFull (.red_app e9318 e9322 e2213 (h22545 s) ⟨by decide, by decide⟩)

private theorem h22552 (s : Reads G) : Core.Red G.1 G.2 e9323 e9326 :=
  baseFull (.red_beta e2210 e9321 e2213 e9326 (by exact plugCorrect [e2213] rfl e9321 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22553 (s : Reads G) : Core.Infer G.1 G.2 e1618 e9204 :=
  baseFull (.infer_const 397 1 0 [(Level.succ (Level.param 0))] e12 e9204 rfl s.c31 (by lv) ⟨by decide, by decide⟩)

private theorem h22554 (s : Reads G) : Core.Infer G.1 G.2 e1619 e9207 :=
  baseFull (.infer_app e1618 e0 e9204 e311 e9203 e9207 (h22553 s) (.inl rfl) (by exact plugCorrect [e0] rfl e9203 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22555 (s : Reads G) : Core.Infer G.1 G.2 e8935 e8895 :=
  baseFull (.infer_app e1619 e2210 e9207 e0 e9206 e8895 (h22554 s) (.inl rfl) (by exact plugCorrect [e2210] rfl e9206 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22568 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e8935 1 :=
  baseFull (.normal_shape e8935 1 (.inl rfl) (NatAddGo.shapeConst (IotaWitness.spine 397 [(Level.succ (Level.param 0))] [e0,e2210]) s.elim31 s.plain31))

private theorem h22569 (s : Reads G) : Core.DefEq G.1 G.2 e8935 e8880 true :=
  baseFull (.defeq_irrel e8935 e8880 e8895 e3 e8895 Level.zero true true (by decide) (by decide) (h22555 s) (h22129 s) (.inl rfl) rfl (h22151 s) (fun h => (h rfl).elim) (h22568 s) (h22156 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22570 (s : Reads G) : Core.Red G.1 G.2 e9326 e9327 := by
  let row : RecursorRows.Row := ⟨172,171,0,0,[(Level.param 0),(Level.succ (Level.param 0))],[(Level.succ (Level.param 0))],[e0,e2210,e8830,e2213],[e2210],[],e8935,
    e8880,[e0,e2210],[],e2293,e9195⟩
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota_k _ _ row
    (ty := e8895) (family := e8895) (c := 170) (is := [e2210])
  · exact ⟨s.kindEqRec,s.univEqRec.symm,(Spine.spine_app _ e8935 _ [e0,e2210,e8830,e2213,e2210] (Spine.spine_app _ e2210 _ [e0,e2210,e8830,e2213] (Spine.spine_app _ e2213 _ [e0,e2210,e8830] (Spine.spine_app _ e8830 _ [e0,e2210] (Spine.spine_app _ e2210 _ [e0] (Spine.spine_app _ e0 _ [] (Spine.spine_head e1534 (fun _ _ h => nomatch h)))))))),s.recDataEq⟩
  · exact ⟨s.kindEqCtor,s.privateEqRec,s.privateEqCtor,s.privateRhs⟩
  · exact (Spine.spine_app _ e2210 _ [e0] (Spine.spine_app _ e0 _ [] (Spine.spine_head e8852 (fun _ _ h => nomatch h))))
  · exact s.kEqRec
  · rfl
  · exact h22555 s
  · exact (.inl rfl)
  · exact (fun _ => h22569 s)
  · exact s.isEq
  · exact s.parentEq
  · exact (Spine.spine_app _ e2210 _ [e0,e2210] (Spine.spine_app _ e2210 _ [e0] (Spine.spine_app _ e0 _ [] (Spine.spine_head e1526 (fun _ _ h => nomatch h)))))
  · rfl
  · rfl
  · refine ⟨rfl,rfl,?_,s.eqItem,by lv,rfl⟩
    rw [s.univEqRec]
    decide
  · refine ⟨0,s.dataEq,e38,e32,s.eqRecType,?_,e3,(h22129 s),
      Level.zero,(.inl rfl),rfl⟩
    repeat' first | exact .pi_tail_nil _ | apply PiTail.pi_tail_step
  · exact ⟨rfl,rfl⟩

private theorem h22571 (s : Reads G) : Core.Red G.1 G.2 e9327 e9328 :=
  baseFull (.red_app e9198 e9215 e2213 (h22181 s) ⟨by decide, by decide⟩)

private theorem h22572 (s : Reads G) : Core.Red G.1 G.2 e9328 e2213 :=
  baseFull (.red_beta e8889 e1 e2213 e2213 (by exact plugCorrect [e2213] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22573 (s : Reads G) : Core.Red G.1 G.2 e9327 e2213 :=
  baseFull (.red_trans e9327 e9328 e2213 (h22571 s) (h22572 s) ⟨by decide, by decide⟩)

private theorem h22574 (s : Reads G) : Core.Red G.1 G.2 e9326 e2213 :=
  baseFull (.red_trans e9326 e9327 e2213 (h22570 s) (h22573 s) ⟨by decide, by decide⟩)

private theorem h22575 (s : Reads G) : Core.Red G.1 G.2 e9323 e2213 :=
  baseFull (.red_trans e9323 e9326 e2213 (h22552 s) (h22574 s) ⟨by decide, by decide⟩)

private theorem h22576 (s : Reads G) : Core.Red G.1 G.2 e9319 e2213 :=
  baseFull (.red_trans e9319 e9323 e2213 (h22546 s) (h22575 s) ⟨by decide, by decide⟩)

private theorem h22579 (s : Reads G) : Core.DefEq G.1 G.2 e9319 e2213 true :=
  baseFull (.defeq_red e9319 e2213 e2213 true true false (h22576 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e2213 [] (Spine.spine_head e2213 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22580 (s : Reads G) : Core.DefEq G.1 G.2 e9294 e2213 true :=
  baseFull (.defeq_red e9294 e9319 e2213 true true true (h22537 s) (fun _ => h22579 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22584 (s : Reads G) : Core.DefEq G.1 G.2 e9295 e2235 true :=
  baseFull (.defeq_app e2231 e9294 e2231 e2213 true true (fun h => (h rfl).elim) (fun _ => h22580 s) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.param 0)] [e2210,e9294]) s.elim0 s.plain0) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.param 0)] [e2210,e2213]) s.elim0 s.plain0) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22589 (s : Reads G) : Core.DefEq G.1 G.2 e9296 e8748 true :=
  baseFull (.defeq_app e9295 e2548 e2235 e2548 true true (fun _ => h22584 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.param 0)] [e2210,e9294,e2548]) s.elim0 s.plain0) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.param 0)] [e2210,e2213,e2548]) s.elim0 s.plain0) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22590 (s : Reads G) : Core.DefEq G.1 G.2 e9297 e8929 true :=
  baseFull (.defeq_pi e8928 e8928 e9296 e8748 e9296 e8748 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8930] rfl e9296 0 (by decide)) (by exact plugCorrect [e8930] rfl e8748 0 (by decide)) (fun _ => h22589 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22591 (s : Reads G) : Core.DefEq G.1 G.2 e9300 e8927 true :=
  baseFull (.defeq_pi e2210 e2210 e9299 e8926 e9297 e8929 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e2548] rfl e9299 0 (by decide)) (by exact plugCorrect [e2548] rfl e8926 0 (by decide)) (fun _ => h22590 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22592 (s : Reads G) : Core.DefEq G.1 G.2 e9306 e8923 true :=
  baseFull (.defeq_pi e2210 e2210 e9305 e8922 e9300 e8927 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e2213] rfl e9305 0 (by decide)) (by exact plugCorrect [e2213] rfl e8922 0 (by decide)) (fun _ => h22591 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22593 (s : Reads G) : Core.DefEq G.1 G.2 e9317 e1558 true :=
  baseFull (.defeq_pi e0 e0 e9316 e1557 e9306 e8923 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e2210] rfl e9316 0 (by decide)) (by exact plugCorrect [e2210] rfl e1557 0 (by decide)) (fun _ => h22592 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e1558
def declValue : Expr := e1626
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str .anonymous "eq_of_heq"),1,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 1; decide⟩ Level.zero
    ⟨_,h21532 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 1; decide⟩,_,h22513 s,.inr (relax (h22593 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 173 => (ConLeche.Name.str .anonymous "HEq")
  | 175 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HEq") "rec")
  | 968 => (ConLeche.Name.str .anonymous "cast")
  | 397 => (ConLeche.Name.str .anonymous "rfl")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 967).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 967)) := by decide

end VLean.TermAdmission.NatProofEqOfHeq

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatLeOfBleMatch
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


private abbrev e0 : Expr := (Expr.sort (Level.param 0))
private abbrev e1 : Expr := (Expr.bvar 0)
private abbrev e2 : Expr := (Expr.bvar 1)
private abbrev e3 : Expr := (Expr.sort Level.zero)
private abbrev e4 : Expr := (Expr.pi e2 e3)
private abbrev e5 : Expr := (Expr.pi e1 e4)
private abbrev e6 : Expr := (Expr.pi e0 e5)
private abbrev e7 : Expr := (Expr.const 170 [(Level.param 0)])
private abbrev e8 : Expr := (Expr.app e7 e2)
private abbrev e9 : Expr := (Expr.app e8 e1)
private abbrev e10 : Expr := (Expr.app e9 e1)
private abbrev e11 : Expr := (Expr.pi e1 e10)
private abbrev e12 : Expr := (Expr.pi e0 e11)
private abbrev e39 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e40 : Expr := (Expr.const 15 [])
private abbrev e51 : Expr := (Expr.const 0 [])
private abbrev e52 : Expr := (Expr.pi e51 e51)
private abbrev e53 : Expr := (Expr.pi e51 e0)
private abbrev e121 : Expr := (Expr.const 10 [(Level.param 0)])
private abbrev e15 : Expr := (Expr.bvar 2)
private abbrev e122 : Expr := (Expr.app e121 e15)
private abbrev e123 : Expr := (Expr.app e122 e1)
private abbrev e26 : Expr := (Expr.bvar 3)
private abbrev e31 : Expr := (Expr.app e26 e2)
private abbrev e124 : Expr := (Expr.pi e123 e31)
private abbrev e125 : Expr := (Expr.pi e51 e124)
private abbrev e112 : Expr := (Expr.const 7 [(Level.param 0),(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e126 : Expr := (Expr.app e15 e2)
private abbrev e127 : Expr := (Expr.app e112 e126)
private abbrev e128 : Expr := (Expr.app e122 e2)
private abbrev e129 : Expr := (Expr.app e127 e128)
private abbrev e130 : Expr := (Expr.pi e125 e129)
private abbrev e131 : Expr := (Expr.pi e51 e130)
private abbrev e132 : Expr := (Expr.pi e53 e131)
private abbrev e168 : Expr := (Expr.pi e125 e126)
private abbrev e169 : Expr := (Expr.pi e51 e168)
private abbrev e170 : Expr := (Expr.pi e53 e169)
private abbrev e54 : Expr := (Expr.const 1 [])
private abbrev e180 : Expr := (Expr.app e2 e54)
private abbrev e57 : Expr := (Expr.const 2 [])
private abbrev e181 : Expr := (Expr.app e57 e1)
private abbrev e182 : Expr := (Expr.app e26 e181)
private abbrev e183 : Expr := (Expr.pi e51 e182)
private abbrev e184 : Expr := (Expr.app e26 e15)
private abbrev e185 : Expr := (Expr.pi e183 e184)
private abbrev e186 : Expr := (Expr.pi e180 e185)
private abbrev e187 : Expr := (Expr.pi e51 e186)
private abbrev e188 : Expr := (Expr.pi e53 e187)
private abbrev e266 : Expr := (Expr.pi e51 e40)
private abbrev e302 : Expr := (Expr.pi e51 e266)
private abbrev e311 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e314 : Expr := (Expr.const 28 [(Level.param 0)])
private abbrev e338 : Expr := (Expr.app e314 e2)
private abbrev e339 : Expr := (Expr.app e338 e1)
private abbrev e340 : Expr := (Expr.pi e339 e15)
private abbrev e341 : Expr := (Expr.pi e51 e340)
private abbrev e342 : Expr := (Expr.pi e311 e341)
private abbrev e347 : Expr := (Expr.const 28 [Level.zero])
private abbrev e348 : Expr := (Expr.app e347 e51)
private abbrev e349 : Expr := (Expr.app e348 e1)
private abbrev e350 : Expr := (Expr.pi e51 e349)
private abbrev e41 : Expr := (Expr.pi e40 e0)
private abbrev e42 : Expr := (Expr.const 16 [])
private abbrev e563 : Expr := (Expr.app e2 e42)
private abbrev e44 : Expr := (Expr.const 17 [])
private abbrev e564 : Expr := (Expr.app e15 e44)
private abbrev e565 : Expr := (Expr.pi e564 e184)
private abbrev e566 : Expr := (Expr.pi e563 e565)
private abbrev e567 : Expr := (Expr.pi e40 e566)
private abbrev e568 : Expr := (Expr.pi e41 e567)
private abbrev e203 : Expr := (Expr.pi e51 e53)
private abbrev e204 : Expr := (Expr.app e26 e54)
private abbrev e795 : Expr := (Expr.app e204 e1)
private abbrev e796 : Expr := (Expr.pi e51 e795)
private abbrev e27 : Expr := (Expr.bvar 4)
private abbrev e797 : Expr := (Expr.app e27 e181)
private abbrev e798 : Expr := (Expr.app e797 e54)
private abbrev e799 : Expr := (Expr.pi e51 e798)
private abbrev e219 : Expr := (Expr.bvar 6)
private abbrev e58 : Expr := (Expr.app e57 e2)
private abbrev e800 : Expr := (Expr.app e219 e58)
private abbrev e801 : Expr := (Expr.app e800 e181)
private abbrev e802 : Expr := (Expr.pi e51 e801)
private abbrev e803 : Expr := (Expr.pi e51 e802)
private abbrev e210 : Expr := (Expr.bvar 5)
private abbrev e403 : Expr := (Expr.app e210 e27)
private abbrev e804 : Expr := (Expr.app e403 e26)
private abbrev e805 : Expr := (Expr.pi e803 e804)
private abbrev e806 : Expr := (Expr.pi e799 e805)
private abbrev e807 : Expr := (Expr.pi e796 e806)
private abbrev e808 : Expr := (Expr.pi e51 e807)
private abbrev e809 : Expr := (Expr.pi e51 e808)
private abbrev e810 : Expr := (Expr.pi e203 e809)
private abbrev e265 : Expr := (Expr.const 10 [(Level.succ Level.zero)])
private abbrev e267 : Expr := (Expr.lam e51 e266)
private abbrev e268 : Expr := (Expr.app e265 e267)
private abbrev e269 : Expr := (Expr.app e268 e1)
private abbrev e270 : Expr := (Expr.pi e269 e266)
private abbrev e271 : Expr := (Expr.pi e51 e270)
private abbrev e606 : Expr := (Expr.const 153 [])
private abbrev e880 : Expr := (Expr.pi e606 e2)
private abbrev e881 : Expr := (Expr.pi e0 e880)
private abbrev e13 : Expr := (Expr.sort (Level.param 1))
private abbrev e14 : Expr := (Expr.const 170 [(Level.param 1)])
private abbrev e16 : Expr := (Expr.app e14 e15)
private abbrev e17 : Expr := (Expr.app e16 e2)
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e19 : Expr := (Expr.pi e18 e0)
private abbrev e20 : Expr := (Expr.pi e2 e19)
private abbrev e888 : Expr := (Expr.app e14 e26)
private abbrev e889 : Expr := (Expr.app e888 e15)
private abbrev e890 : Expr := (Expr.app e889 e1)
private abbrev e816 : Expr := (Expr.app e15 e26)
private abbrev e22 : Expr := (Expr.const 171 [(Level.param 1)])
private abbrev e891 : Expr := (Expr.app e22 e27)
private abbrev e892 : Expr := (Expr.app e891 e26)
private abbrev e893 : Expr := (Expr.app e816 e892)
private abbrev e894 : Expr := (Expr.app e184 e2)
private abbrev e895 : Expr := (Expr.pi e893 e894)
private abbrev e896 : Expr := (Expr.pi e890 e895)
private abbrev e897 : Expr := (Expr.pi e15 e896)
private abbrev e898 : Expr := (Expr.pi e20 e897)
private abbrev e899 : Expr := (Expr.pi e1 e898)
private abbrev e900 : Expr := (Expr.pi e13 e899)
private abbrev e914 : Expr := (Expr.pi e1 e3)
private abbrev e915 : Expr := (Expr.pi e0 e914)
private abbrev e916 : Expr := (Expr.pi e1 e915)
private abbrev e917 : Expr := (Expr.pi e0 e916)
private abbrev e918 : Expr := (Expr.const 173 [(Level.param 0)])
private abbrev e919 : Expr := (Expr.app e918 e2)
private abbrev e920 : Expr := (Expr.app e919 e1)
private abbrev e921 : Expr := (Expr.app e920 e2)
private abbrev e922 : Expr := (Expr.app e921 e1)
private abbrev e923 : Expr := (Expr.pi e1 e922)
private abbrev e924 : Expr := (Expr.pi e0 e923)
private abbrev e1048 : Expr := (Expr.pi e1 e51)
private abbrev e1049 : Expr := (Expr.app e7 e26)
private abbrev e1050 : Expr := (Expr.app e1049 e2)
private abbrev e1051 : Expr := (Expr.app e1050 e1)
private abbrev e973 : Expr := (Expr.const 18 [(Level.succ Level.zero)])
private abbrev e974 : Expr := (Expr.lam e40 e3)
private abbrev e975 : Expr := (Expr.app e973 e974)
private abbrev e976 : Expr := (Expr.app e975 e606)
private abbrev e952 : Expr := (Expr.const 150 [])
private abbrev e977 : Expr := (Expr.app e976 e952)
private abbrev e363 : Expr := (Expr.const 26 [])
private abbrev e1052 : Expr := (Expr.app e363 e184)
private abbrev e1053 : Expr := (Expr.app e1052 e31)
private abbrev e1054 : Expr := (Expr.app e977 e1053)
private abbrev e1055 : Expr := (Expr.pi e1051 e1054)
private abbrev e1056 : Expr := (Expr.pi e15 e1055)
private abbrev e1057 : Expr := (Expr.pi e2 e1056)
private abbrev e1058 : Expr := (Expr.pi e1048 e1057)
private abbrev e1059 : Expr := (Expr.pi e0 e1058)
private abbrev e1088 : Expr := (Expr.pi e40 e51)
private abbrev e133 : Expr := (Expr.const 3 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e46 : Expr := (Expr.app e26 e1)
private abbrev e134 : Expr := (Expr.app e112 e46)
private abbrev e135 : Expr := (Expr.app e121 e26)
private abbrev e136 : Expr := (Expr.app e135 e1)
private abbrev e137 : Expr := (Expr.app e134 e136)
private abbrev e138 : Expr := (Expr.lam e51 e137)
private abbrev e139 : Expr := (Expr.app e133 e138)
private abbrev e140 : Expr := (Expr.const 8 [(Level.param 0),(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e141 : Expr := (Expr.app e15 e54)
private abbrev e142 : Expr := (Expr.app e140 e141)
private abbrev e110 : Expr := (Expr.const 4 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e143 : Expr := (Expr.app e142 e110)
private abbrev e55 : Expr := (Expr.app e1 e54)
private abbrev e144 : Expr := (Expr.const 5 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e145 : Expr := (Expr.app e55 e144)
private abbrev e146 : Expr := (Expr.app e143 e145)
private abbrev e147 : Expr := (Expr.app e146 e144)
private abbrev e148 : Expr := (Expr.app e139 e147)
private abbrev e149 : Expr := (Expr.app e27 e58)
private abbrev e150 : Expr := (Expr.app e140 e149)
private abbrev e151 : Expr := (Expr.app e27 e2)
private abbrev e152 : Expr := (Expr.app e112 e151)
private abbrev e153 : Expr := (Expr.app e121 e27)
private abbrev e154 : Expr := (Expr.app e153 e2)
private abbrev e155 : Expr := (Expr.app e152 e154)
private abbrev e156 : Expr := (Expr.app e150 e155)
private abbrev e157 : Expr := (Expr.app e15 e58)
private abbrev e158 : Expr := (Expr.app e157 e1)
private abbrev e159 : Expr := (Expr.app e156 e158)
private abbrev e160 : Expr := (Expr.app e159 e1)
private abbrev e161 : Expr := (Expr.lam e137 e160)
private abbrev e162 : Expr := (Expr.lam e51 e161)
private abbrev e163 : Expr := (Expr.app e148 e162)
private abbrev e164 : Expr := (Expr.app e163 e2)
private abbrev e165 : Expr := (Expr.lam e125 e164)
private abbrev e166 : Expr := (Expr.lam e51 e165)
private abbrev e167 : Expr := (Expr.lam e53 e166)
private abbrev e171 : Expr := (Expr.const 13 [(Level.param 0)])
private abbrev e172 : Expr := (Expr.app e171 e15)
private abbrev e173 : Expr := (Expr.app e172 e2)
private abbrev e174 : Expr := (Expr.app e173 e1)
private abbrev e175 : Expr := (Expr.proj 7 0 e174)
private abbrev e176 : Expr := (Expr.lam e125 e175)
private abbrev e177 : Expr := (Expr.lam e51 e176)
private abbrev e178 : Expr := (Expr.lam e53 e177)
private abbrev e189 : Expr := (Expr.const 3 [(Level.param 0)])
private abbrev e190 : Expr := (Expr.app e189 e26)
private abbrev e191 : Expr := (Expr.app e190 e2)
private abbrev e192 : Expr := (Expr.app e27 e1)
private abbrev e193 : Expr := (Expr.lam e192 e126)
private abbrev e194 : Expr := (Expr.lam e51 e193)
private abbrev e195 : Expr := (Expr.app e191 e194)
private abbrev e196 : Expr := (Expr.app e195 e15)
private abbrev e197 : Expr := (Expr.lam e183 e196)
private abbrev e198 : Expr := (Expr.lam e180 e197)
private abbrev e199 : Expr := (Expr.lam e51 e198)
private abbrev e200 : Expr := (Expr.lam e53 e199)
private abbrev e343 : Expr := (Expr.proj 28 0 e1)
private abbrev e344 : Expr := (Expr.lam e339 e343)
private abbrev e345 : Expr := (Expr.lam e51 e344)
private abbrev e346 : Expr := (Expr.lam e311 e345)
private abbrev e351 : Expr := (Expr.const 29 [Level.zero])
private abbrev e352 : Expr := (Expr.app e351 e51)
private abbrev e353 : Expr := (Expr.app e352 e1)
private abbrev e354 : Expr := (Expr.app e353 e1)
private abbrev e355 : Expr := (Expr.lam e51 e354)
private abbrev e569 : Expr := (Expr.const 18 [(Level.param 0)])
private abbrev e570 : Expr := (Expr.app e569 e26)
private abbrev e571 : Expr := (Expr.app e570 e2)
private abbrev e572 : Expr := (Expr.app e571 e1)
private abbrev e573 : Expr := (Expr.app e572 e15)
private abbrev e574 : Expr := (Expr.lam e564 e573)
private abbrev e575 : Expr := (Expr.lam e563 e574)
private abbrev e576 : Expr := (Expr.lam e40 e575)
private abbrev e577 : Expr := (Expr.lam e41 e576)
private abbrev e229 : Expr := (Expr.const 11 [(Level.param 0)])
private abbrev e811 : Expr := (Expr.app e219 e1)
private abbrev e812 : Expr := (Expr.app e811 e27)
private abbrev e813 : Expr := (Expr.lam e51 e812)
private abbrev e814 : Expr := (Expr.app e229 e813)
private abbrev e815 : Expr := (Expr.app e814 e27)
private abbrev e817 : Expr := (Expr.app e815 e816)
private abbrev e214 : Expr := (Expr.bvar 7)
private abbrev e215 : Expr := (Expr.app e214 e58)
private abbrev e818 : Expr := (Expr.app e215 e1)
private abbrev e819 : Expr := (Expr.lam e51 e818)
private abbrev e820 : Expr := (Expr.app e229 e819)
private abbrev e821 : Expr := (Expr.app e820 e27)
private abbrev e56 : Expr := (Expr.app e15 e1)
private abbrev e822 : Expr := (Expr.app e821 e56)
private abbrev e253 : Expr := (Expr.app e126 e1)
private abbrev e254 : Expr := (Expr.lam e51 e253)
private abbrev e823 : Expr := (Expr.app e822 e254)
private abbrev e824 : Expr := (Expr.lam e51 e823)
private abbrev e825 : Expr := (Expr.app e817 e824)
private abbrev e826 : Expr := (Expr.lam e803 e825)
private abbrev e827 : Expr := (Expr.lam e799 e826)
private abbrev e828 : Expr := (Expr.lam e796 e827)
private abbrev e829 : Expr := (Expr.lam e51 e828)
private abbrev e830 : Expr := (Expr.lam e51 e829)
private abbrev e831 : Expr := (Expr.lam e203 e830)
private abbrev e832 : Expr := (Expr.const 19 [(Level.succ Level.zero)])
private abbrev e273 : Expr := (Expr.app e268 e2)
private abbrev e274 : Expr := (Expr.pi e273 e40)
private abbrev e275 : Expr := (Expr.lam e51 e274)
private abbrev e276 : Expr := (Expr.lam e51 e275)
private abbrev e833 : Expr := (Expr.app e832 e276)
private abbrev e834 : Expr := (Expr.app e833 e15)
private abbrev e835 : Expr := (Expr.app e834 e1)
private abbrev e280 : Expr := (Expr.app e268 e54)
private abbrev e281 : Expr := (Expr.lam e280 e44)
private abbrev e836 : Expr := (Expr.lam e51 e281)
private abbrev e837 : Expr := (Expr.app e835 e836)
private abbrev e287 : Expr := (Expr.app e268 e181)
private abbrev e288 : Expr := (Expr.lam e287 e42)
private abbrev e289 : Expr := (Expr.lam e51 e288)
private abbrev e838 : Expr := (Expr.app e837 e289)
private abbrev e291 : Expr := (Expr.app e268 e58)
private abbrev e292 : Expr := (Expr.proj 7 0 e1)
private abbrev e293 : Expr := (Expr.app e292 e2)
private abbrev e294 : Expr := (Expr.lam e291 e293)
private abbrev e295 : Expr := (Expr.lam e51 e294)
private abbrev e296 : Expr := (Expr.lam e51 e295)
private abbrev e839 : Expr := (Expr.app e838 e296)
private abbrev e840 : Expr := (Expr.app e839 e2)
private abbrev e841 : Expr := (Expr.lam e51 e840)
private abbrev e842 : Expr := (Expr.lam e269 e841)
private abbrev e843 : Expr := (Expr.lam e51 e842)
private abbrev e303 : Expr := (Expr.const 14 [(Level.succ Level.zero)])
private abbrev e304 : Expr := (Expr.app e303 e267)
private abbrev e305 : Expr := (Expr.app e304 e2)
private abbrev e844 : Expr := (Expr.const 20 [])
private abbrev e845 : Expr := (Expr.app e305 e844)
private abbrev e846 : Expr := (Expr.app e845 e1)
private abbrev e847 : Expr := (Expr.lam e51 e846)
private abbrev e848 : Expr := (Expr.lam e51 e847)
private abbrev e1089 : Expr := (Expr.const 157 [(Level.succ Level.zero)])
private abbrev e1090 : Expr := (Expr.lam e40 e51)
private abbrev e1091 : Expr := (Expr.app e1089 e1090)
private abbrev e1092 : Expr := (Expr.app e1091 e1)
private abbrev e386 : Expr := (Expr.natLit 0)
private abbrev e1093 : Expr := (Expr.app e1092 e386)
private abbrev e1094 : Expr := (Expr.natLit 1)
private abbrev e1095 : Expr := (Expr.app e1093 e1094)
private abbrev e1096 : Expr := (Expr.lam e40 e1095)
private abbrev e2434 : Expr := (Expr.fvar 1 e51)
private abbrev e2436 : Expr := (Expr.app e57 e2434)
private abbrev e2818 : Expr := (Expr.fvar 3 e51)
private abbrev e3013 : Expr := (Expr.fvar 2 e51)
private abbrev e3028 : Expr := (Expr.app e57 e3013)
private abbrev e3141 : Expr := (Expr.fvar 7 e51)
private abbrev e3142 : Expr := (Expr.app e57 e3141)
private abbrev e2423 : Expr := (Expr.fvar 0 e51)
private abbrev e3555 : Expr := (Expr.pi e39 e5)
private abbrev e361 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e849 : Expr := (Expr.pi e40 e3)
private abbrev e3556 : Expr := (Expr.pi e40 e849)
private abbrev e362 : Expr := (Expr.app e361 e40)
private abbrev e3557 : Expr := (Expr.app e347 e2)
private abbrev e3558 : Expr := (Expr.app e3557 e1)
private abbrev e3559 : Expr := (Expr.pi e3558 e15)
private abbrev e3560 : Expr := (Expr.pi e51 e3559)
private abbrev e3561 : Expr := (Expr.pi e39 e3560)
private abbrev e364 : Expr := (Expr.const 31 [Level.zero])
private abbrev e3562 : Expr := (Expr.pi e349 e51)
private abbrev e3563 : Expr := (Expr.pi e51 e3562)
private abbrev e365 : Expr := (Expr.app e364 e51)
private abbrev e368 : Expr := (Expr.const 32 [])
private abbrev e3574 : Expr := (Expr.lam e3558 e343)
private abbrev e3575 : Expr := (Expr.lam e51 e3574)
private abbrev e3576 : Expr := (Expr.lam e39 e3575)
private abbrev e3577 : Expr := (Expr.app e3576 e51)
private abbrev e3580 : Expr := (Expr.lam e349 e343)
private abbrev e3581 : Expr := (Expr.lam e51 e3580)
private abbrev e3621 : Expr := (Expr.app e348 e386)
private abbrev e3622 : Expr := (Expr.pi e3621 e51)
private abbrev e387 : Expr := (Expr.app e365 e386)
private abbrev e388 : Expr := (Expr.app e368 e386)
private abbrev e389 : Expr := (Expr.app e387 e388)
private abbrev e3676 : Expr := (Expr.app e3577 e386)
private abbrev e3677 : Expr := (Expr.app e3676 e388)
private abbrev e3678 : Expr := (Expr.app e3581 e386)
private abbrev e3679 : Expr := (Expr.lam e3621 e343)
private abbrev e3680 : Expr := (Expr.app e3679 e388)
private abbrev e3681 : Expr := (Expr.proj 28 0 e388)
private abbrev e3682 : Expr := (Expr.app e355 e386)
private abbrev e3683 : Expr := (Expr.app e352 e386)
private abbrev e3684 : Expr := (Expr.app e3683 e386)
private abbrev e4396 : Expr := (Expr.pi e40 e39)
private abbrev e4397 : Expr := (Expr.app e973 e26)
private abbrev e4398 : Expr := (Expr.app e4397 e2)
private abbrev e4399 : Expr := (Expr.app e4398 e1)
private abbrev e4400 : Expr := (Expr.app e4399 e15)
private abbrev e4401 : Expr := (Expr.lam e564 e4400)
private abbrev e4402 : Expr := (Expr.lam e563 e4401)
private abbrev e4403 : Expr := (Expr.lam e40 e4402)
private abbrev e4404 : Expr := (Expr.lam e4396 e4403)
private abbrev e5114 : Expr := (Expr.fvar 6 e51)
private abbrev e5115 : Expr := (Expr.app e57 e5114)
private abbrev e3566 : Expr := (Expr.app e361 e2)
private abbrev e3567 : Expr := (Expr.app e3566 e1)
private abbrev e3568 : Expr := (Expr.app e3567 e1)
private abbrev e3569 : Expr := (Expr.pi e1 e3568)
private abbrev e3570 : Expr := (Expr.pi e39 e3569)
private abbrev e872 : Expr := (Expr.const 171 [(Level.succ Level.zero)])
private abbrev e850 : Expr := (Expr.app e362 e1)
private abbrev e3571 : Expr := (Expr.app e850 e1)
private abbrev e3572 : Expr := (Expr.pi e40 e3571)
private abbrev e873 : Expr := (Expr.app e872 e40)
private abbrev e718 : Expr := (Expr.pi e51 e3)
private abbrev e5632 : Expr := (Expr.pi e718 e187)
private abbrev e963 : Expr := (Expr.const 11 [Level.zero])
private abbrev e3208 : Expr := (Expr.pi e51 e39)
private abbrev e3389 : Expr := (Expr.app e265 e15)
private abbrev e3390 : Expr := (Expr.app e3389 e1)
private abbrev e3391 : Expr := (Expr.pi e3390 e31)
private abbrev e3392 : Expr := (Expr.pi e51 e3391)
private abbrev e5768 : Expr := (Expr.const 13 [(Level.succ Level.zero)])
private abbrev e5769 : Expr := (Expr.app e5768 e15)
private abbrev e5770 : Expr := (Expr.app e5769 e2)
private abbrev e5771 : Expr := (Expr.app e5770 e1)
private abbrev e5772 : Expr := (Expr.proj 7 0 e5771)
private abbrev e5773 : Expr := (Expr.lam e3392 e5772)
private abbrev e5774 : Expr := (Expr.lam e51 e5773)
private abbrev e5775 : Expr := (Expr.lam e3208 e5774)
private abbrev e5776 : Expr := (Expr.app e5775 e267)
private abbrev e3305 : Expr := (Expr.app e267 e2)
private abbrev e3396 : Expr := (Expr.pi e269 e3305)
private abbrev e3397 : Expr := (Expr.pi e51 e3396)
private abbrev e5780 : Expr := (Expr.app e5768 e267)
private abbrev e5781 : Expr := (Expr.app e5780 e2)
private abbrev e5782 : Expr := (Expr.app e5781 e1)
private abbrev e5783 : Expr := (Expr.proj 7 0 e5782)
private abbrev e5784 : Expr := (Expr.lam e3397 e5783)
private abbrev e5785 : Expr := (Expr.lam e51 e5784)
private abbrev e5815 : Expr := (Expr.const 3 [(Level.succ Level.zero)])
private abbrev e3294 : Expr := (Expr.const 7 [(Level.succ Level.zero),(Level.succ Level.zero)])
private abbrev e5816 : Expr := (Expr.app e3294 e46)
private abbrev e5817 : Expr := (Expr.app e265 e26)
private abbrev e5818 : Expr := (Expr.app e5817 e1)
private abbrev e5819 : Expr := (Expr.app e5816 e5818)
private abbrev e5820 : Expr := (Expr.lam e51 e5819)
private abbrev e5821 : Expr := (Expr.app e5815 e5820)
private abbrev e5822 : Expr := (Expr.const 8 [(Level.succ Level.zero),(Level.succ Level.zero)])
private abbrev e5823 : Expr := (Expr.app e5822 e141)
private abbrev e179 : Expr := (Expr.const 4 [(Level.succ Level.zero)])
private abbrev e5824 : Expr := (Expr.app e5823 e179)
private abbrev e202 : Expr := (Expr.const 5 [(Level.succ Level.zero)])
private abbrev e5825 : Expr := (Expr.app e55 e202)
private abbrev e5826 : Expr := (Expr.app e5824 e5825)
private abbrev e5827 : Expr := (Expr.app e5826 e202)
private abbrev e5828 : Expr := (Expr.app e5821 e5827)
private abbrev e5829 : Expr := (Expr.app e5822 e149)
private abbrev e5830 : Expr := (Expr.app e3294 e151)
private abbrev e5831 : Expr := (Expr.app e265 e27)
private abbrev e5832 : Expr := (Expr.app e5831 e2)
private abbrev e5833 : Expr := (Expr.app e5830 e5832)
private abbrev e5834 : Expr := (Expr.app e5829 e5833)
private abbrev e5835 : Expr := (Expr.app e5834 e158)
private abbrev e5836 : Expr := (Expr.app e5835 e1)
private abbrev e5837 : Expr := (Expr.lam e5819 e5836)
private abbrev e5838 : Expr := (Expr.lam e51 e5837)
private abbrev e5839 : Expr := (Expr.app e5828 e5838)
private abbrev e5840 : Expr := (Expr.app e5839 e2)
private abbrev e5841 : Expr := (Expr.lam e3392 e5840)
private abbrev e5842 : Expr := (Expr.lam e51 e5841)
private abbrev e5843 : Expr := (Expr.lam e3208 e5842)
private abbrev e5844 : Expr := (Expr.app e5843 e267)
private abbrev e5847 : Expr := (Expr.app e267 e1)
private abbrev e5848 : Expr := (Expr.app e3294 e5847)
private abbrev e5849 : Expr := (Expr.app e5848 e269)
private abbrev e5850 : Expr := (Expr.lam e51 e5849)
private abbrev e5851 : Expr := (Expr.app e5815 e5850)
private abbrev e5852 : Expr := (Expr.app e267 e54)
private abbrev e5853 : Expr := (Expr.app e5822 e5852)
private abbrev e5854 : Expr := (Expr.app e5853 e179)
private abbrev e5855 : Expr := (Expr.app e5854 e5825)
private abbrev e5856 : Expr := (Expr.app e5855 e202)
private abbrev e5857 : Expr := (Expr.app e5851 e5856)
private abbrev e5858 : Expr := (Expr.app e267 e58)
private abbrev e5859 : Expr := (Expr.app e5822 e5858)
private abbrev e3306 : Expr := (Expr.app e3294 e3305)
private abbrev e5860 : Expr := (Expr.app e3306 e273)
private abbrev e5861 : Expr := (Expr.app e5859 e5860)
private abbrev e5862 : Expr := (Expr.app e5861 e158)
private abbrev e5863 : Expr := (Expr.app e5862 e1)
private abbrev e5864 : Expr := (Expr.lam e5849 e5863)
private abbrev e5865 : Expr := (Expr.lam e51 e5864)
private abbrev e5866 : Expr := (Expr.app e5857 e5865)
private abbrev e5867 : Expr := (Expr.app e5866 e2)
private abbrev e5868 : Expr := (Expr.lam e3397 e5867)
private abbrev e5869 : Expr := (Expr.lam e51 e5868)
private abbrev e5900 : Expr := (Expr.app e5850 e54)
private abbrev e5901 : Expr := (Expr.app e5850 e1)
private abbrev e5902 : Expr := (Expr.app e5850 e58)
private abbrev e5903 : Expr := (Expr.pi e5901 e5902)
private abbrev e5904 : Expr := (Expr.pi e51 e5903)
private abbrev e429 : Expr := (Expr.app e2 e1)
private abbrev e5905 : Expr := (Expr.app e5851 e15)
private abbrev e5906 : Expr := (Expr.app e5905 e2)
private abbrev e5907 : Expr := (Expr.app e5906 e1)
private abbrev e5908 : Expr := (Expr.app e429 e5907)
private abbrev e5909 : Expr := (Expr.lam e51 e5908)
private abbrev e5910 : Expr := (Expr.lam e5904 e5909)
private abbrev e5911 : Expr := (Expr.lam e5900 e5910)
private abbrev e59 : Expr := (Expr.app e26 e58)
private abbrev e60 : Expr := (Expr.pi e56 e59)
private abbrev e61 : Expr := (Expr.pi e51 e60)
private abbrev e5887 : Expr := (Expr.app e5815 e26)
private abbrev e5888 : Expr := (Expr.app e5887 e15)
private abbrev e5889 : Expr := (Expr.app e5888 e2)
private abbrev e5890 : Expr := (Expr.app e5889 e1)
private abbrev e5891 : Expr := (Expr.app e429 e5890)
private abbrev e5892 : Expr := (Expr.lam e51 e5891)
private abbrev e5893 : Expr := (Expr.lam e61 e5892)
private abbrev e5894 : Expr := (Expr.lam e55 e5893)
private abbrev e5895 : Expr := (Expr.lam e3208 e5894)
private abbrev e5896 : Expr := (Expr.app e5895 e5850)
private abbrev e6076 : Expr := (Expr.app e5887 e2)
private abbrev e6077 : Expr := (Expr.app e6076 e194)
private abbrev e6078 : Expr := (Expr.app e6077 e15)
private abbrev e6079 : Expr := (Expr.lam e183 e6078)
private abbrev e6080 : Expr := (Expr.lam e180 e6079)
private abbrev e6081 : Expr := (Expr.lam e51 e6080)
private abbrev e6082 : Expr := (Expr.lam e3208 e6081)
private abbrev e5963 : Expr := (Expr.const 11 [(Level.succ Level.zero)])
private abbrev e1097 : Expr := (Expr.const 21 [])
private abbrev e6694 : Expr := (Expr.app e1097 e2423)
private abbrev e6700 : Expr := (Expr.app e6694 e2434)
private abbrev e6701 : Expr := (Expr.app e362 e6700)
private abbrev e6702 : Expr := (Expr.app e6701 e44)
private abbrev e6703 : Expr := (Expr.pi e6702 e3)
private abbrev e6704 : Expr := (Expr.fvar 2 e6702)
private abbrev e6695 : Expr := (Expr.app e6694 e1)
private abbrev e6696 : Expr := (Expr.app e362 e6695)
private abbrev e6697 : Expr := (Expr.app e6696 e44)
private abbrev e6698 : Expr := (Expr.pi e6697 e3)
private abbrev e6699 : Expr := (Expr.pi e51 e6698)
private abbrev e1098 : Expr := (Expr.app e1097 e2)
private abbrev e1099 : Expr := (Expr.app e1098 e1)
private abbrev e1100 : Expr := (Expr.app e362 e1099)
private abbrev e1101 : Expr := (Expr.app e1100 e44)
private abbrev e1102 : Expr := (Expr.pi e1101 e3)
private abbrev e1103 : Expr := (Expr.pi e51 e1102)
private abbrev e1104 : Expr := (Expr.pi e51 e1103)
private abbrev e6725 : Expr := (Expr.app e1097 e2434)
private abbrev e6736 : Expr := (Expr.app e6725 e3013)
private abbrev e6737 : Expr := (Expr.app e362 e6736)
private abbrev e6738 : Expr := (Expr.app e6737 e44)
private abbrev e1105 : Expr := (Expr.app e1097 e389)
private abbrev e6748 : Expr := (Expr.app e1105 e2434)
private abbrev e6749 : Expr := (Expr.app e362 e6748)
private abbrev e6750 : Expr := (Expr.app e6749 e44)
private abbrev e6705 : Expr := (Expr.fvar 0 e1104)
private abbrev e1106 : Expr := (Expr.app e1105 e1)
private abbrev e1107 : Expr := (Expr.app e362 e1106)
private abbrev e1108 : Expr := (Expr.app e1107 e44)
private abbrev e6756 : Expr := (Expr.pi e1108 e3)
private abbrev e6757 : Expr := (Expr.pi e51 e6756)
private abbrev e6706 : Expr := (Expr.app e6705 e389)
private abbrev e6758 : Expr := (Expr.pi e6750 e3)
private abbrev e6751 : Expr := (Expr.app e6706 e2434)
private abbrev e6754 : Expr := (Expr.fvar 2 e6750)
private abbrev e6755 : Expr := (Expr.app e6751 e6754)
private abbrev e6752 : Expr := (Expr.app e6751 e1)
private abbrev e6753 : Expr := (Expr.pi e6750 e6752)
private abbrev e6707 : Expr := (Expr.app e6706 e2)
private abbrev e6708 : Expr := (Expr.app e6707 e1)
private abbrev e6709 : Expr := (Expr.pi e1108 e6708)
private abbrev e6710 : Expr := (Expr.pi e51 e6709)
private abbrev e6760 : Expr := (Expr.app e1097 e2436)
private abbrev e6769 : Expr := (Expr.app e6760 e3028)
private abbrev e6770 : Expr := (Expr.app e362 e6769)
private abbrev e6771 : Expr := (Expr.app e6770 e44)
private abbrev e6777 : Expr := (Expr.app e6760 e1)
private abbrev e6778 : Expr := (Expr.app e362 e6777)
private abbrev e6779 : Expr := (Expr.app e6778 e44)
private abbrev e6780 : Expr := (Expr.pi e6779 e3)
private abbrev e6781 : Expr := (Expr.pi e51 e6780)
private abbrev e6764 : Expr := (Expr.app e6705 e2436)
private abbrev e6782 : Expr := (Expr.pi e6771 e3)
private abbrev e6772 : Expr := (Expr.app e6764 e3028)
private abbrev e6775 : Expr := (Expr.fvar 3 e6771)
private abbrev e6776 : Expr := (Expr.app e6772 e6775)
private abbrev e6773 : Expr := (Expr.app e6772 e1)
private abbrev e6774 : Expr := (Expr.pi e6771 e6773)
private abbrev e6761 : Expr := (Expr.app e6760 e181)
private abbrev e6762 : Expr := (Expr.app e362 e6761)
private abbrev e6763 : Expr := (Expr.app e6762 e44)
private abbrev e6765 : Expr := (Expr.app e6764 e58)
private abbrev e6766 : Expr := (Expr.app e6765 e1)
private abbrev e6767 : Expr := (Expr.pi e6763 e6766)
private abbrev e6768 : Expr := (Expr.pi e51 e6767)
private abbrev e1114 : Expr := (Expr.app e1097 e58)
private abbrev e1115 : Expr := (Expr.app e1114 e181)
private abbrev e1116 : Expr := (Expr.app e362 e1115)
private abbrev e1117 : Expr := (Expr.app e1116 e44)
private abbrev e738 : Expr := (Expr.app e57 e15)
private abbrev e6711 : Expr := (Expr.app e6705 e738)
private abbrev e6712 : Expr := (Expr.app e6711 e58)
private abbrev e6713 : Expr := (Expr.app e6712 e1)
private abbrev e6714 : Expr := (Expr.pi e1117 e6713)
private abbrev e6715 : Expr := (Expr.pi e51 e6714)
private abbrev e6716 : Expr := (Expr.pi e51 e6715)
private abbrev e6726 : Expr := (Expr.app e6725 e1)
private abbrev e6727 : Expr := (Expr.app e362 e6726)
private abbrev e6728 : Expr := (Expr.app e6727 e44)
private abbrev e6784 : Expr := (Expr.pi e6728 e3)
private abbrev e6785 : Expr := (Expr.pi e51 e6784)
private abbrev e6729 : Expr := (Expr.app e6705 e2434)
private abbrev e6786 : Expr := (Expr.pi e6738 e3)
private abbrev e6739 : Expr := (Expr.app e6729 e3013)
private abbrev e6744 : Expr := (Expr.fvar 3 e6738)
private abbrev e6745 : Expr := (Expr.app e6739 e6744)
private abbrev e6746 : Expr := (Expr.pi e6716 e6745)
private abbrev e6783 : Expr := (Expr.fvar 4 e6716)
private abbrev e6747 : Expr := (Expr.pi e6710 e6746)
private abbrev e6759 : Expr := (Expr.fvar 4 e6710)
private abbrev e6740 : Expr := (Expr.app e6739 e15)
private abbrev e6741 : Expr := (Expr.pi e6716 e6740)
private abbrev e6742 : Expr := (Expr.pi e6710 e6741)
private abbrev e6743 : Expr := (Expr.pi e6738 e6742)
private abbrev e6730 : Expr := (Expr.app e6729 e26)
private abbrev e6731 : Expr := (Expr.app e6730 e15)
private abbrev e6732 : Expr := (Expr.pi e6716 e6731)
private abbrev e6733 : Expr := (Expr.pi e6710 e6732)
private abbrev e6734 : Expr := (Expr.pi e6728 e6733)
private abbrev e6735 : Expr := (Expr.pi e51 e6734)
private abbrev e6717 : Expr := (Expr.app e6705 e27)
private abbrev e6718 : Expr := (Expr.app e6717 e26)
private abbrev e6719 : Expr := (Expr.app e6718 e15)
private abbrev e6720 : Expr := (Expr.pi e6716 e6719)
private abbrev e6721 : Expr := (Expr.pi e6710 e6720)
private abbrev e6722 : Expr := (Expr.pi e1101 e6721)
private abbrev e6723 : Expr := (Expr.pi e51 e6722)
private abbrev e6724 : Expr := (Expr.pi e51 e6723)
private abbrev e1109 : Expr := (Expr.app e210 e389)
private abbrev e1110 : Expr := (Expr.app e1109 e2)
private abbrev e1111 : Expr := (Expr.app e1110 e1)
private abbrev e1112 : Expr := (Expr.pi e1108 e1111)
private abbrev e1113 : Expr := (Expr.pi e51 e1112)
private abbrev e1118 : Expr := (Expr.app e214 e738)
private abbrev e1119 : Expr := (Expr.app e1118 e58)
private abbrev e1120 : Expr := (Expr.app e1119 e1)
private abbrev e1121 : Expr := (Expr.pi e1117 e1120)
private abbrev e1122 : Expr := (Expr.pi e51 e1121)
private abbrev e1123 : Expr := (Expr.pi e51 e1122)
private abbrev e1124 : Expr := (Expr.app e804 e15)
private abbrev e1125 : Expr := (Expr.pi e1123 e1124)
private abbrev e1126 : Expr := (Expr.pi e1113 e1125)
private abbrev e1127 : Expr := (Expr.pi e1101 e1126)
private abbrev e1128 : Expr := (Expr.pi e51 e1127)
private abbrev e1129 : Expr := (Expr.pi e51 e1128)
private abbrev e1130 : Expr := (Expr.pi e1104 e1129)
private abbrev e6878 : Expr := (Expr.app e1097 e2818)
private abbrev e6879 : Expr := (Expr.app e6878 e3013)
private abbrev e6880 : Expr := (Expr.app e362 e6879)
private abbrev e6881 : Expr := (Expr.app e6880 e44)
private abbrev e6888 : Expr := (Expr.app e6878 e1)
private abbrev e6889 : Expr := (Expr.app e362 e6888)
private abbrev e6890 : Expr := (Expr.app e6889 e44)
private abbrev e6891 : Expr := (Expr.pi e6890 e3)
private abbrev e6892 : Expr := (Expr.pi e51 e6891)
private abbrev e6882 : Expr := (Expr.app e6705 e2818)
private abbrev e6893 : Expr := (Expr.pi e6881 e3)
private abbrev e6883 : Expr := (Expr.app e6882 e3013)
private abbrev e6886 : Expr := (Expr.fvar 4 e6881)
private abbrev e6887 : Expr := (Expr.app e6883 e6886)
private abbrev e6884 : Expr := (Expr.app e6883 e1)
private abbrev e6885 : Expr := (Expr.pi e6881 e6884)
private abbrev e1131 : Expr := (Expr.app e1097 e1)
private abbrev e6827 : Expr := (Expr.app e1131 e3013)
private abbrev e6828 : Expr := (Expr.app e362 e6827)
private abbrev e6829 : Expr := (Expr.app e6828 e44)
private abbrev e6787 : Expr := (Expr.app e6705 e2)
private abbrev e6830 : Expr := (Expr.app e6787 e3013)
private abbrev e6831 : Expr := (Expr.app e6830 e1)
private abbrev e6832 : Expr := (Expr.pi e6829 e6831)
private abbrev e6833 : Expr := (Expr.lam e51 e6832)
private abbrev e6894 : Expr := (Expr.app e6833 e54)
private abbrev e6895 : Expr := (Expr.app e6833 e181)
private abbrev e6896 : Expr := (Expr.pi e51 e6895)
private abbrev e6897 : Expr := (Expr.app e6833 e15)
private abbrev e6898 : Expr := (Expr.pi e6896 e6897)
private abbrev e6899 : Expr := (Expr.pi e6894 e6898)
private abbrev e6900 : Expr := (Expr.pi e51 e6899)
private abbrev e6834 : Expr := (Expr.app e963 e6833)
private abbrev e6901 : Expr := (Expr.app e6833 e2434)
private abbrev e6902 : Expr := (Expr.pi e6896 e6901)
private abbrev e6903 : Expr := (Expr.pi e6894 e6902)
private abbrev e6835 : Expr := (Expr.app e6834 e2434)
private abbrev e1142 : Expr := (Expr.app e1097 e54)
private abbrev e6836 : Expr := (Expr.app e1142 e3013)
private abbrev e6837 : Expr := (Expr.app e362 e6836)
private abbrev e6838 : Expr := (Expr.app e6837 e44)
private abbrev e6906 : Expr := (Expr.app e1105 e3013)
private abbrev e6907 : Expr := (Expr.app e362 e6906)
private abbrev e6908 : Expr := (Expr.app e6907 e44)
private abbrev e6909 : Expr := (Expr.app e6706 e3013)
private abbrev e6910 : Expr := (Expr.app e6909 e1)
private abbrev e6911 : Expr := (Expr.pi e6908 e6910)
private abbrev e6859 : Expr := (Expr.app e6759 e3013)
private abbrev e6904 : Expr := (Expr.fvar 5 e6838)
private abbrev e6912 : Expr := (Expr.app e6909 e6904)
private abbrev e6905 : Expr := (Expr.app e6859 e6904)
private abbrev e6913 : Expr := (Expr.pi e6838 e6910)
private abbrev e6860 : Expr := (Expr.app e6859 e1)
private abbrev e6861 : Expr := (Expr.lam e6838 e6860)
private abbrev e6914 : Expr := (Expr.app e6705 e54)
private abbrev e6915 : Expr := (Expr.app e6914 e3013)
private abbrev e6916 : Expr := (Expr.app e6915 e1)
private abbrev e6917 : Expr := (Expr.pi e6838 e6916)
private abbrev e6918 : Expr := (Expr.fvar 3 e6838)
private abbrev e6920 : Expr := (Expr.app e6909 e6918)
private abbrev e6919 : Expr := (Expr.app e6915 e6918)
private abbrev e6862 : Expr := (Expr.app e6835 e6861)
private abbrev e6921 : Expr := (Expr.app e1097 e5115)
private abbrev e6922 : Expr := (Expr.app e6921 e3013)
private abbrev e6923 : Expr := (Expr.app e362 e6922)
private abbrev e6924 : Expr := (Expr.app e6923 e44)
private abbrev e6986 : Expr := (Expr.app e6921 e3141)
private abbrev e6987 : Expr := (Expr.app e362 e6986)
private abbrev e6988 : Expr := (Expr.app e6987 e44)
private abbrev e6925 : Expr := (Expr.app e6921 e1)
private abbrev e6926 : Expr := (Expr.app e362 e6925)
private abbrev e6927 : Expr := (Expr.app e6926 e44)
private abbrev e6994 : Expr := (Expr.pi e6927 e3)
private abbrev e6995 : Expr := (Expr.pi e51 e6994)
private abbrev e6928 : Expr := (Expr.app e6705 e5115)
private abbrev e6996 : Expr := (Expr.pi e6988 e3)
private abbrev e6989 : Expr := (Expr.app e6928 e3141)
private abbrev e6992 : Expr := (Expr.fvar 8 e6988)
private abbrev e6993 : Expr := (Expr.app e6989 e6992)
private abbrev e6990 : Expr := (Expr.app e6989 e1)
private abbrev e6991 : Expr := (Expr.pi e6988 e6990)
private abbrev e6929 : Expr := (Expr.app e6928 e2)
private abbrev e6930 : Expr := (Expr.app e6929 e1)
private abbrev e6931 : Expr := (Expr.pi e6927 e6930)
private abbrev e6932 : Expr := (Expr.lam e51 e6931)
private abbrev e6997 : Expr := (Expr.app e6932 e54)
private abbrev e6998 : Expr := (Expr.app e6932 e181)
private abbrev e6999 : Expr := (Expr.pi e51 e6998)
private abbrev e7000 : Expr := (Expr.app e6932 e15)
private abbrev e7001 : Expr := (Expr.pi e6999 e7000)
private abbrev e7002 : Expr := (Expr.pi e6997 e7001)
private abbrev e7003 : Expr := (Expr.pi e51 e7002)
private abbrev e6933 : Expr := (Expr.app e963 e6932)
private abbrev e7004 : Expr := (Expr.app e6932 e3013)
private abbrev e7005 : Expr := (Expr.pi e6999 e7004)
private abbrev e7006 : Expr := (Expr.pi e6997 e7005)
private abbrev e6934 : Expr := (Expr.app e6933 e3013)
private abbrev e6935 : Expr := (Expr.app e6921 e54)
private abbrev e6936 : Expr := (Expr.app e362 e6935)
private abbrev e6937 : Expr := (Expr.app e6936 e44)
private abbrev e7031 : Expr := (Expr.pi e3 e880)
private abbrev e1170 : Expr := (Expr.const 156 [Level.zero])
private abbrev e7032 : Expr := (Expr.pi e6937 e3)
private abbrev e6938 : Expr := (Expr.app e6928 e54)
private abbrev e7007 : Expr := (Expr.fvar 7 e6937)
private abbrev e7008 : Expr := (Expr.app e6938 e7007)
private abbrev e7033 : Expr := (Expr.pi e606 e7008)
private abbrev e7009 : Expr := (Expr.app e1170 e7008)
private abbrev e6527 : Expr := (Expr.app e361 e15)
private abbrev e6528 : Expr := (Expr.app e6527 e2)
private abbrev e6529 : Expr := (Expr.app e6528 e1)
private abbrev e6530 : Expr := (Expr.pi e6529 e3)
private abbrev e6531 : Expr := (Expr.pi e2 e6530)
private abbrev e7034 : Expr := (Expr.app e361 e26)
private abbrev e7035 : Expr := (Expr.app e7034 e15)
private abbrev e7036 : Expr := (Expr.app e7035 e1)
private abbrev e7037 : Expr := (Expr.app e872 e27)
private abbrev e7038 : Expr := (Expr.app e7037 e26)
private abbrev e7039 : Expr := (Expr.app e816 e7038)
private abbrev e7040 : Expr := (Expr.pi e7039 e894)
private abbrev e7041 : Expr := (Expr.pi e7036 e7040)
private abbrev e7042 : Expr := (Expr.pi e15 e7041)
private abbrev e7043 : Expr := (Expr.pi e6531 e7042)
private abbrev e7044 : Expr := (Expr.pi e1 e7043)
private abbrev e7045 : Expr := (Expr.pi e39 e7044)
private abbrev e1175 : Expr := (Expr.const 953 [Level.zero,(Level.succ Level.zero)])
private abbrev e853 : Expr := (Expr.app e362 e2)
private abbrev e7046 : Expr := (Expr.app e853 e1)
private abbrev e7047 : Expr := (Expr.pi e7046 e3)
private abbrev e7048 : Expr := (Expr.pi e40 e7047)
private abbrev e7049 : Expr := (Expr.app e362 e15)
private abbrev e7050 : Expr := (Expr.app e7049 e1)
private abbrev e7051 : Expr := (Expr.app e873 e26)
private abbrev e7052 : Expr := (Expr.app e816 e7051)
private abbrev e7053 : Expr := (Expr.pi e7052 e894)
private abbrev e7054 : Expr := (Expr.pi e7050 e7053)
private abbrev e7055 : Expr := (Expr.pi e40 e7054)
private abbrev e7056 : Expr := (Expr.pi e7048 e7055)
private abbrev e7057 : Expr := (Expr.pi e40 e7056)
private abbrev e1176 : Expr := (Expr.app e1175 e40)
private abbrev e6942 : Expr := (Expr.app e6936 e1)
private abbrev e7058 : Expr := (Expr.pi e6942 e3)
private abbrev e7059 : Expr := (Expr.pi e40 e7058)
private abbrev e7060 : Expr := (Expr.app e15 e6935)
private abbrev e6959 : Expr := (Expr.app e873 e6935)
private abbrev e7061 : Expr := (Expr.app e7060 e6959)
private abbrev e7062 : Expr := (Expr.pi e7061 e894)
private abbrev e7063 : Expr := (Expr.pi e6942 e7062)
private abbrev e7064 : Expr := (Expr.pi e40 e7063)
private abbrev e7065 : Expr := (Expr.pi e7059 e7064)
private abbrev e6941 : Expr := (Expr.app e1176 e6935)
private abbrev e7066 : Expr := (Expr.fvar 8 e40)
private abbrev e7067 : Expr := (Expr.app e6936 e7066)
private abbrev e1183 : Expr := (Expr.app e362 e44)
private abbrev e7068 : Expr := (Expr.app e1183 e7066)
private abbrev e7079 : Expr := (Expr.pi e3 e914)
private abbrev e7080 : Expr := (Expr.pi e1 e7079)
private abbrev e7081 : Expr := (Expr.pi e3 e7080)
private abbrev e1185 : Expr := (Expr.const 173 [Level.zero])
private abbrev e7082 : Expr := (Expr.pi e6937 e7079)
private abbrev e6943 : Expr := (Expr.app e1185 e6937)
private abbrev e7010 : Expr := (Expr.app e6943 e7007)
private abbrev e7083 : Expr := (Expr.pi e7067 e3)
private abbrev e7069 : Expr := (Expr.app e7010 e7067)
private abbrev e7074 : Expr := (Expr.fvar 9 e7067)
private abbrev e7075 : Expr := (Expr.app e7069 e7074)
private abbrev e7076 : Expr := (Expr.pi e7075 e606)
private abbrev e7084 : Expr := (Expr.fvar 10 e7075)
private abbrev e7077 : Expr := (Expr.pi e7068 e7076)
private abbrev e7078 : Expr := (Expr.fvar 10 e7068)
private abbrev e7070 : Expr := (Expr.app e7069 e2)
private abbrev e7071 : Expr := (Expr.pi e7070 e606)
private abbrev e7072 : Expr := (Expr.pi e7068 e7071)
private abbrev e7073 : Expr := (Expr.lam e7067 e7072)
private abbrev e1184 : Expr := (Expr.app e1183 e2)
private abbrev e6945 : Expr := (Expr.app e6936 e15)
private abbrev e7011 : Expr := (Expr.app e7010 e6945)
private abbrev e7012 : Expr := (Expr.app e7011 e2)
private abbrev e7013 : Expr := (Expr.pi e7012 e606)
private abbrev e7014 : Expr := (Expr.pi e1184 e7013)
private abbrev e7015 : Expr := (Expr.lam e6942 e7014)
private abbrev e7016 : Expr := (Expr.lam e40 e7015)
private abbrev e7085 : Expr := (Expr.app e7016 e6935)
private abbrev e7086 : Expr := (Expr.app e7085 e6959)
private abbrev e7087 : Expr := (Expr.app e7016 e15)
private abbrev e7088 : Expr := (Expr.app e7087 e2)
private abbrev e7089 : Expr := (Expr.pi e7086 e7088)
private abbrev e7090 : Expr := (Expr.pi e6942 e7089)
private abbrev e7091 : Expr := (Expr.pi e40 e7090)
private abbrev e7017 : Expr := (Expr.app e6941 e7016)
private abbrev e7092 : Expr := (Expr.app e7016 e44)
private abbrev e7093 : Expr := (Expr.app e7092 e2)
private abbrev e7094 : Expr := (Expr.pi e7086 e7093)
private abbrev e7095 : Expr := (Expr.pi e6937 e7094)
private abbrev e7018 : Expr := (Expr.app e7017 e44)
private abbrev e7096 : Expr := (Expr.app e7092 e7007)
private abbrev e7097 : Expr := (Expr.pi e7086 e7096)
private abbrev e7019 : Expr := (Expr.app e7018 e7007)
private abbrev e6955 : Expr := (Expr.app e1183 e6935)
private abbrev e6957 : Expr := (Expr.app e6936 e6935)
private abbrev e7101 : Expr := (Expr.pi e6957 e3)
private abbrev e7020 : Expr := (Expr.app e7010 e6957)
private abbrev e7021 : Expr := (Expr.app e7020 e6959)
private abbrev e7022 : Expr := (Expr.pi e7021 e606)
private abbrev e7102 : Expr := (Expr.fvar 8 e7021)
private abbrev e7103 : Expr := (Expr.pi e606 e7022)
private abbrev e7023 : Expr := (Expr.app e1170 e7022)
private abbrev e7104 : Expr := (Expr.app e7034 e2)
private abbrev e7105 : Expr := (Expr.app e7104 e1)
private abbrev e7106 : Expr := (Expr.pi e7105 e1054)
private abbrev e7107 : Expr := (Expr.pi e15 e7106)
private abbrev e7108 : Expr := (Expr.pi e2 e7107)
private abbrev e7109 : Expr := (Expr.pi e1048 e7108)
private abbrev e7110 : Expr := (Expr.pi e39 e7109)
private abbrev e1213 : Expr := (Expr.const 192 [(Level.succ Level.zero)])
private abbrev e7111 : Expr := (Expr.pi e7046 e1054)
private abbrev e7112 : Expr := (Expr.pi e40 e7111)
private abbrev e7113 : Expr := (Expr.pi e40 e7112)
private abbrev e7114 : Expr := (Expr.pi e1088 e7113)
private abbrev e1214 : Expr := (Expr.app e1213 e40)
private abbrev e1215 : Expr := (Expr.const 952 [])
private abbrev e7115 : Expr := (Expr.app e1215 e15)
private abbrev e7116 : Expr := (Expr.app e363 e7115)
private abbrev e7117 : Expr := (Expr.app e1215 e2)
private abbrev e7118 : Expr := (Expr.app e7116 e7117)
private abbrev e7119 : Expr := (Expr.app e977 e7118)
private abbrev e7120 : Expr := (Expr.pi e7046 e7119)
private abbrev e7121 : Expr := (Expr.pi e40 e7120)
private abbrev e7122 : Expr := (Expr.pi e40 e7121)
private abbrev e1216 : Expr := (Expr.app e1214 e1215)
private abbrev e7123 : Expr := (Expr.app e1183 e1)
private abbrev e7124 : Expr := (Expr.app e1215 e44)
private abbrev e7125 : Expr := (Expr.app e363 e7124)
private abbrev e7126 : Expr := (Expr.app e7125 e7117)
private abbrev e7127 : Expr := (Expr.app e977 e7126)
private abbrev e7128 : Expr := (Expr.pi e7123 e7127)
private abbrev e7129 : Expr := (Expr.pi e40 e7128)
private abbrev e1217 : Expr := (Expr.app e1216 e44)
private abbrev e7130 : Expr := (Expr.app e1183 e42)
private abbrev e7131 : Expr := (Expr.app e1215 e42)
private abbrev e7132 : Expr := (Expr.app e7125 e7131)
private abbrev e7133 : Expr := (Expr.app e977 e7132)
private abbrev e7134 : Expr := (Expr.pi e7130 e7133)
private abbrev e1218 : Expr := (Expr.app e1217 e42)
private abbrev e7098 : Expr := (Expr.fvar 8 e6955)
private abbrev e7137 : Expr := (Expr.app e304 e5115)
private abbrev e7138 : Expr := (Expr.app e7137 e844)
private abbrev e7139 : Expr := (Expr.app e7138 e1)
private abbrev e7140 : Expr := (Expr.lam e51 e7139)
private abbrev e7135 : Expr := (Expr.app e848 e5115)
private abbrev e7141 : Expr := (Expr.app e7140 e54)
private abbrev e7136 : Expr := (Expr.app e7135 e54)
private abbrev e7142 : Expr := (Expr.app e7138 e54)
private abbrev e7143 : Expr := (Expr.app e5776 e5115)
private abbrev e7144 : Expr := (Expr.app e7143 e844)
private abbrev e7145 : Expr := (Expr.app e7144 e54)
private abbrev e7146 : Expr := (Expr.app e5785 e5115)
private abbrev e7147 : Expr := (Expr.app e5780 e5115)
private abbrev e7148 : Expr := (Expr.app e7147 e1)
private abbrev e7149 : Expr := (Expr.proj 7 0 e7148)
private abbrev e7150 : Expr := (Expr.lam e3397 e7149)
private abbrev e7151 : Expr := (Expr.app e7150 e844)
private abbrev e7152 : Expr := (Expr.app e7147 e844)
private abbrev e7153 : Expr := (Expr.proj 7 0 e7152)
private abbrev e7154 : Expr := (Expr.app e7153 e54)
private abbrev e7155 : Expr := (Expr.app e5844 e5115)
private abbrev e7156 : Expr := (Expr.app e7155 e844)
private abbrev e7157 : Expr := (Expr.app e5869 e5115)
private abbrev e7158 : Expr := (Expr.app e5866 e5115)
private abbrev e7159 : Expr := (Expr.lam e3397 e7158)
private abbrev e7160 : Expr := (Expr.app e7159 e844)
private abbrev e7161 : Expr := (Expr.app e844 e54)
private abbrev e7162 : Expr := (Expr.app e7161 e202)
private abbrev e7163 : Expr := (Expr.app e5854 e7162)
private abbrev e7164 : Expr := (Expr.app e7163 e202)
private abbrev e7165 : Expr := (Expr.app e5851 e7164)
private abbrev e7166 : Expr := (Expr.app e844 e58)
private abbrev e7167 : Expr := (Expr.app e7166 e1)
private abbrev e7168 : Expr := (Expr.app e5861 e7167)
private abbrev e7169 : Expr := (Expr.app e7168 e1)
private abbrev e7170 : Expr := (Expr.lam e5849 e7169)
private abbrev e7171 : Expr := (Expr.lam e51 e7170)
private abbrev e7172 : Expr := (Expr.app e7165 e7171)
private abbrev e7173 : Expr := (Expr.app e7172 e5115)
private abbrev e7174 : Expr := (Expr.app e5896 e7164)
private abbrev e7175 : Expr := (Expr.app e7174 e7171)
private abbrev e7176 : Expr := (Expr.app e7175 e5114)
private abbrev e7177 : Expr := (Expr.app e5911 e7164)
private abbrev e7178 : Expr := (Expr.app e7165 e2)
private abbrev e7179 : Expr := (Expr.app e7178 e1)
private abbrev e7180 : Expr := (Expr.app e429 e7179)
private abbrev e7181 : Expr := (Expr.lam e51 e7180)
private abbrev e7182 : Expr := (Expr.lam e5904 e7181)
private abbrev e7183 : Expr := (Expr.app e7182 e7171)
private abbrev e7184 : Expr := (Expr.app e7171 e1)
private abbrev e7185 : Expr := (Expr.app e7172 e1)
private abbrev e7186 : Expr := (Expr.app e7184 e7185)
private abbrev e7187 : Expr := (Expr.lam e51 e7186)
private abbrev e7188 : Expr := (Expr.app e7187 e5114)
private abbrev e7189 : Expr := (Expr.app e7171 e5114)
private abbrev e7190 : Expr := (Expr.app e7172 e5114)
private abbrev e7191 : Expr := (Expr.app e7189 e7190)
private abbrev e7192 : Expr := (Expr.app e267 e5114)
private abbrev e7193 : Expr := (Expr.app e3294 e7192)
private abbrev e7194 : Expr := (Expr.app e268 e5114)
private abbrev e7195 : Expr := (Expr.app e7193 e7194)
private abbrev e7196 : Expr := (Expr.app e267 e5115)
private abbrev e7197 : Expr := (Expr.app e5822 e7196)
private abbrev e7198 : Expr := (Expr.app e7197 e7195)
private abbrev e7199 : Expr := (Expr.app e844 e5115)
private abbrev e7200 : Expr := (Expr.app e7199 e1)
private abbrev e7201 : Expr := (Expr.app e7198 e7200)
private abbrev e7202 : Expr := (Expr.app e7201 e1)
private abbrev e7203 : Expr := (Expr.lam e7195 e7202)
private abbrev e7204 : Expr := (Expr.app e7203 e7190)
private abbrev e7205 : Expr := (Expr.app e7199 e7190)
private abbrev e7206 : Expr := (Expr.app e7198 e7205)
private abbrev e7207 : Expr := (Expr.app e7206 e7190)
private abbrev e7208 : Expr := (Expr.app e7205 e54)
private abbrev e7209 : Expr := (Expr.app e843 e5115)
private abbrev e7210 : Expr := (Expr.app e7209 e7190)
private abbrev e7211 : Expr := (Expr.app e7210 e54)
private abbrev e7212 : Expr := (Expr.app e268 e5115)
private abbrev e7213 : Expr := (Expr.app e833 e5115)
private abbrev e7214 : Expr := (Expr.app e7213 e1)
private abbrev e7215 : Expr := (Expr.app e7214 e836)
private abbrev e7216 : Expr := (Expr.app e7215 e289)
private abbrev e7217 : Expr := (Expr.app e7216 e296)
private abbrev e7218 : Expr := (Expr.app e7217 e2)
private abbrev e7219 : Expr := (Expr.lam e51 e7218)
private abbrev e7220 : Expr := (Expr.lam e7212 e7219)
private abbrev e7221 : Expr := (Expr.app e7220 e7190)
private abbrev e7222 : Expr := (Expr.app e7217 e7190)
private abbrev e7223 : Expr := (Expr.lam e51 e7222)
private abbrev e7224 : Expr := (Expr.app e7223 e54)
private abbrev e7225 : Expr := (Expr.app e7213 e54)
private abbrev e7226 : Expr := (Expr.app e7225 e836)
private abbrev e7227 : Expr := (Expr.app e7226 e289)
private abbrev e7228 : Expr := (Expr.app e7227 e296)
private abbrev e7229 : Expr := (Expr.app e7228 e7190)
private abbrev e3228 : Expr := (Expr.pi e51 e3208)
private abbrev e7230 : Expr := (Expr.app e5963 e813)
private abbrev e7231 : Expr := (Expr.app e7230 e27)
private abbrev e7232 : Expr := (Expr.app e7231 e816)
private abbrev e7233 : Expr := (Expr.app e5963 e819)
private abbrev e7234 : Expr := (Expr.app e7233 e27)
private abbrev e7235 : Expr := (Expr.app e7234 e56)
private abbrev e7236 : Expr := (Expr.app e7235 e254)
private abbrev e7237 : Expr := (Expr.lam e51 e7236)
private abbrev e7238 : Expr := (Expr.app e7232 e7237)
private abbrev e7239 : Expr := (Expr.lam e803 e7238)
private abbrev e7240 : Expr := (Expr.lam e799 e7239)
private abbrev e7241 : Expr := (Expr.lam e796 e7240)
private abbrev e7242 : Expr := (Expr.lam e51 e7241)
private abbrev e7243 : Expr := (Expr.lam e51 e7242)
private abbrev e7244 : Expr := (Expr.lam e3228 e7243)
private abbrev e7245 : Expr := (Expr.app e7244 e276)
private abbrev e7246 : Expr := (Expr.app e7245 e5115)
private abbrev e7247 : Expr := (Expr.app e7246 e54)
private abbrev e7248 : Expr := (Expr.app e7247 e836)
private abbrev e7249 : Expr := (Expr.app e7248 e289)
private abbrev e7250 : Expr := (Expr.app e7249 e296)
private abbrev e7251 : Expr := (Expr.app e7250 e7190)
private abbrev e3232 : Expr := (Expr.app e276 e54)
private abbrev e5179 : Expr := (Expr.app e3232 e1)
private abbrev e5180 : Expr := (Expr.pi e51 e5179)
private abbrev e3237 : Expr := (Expr.app e276 e181)
private abbrev e3238 : Expr := (Expr.app e3237 e54)
private abbrev e3239 : Expr := (Expr.pi e51 e3238)
private abbrev e3240 : Expr := (Expr.app e276 e58)
private abbrev e3241 : Expr := (Expr.app e3240 e181)
private abbrev e3242 : Expr := (Expr.pi e51 e3241)
private abbrev e3243 : Expr := (Expr.pi e51 e3242)
private abbrev e5992 : Expr := (Expr.app e276 e1)
private abbrev e7252 : Expr := (Expr.app e5992 e27)
private abbrev e7253 : Expr := (Expr.lam e51 e7252)
private abbrev e7254 : Expr := (Expr.app e5963 e7253)
private abbrev e7255 : Expr := (Expr.app e7254 e27)
private abbrev e7256 : Expr := (Expr.app e7255 e816)
private abbrev e6003 : Expr := (Expr.app e3240 e1)
private abbrev e6004 : Expr := (Expr.lam e51 e6003)
private abbrev e6005 : Expr := (Expr.app e5963 e6004)
private abbrev e7257 : Expr := (Expr.app e6005 e27)
private abbrev e7258 : Expr := (Expr.app e7257 e56)
private abbrev e7259 : Expr := (Expr.app e7258 e254)
private abbrev e7260 : Expr := (Expr.lam e51 e7259)
private abbrev e7261 : Expr := (Expr.app e7256 e7260)
private abbrev e7262 : Expr := (Expr.lam e3243 e7261)
private abbrev e7263 : Expr := (Expr.lam e3239 e7262)
private abbrev e7264 : Expr := (Expr.lam e5180 e7263)
private abbrev e7265 : Expr := (Expr.lam e51 e7264)
private abbrev e7266 : Expr := (Expr.lam e51 e7265)
private abbrev e7267 : Expr := (Expr.app e7266 e5115)
private abbrev e7268 : Expr := (Expr.app e7254 e5115)
private abbrev e7269 : Expr := (Expr.app e7268 e816)
private abbrev e7270 : Expr := (Expr.app e7269 e7260)
private abbrev e7271 : Expr := (Expr.lam e3243 e7270)
private abbrev e7272 : Expr := (Expr.lam e3239 e7271)
private abbrev e7273 : Expr := (Expr.lam e5180 e7272)
private abbrev e7274 : Expr := (Expr.lam e51 e7273)
private abbrev e7275 : Expr := (Expr.app e7274 e54)
private abbrev e7276 : Expr := (Expr.app e5992 e54)
private abbrev e7277 : Expr := (Expr.lam e51 e7276)
private abbrev e7278 : Expr := (Expr.app e5963 e7277)
private abbrev e7279 : Expr := (Expr.app e7278 e5115)
private abbrev e7280 : Expr := (Expr.app e7279 e141)
private abbrev e7281 : Expr := (Expr.app e6005 e54)
private abbrev e7282 : Expr := (Expr.app e7281 e56)
private abbrev e7283 : Expr := (Expr.app e7282 e254)
private abbrev e7284 : Expr := (Expr.lam e51 e7283)
private abbrev e7285 : Expr := (Expr.app e7280 e7284)
private abbrev e7286 : Expr := (Expr.lam e3243 e7285)
private abbrev e7287 : Expr := (Expr.lam e3239 e7286)
private abbrev e7288 : Expr := (Expr.lam e5180 e7287)
private abbrev e7289 : Expr := (Expr.app e7288 e836)
private abbrev e7290 : Expr := (Expr.app e836 e54)
private abbrev e7291 : Expr := (Expr.app e7279 e7290)
private abbrev e7292 : Expr := (Expr.app e7291 e7284)
private abbrev e7293 : Expr := (Expr.lam e3243 e7292)
private abbrev e7294 : Expr := (Expr.lam e3239 e7293)
private abbrev e7295 : Expr := (Expr.app e7294 e289)
private abbrev e6062 : Expr := (Expr.app e289 e1)
private abbrev e7296 : Expr := (Expr.app e7281 e6062)
private abbrev e7297 : Expr := (Expr.app e7296 e254)
private abbrev e7298 : Expr := (Expr.lam e51 e7297)
private abbrev e7299 : Expr := (Expr.app e7291 e7298)
private abbrev e7300 : Expr := (Expr.lam e3243 e7299)
private abbrev e7301 : Expr := (Expr.app e7300 e296)
private abbrev e6069 : Expr := (Expr.app e296 e2)
private abbrev e6070 : Expr := (Expr.app e6069 e1)
private abbrev e6071 : Expr := (Expr.lam e51 e6070)
private abbrev e7302 : Expr := (Expr.app e7296 e6071)
private abbrev e7303 : Expr := (Expr.lam e51 e7302)
private abbrev e7304 : Expr := (Expr.app e7291 e7303)
private abbrev e7305 : Expr := (Expr.app e7304 e7190)
private abbrev e7306 : Expr := (Expr.app e6082 e7277)
private abbrev e7307 : Expr := (Expr.app e7306 e5115)
private abbrev e7308 : Expr := (Expr.app e7307 e7290)
private abbrev e7309 : Expr := (Expr.app e7308 e7303)
private abbrev e7310 : Expr := (Expr.app e7309 e7190)
private abbrev e7311 : Expr := (Expr.app e7277 e54)
private abbrev e7312 : Expr := (Expr.app e7277 e181)
private abbrev e7313 : Expr := (Expr.pi e51 e7312)
private abbrev e7314 : Expr := (Expr.app e5815 e7277)
private abbrev e7315 : Expr := (Expr.app e7314 e2)
private abbrev e7316 : Expr := (Expr.app e7277 e1)
private abbrev e7317 : Expr := (Expr.lam e7316 e126)
private abbrev e7318 : Expr := (Expr.lam e51 e7317)
private abbrev e7319 : Expr := (Expr.app e7315 e7318)
private abbrev e7320 : Expr := (Expr.app e7319 e15)
private abbrev e7321 : Expr := (Expr.lam e7313 e7320)
private abbrev e7322 : Expr := (Expr.lam e7311 e7321)
private abbrev e7323 : Expr := (Expr.lam e51 e7322)
private abbrev e7324 : Expr := (Expr.app e7323 e5115)
private abbrev e7325 : Expr := (Expr.app e7319 e5115)
private abbrev e7326 : Expr := (Expr.lam e7313 e7325)
private abbrev e7327 : Expr := (Expr.lam e7311 e7326)
private abbrev e7328 : Expr := (Expr.app e7327 e7290)
private abbrev e7329 : Expr := (Expr.app e7314 e7290)
private abbrev e7330 : Expr := (Expr.app e7329 e7318)
private abbrev e7331 : Expr := (Expr.app e7330 e5115)
private abbrev e7332 : Expr := (Expr.lam e7313 e7331)
private abbrev e7333 : Expr := (Expr.app e7332 e7303)
private abbrev e7334 : Expr := (Expr.app e7303 e2)
private abbrev e7335 : Expr := (Expr.lam e7316 e7334)
private abbrev e7336 : Expr := (Expr.lam e51 e7335)
private abbrev e7337 : Expr := (Expr.app e7329 e7336)
private abbrev e7338 : Expr := (Expr.app e7337 e5115)
private abbrev e7339 : Expr := (Expr.app e5895 e7277)
private abbrev e7340 : Expr := (Expr.app e7339 e7290)
private abbrev e7341 : Expr := (Expr.app e7340 e7336)
private abbrev e7342 : Expr := (Expr.app e7341 e5114)
private abbrev e7343 : Expr := (Expr.app e7277 e58)
private abbrev e7344 : Expr := (Expr.pi e7316 e7343)
private abbrev e7345 : Expr := (Expr.pi e51 e7344)
private abbrev e7346 : Expr := (Expr.app e7314 e15)
private abbrev e7347 : Expr := (Expr.app e7346 e2)
private abbrev e7348 : Expr := (Expr.app e7347 e1)
private abbrev e7349 : Expr := (Expr.app e429 e7348)
private abbrev e7350 : Expr := (Expr.lam e51 e7349)
private abbrev e7351 : Expr := (Expr.lam e7345 e7350)
private abbrev e7352 : Expr := (Expr.lam e7311 e7351)
private abbrev e7353 : Expr := (Expr.app e7352 e7290)
private abbrev e7354 : Expr := (Expr.app e7329 e2)
private abbrev e7355 : Expr := (Expr.app e7354 e1)
private abbrev e7356 : Expr := (Expr.app e429 e7355)
private abbrev e7357 : Expr := (Expr.lam e51 e7356)
private abbrev e7358 : Expr := (Expr.lam e7345 e7357)
private abbrev e7359 : Expr := (Expr.app e7358 e7336)
private abbrev e7360 : Expr := (Expr.app e7336 e1)
private abbrev e7361 : Expr := (Expr.app e7337 e1)
private abbrev e7362 : Expr := (Expr.app e7360 e7361)
private abbrev e7363 : Expr := (Expr.lam e51 e7362)
private abbrev e7364 : Expr := (Expr.app e7363 e5114)
private abbrev e7365 : Expr := (Expr.app e7336 e5114)
private abbrev e7366 : Expr := (Expr.app e7337 e5114)
private abbrev e7367 : Expr := (Expr.app e7365 e7366)
private abbrev e7368 : Expr := (Expr.app e7277 e5114)
private abbrev e7369 : Expr := (Expr.app e7303 e5114)
private abbrev e7370 : Expr := (Expr.lam e7368 e7369)
private abbrev e7371 : Expr := (Expr.app e7370 e7366)
private abbrev e7372 : Expr := (Expr.app e276 e5115)
private abbrev e7373 : Expr := (Expr.app e7372 e1)
private abbrev e7374 : Expr := (Expr.lam e51 e7373)
private abbrev e7375 : Expr := (Expr.app e5963 e7374)
private abbrev e7376 : Expr := (Expr.app e7375 e54)
private abbrev e7377 : Expr := (Expr.app e289 e5114)
private abbrev e7378 : Expr := (Expr.app e7376 e7377)
private abbrev e7379 : Expr := (Expr.app e296 e5114)
private abbrev e7380 : Expr := (Expr.app e7379 e1)
private abbrev e7381 : Expr := (Expr.lam e51 e7380)
private abbrev e7382 : Expr := (Expr.app e7378 e7381)
private abbrev e7383 : Expr := (Expr.app e7382 e7190)
private abbrev e7384 : Expr := (Expr.app e6082 e7374)
private abbrev e7385 : Expr := (Expr.app e7384 e54)
private abbrev e7386 : Expr := (Expr.app e7385 e7377)
private abbrev e7387 : Expr := (Expr.app e7386 e7381)
private abbrev e7388 : Expr := (Expr.app e7387 e7190)
private abbrev e7389 : Expr := (Expr.app e7374 e54)
private abbrev e7390 : Expr := (Expr.app e7374 e181)
private abbrev e7391 : Expr := (Expr.pi e51 e7390)
private abbrev e7392 : Expr := (Expr.app e5815 e7374)
private abbrev e7393 : Expr := (Expr.app e7392 e2)
private abbrev e7394 : Expr := (Expr.app e7374 e1)
private abbrev e7395 : Expr := (Expr.lam e7394 e126)
private abbrev e7396 : Expr := (Expr.lam e51 e7395)
private abbrev e7397 : Expr := (Expr.app e7393 e7396)
private abbrev e7398 : Expr := (Expr.app e7397 e15)
private abbrev e7399 : Expr := (Expr.lam e7391 e7398)
private abbrev e7400 : Expr := (Expr.lam e7389 e7399)
private abbrev e7401 : Expr := (Expr.lam e51 e7400)
private abbrev e7402 : Expr := (Expr.app e7401 e54)
private abbrev e7403 : Expr := (Expr.app e7397 e54)
private abbrev e7404 : Expr := (Expr.lam e7391 e7403)
private abbrev e7405 : Expr := (Expr.lam e7389 e7404)
private abbrev e7406 : Expr := (Expr.app e7405 e7377)
private abbrev e7407 : Expr := (Expr.app e7392 e7377)
private abbrev e7408 : Expr := (Expr.app e7407 e7396)
private abbrev e7409 : Expr := (Expr.app e7408 e54)
private abbrev e7410 : Expr := (Expr.lam e7391 e7409)
private abbrev e7411 : Expr := (Expr.app e7410 e7381)
private abbrev e7412 : Expr := (Expr.app e7381 e2)
private abbrev e7413 : Expr := (Expr.lam e7394 e7412)
private abbrev e7414 : Expr := (Expr.lam e51 e7413)
private abbrev e7415 : Expr := (Expr.app e7407 e7414)
private abbrev e7416 : Expr := (Expr.app e7415 e54)
private abbrev e2412 : Expr := (Expr.lam e61 e2)
private abbrev e2413 : Expr := (Expr.lam e55 e2412)
private abbrev e7417 : Expr := (Expr.lam e3208 e2413)
private abbrev e7418 : Expr := (Expr.app e7417 e7374)
private abbrev e7419 : Expr := (Expr.app e7418 e7377)
private abbrev e7420 : Expr := (Expr.app e7419 e7414)
private abbrev e7421 : Expr := (Expr.app e7374 e58)
private abbrev e7422 : Expr := (Expr.pi e7394 e7421)
private abbrev e7423 : Expr := (Expr.pi e51 e7422)
private abbrev e7424 : Expr := (Expr.lam e7423 e2)
private abbrev e7425 : Expr := (Expr.lam e7389 e7424)
private abbrev e7426 : Expr := (Expr.app e7425 e7377)
private abbrev e7427 : Expr := (Expr.lam e7423 e7377)
private abbrev e7428 : Expr := (Expr.app e7427 e7414)
private abbrev e7429 : Expr := (Expr.lam e7212 e42)
private abbrev e7430 : Expr := (Expr.app e7429 e7190)
private abbrev e7099 : Expr := (Expr.app e1218 e7098)
private abbrev e7431 : Expr := (Expr.app e1096 e44)
private abbrev e7432 : Expr := (Expr.app e1091 e44)
private abbrev e7433 : Expr := (Expr.app e7432 e386)
private abbrev e7434 : Expr := (Expr.app e7433 e1094)
private abbrev e7435 : Expr := (Expr.app e4404 e1090)
private abbrev e7436 : Expr := (Expr.app e7435 e44)
private abbrev e7437 : Expr := (Expr.app e7436 e386)
private abbrev e7438 : Expr := (Expr.app e7437 e1094)
private abbrev e6683 : Expr := (Expr.app e1090 e42)
private abbrev e6684 : Expr := (Expr.app e1090 e44)
private abbrev e7439 : Expr := (Expr.app e973 e1090)
private abbrev e7440 : Expr := (Expr.app e7439 e2)
private abbrev e7441 : Expr := (Expr.app e7440 e1)
private abbrev e7442 : Expr := (Expr.app e7441 e15)
private abbrev e7443 : Expr := (Expr.lam e6684 e7442)
private abbrev e7444 : Expr := (Expr.lam e6683 e7443)
private abbrev e7445 : Expr := (Expr.lam e40 e7444)
private abbrev e7446 : Expr := (Expr.app e7445 e44)
private abbrev e7447 : Expr := (Expr.app e7441 e44)
private abbrev e7448 : Expr := (Expr.lam e6684 e7447)
private abbrev e7449 : Expr := (Expr.lam e6683 e7448)
private abbrev e7450 : Expr := (Expr.app e7449 e386)
private abbrev e7451 : Expr := (Expr.app e7439 e386)
private abbrev e7452 : Expr := (Expr.app e7451 e1)
private abbrev e7453 : Expr := (Expr.app e7452 e44)
private abbrev e7454 : Expr := (Expr.lam e6684 e7453)
private abbrev e7455 : Expr := (Expr.app e7454 e1094)
private abbrev e7456 : Expr := (Expr.app e7451 e1094)
private abbrev e7457 : Expr := (Expr.app e7456 e44)
private abbrev e43 : Expr := (Expr.app e1 e42)
private abbrev e45 : Expr := (Expr.app e2 e44)
private abbrev e2364 : Expr := (Expr.lam e45 e1)
private abbrev e2365 : Expr := (Expr.lam e43 e2364)
private abbrev e4646 : Expr := (Expr.lam e4396 e2365)
private abbrev e7458 : Expr := (Expr.app e4646 e1090)
private abbrev e7459 : Expr := (Expr.app e7458 e386)
private abbrev e7460 : Expr := (Expr.app e7459 e1094)
private abbrev e7461 : Expr := (Expr.lam e6684 e1)
private abbrev e7462 : Expr := (Expr.lam e6683 e7461)
private abbrev e7463 : Expr := (Expr.app e7462 e386)
private abbrev e7464 : Expr := (Expr.app e7461 e1094)
private abbrev e7465 : Expr := (Expr.app e1096 e42)
private abbrev e7466 : Expr := (Expr.app e1091 e42)
private abbrev e7467 : Expr := (Expr.app e7466 e386)
private abbrev e7468 : Expr := (Expr.app e7467 e1094)
private abbrev e7469 : Expr := (Expr.app e7435 e42)
private abbrev e7470 : Expr := (Expr.app e7469 e386)
private abbrev e7471 : Expr := (Expr.app e7470 e1094)
private abbrev e7472 : Expr := (Expr.app e7445 e42)
private abbrev e7473 : Expr := (Expr.app e7441 e42)
private abbrev e7474 : Expr := (Expr.lam e6684 e7473)
private abbrev e7475 : Expr := (Expr.lam e6683 e7474)
private abbrev e7476 : Expr := (Expr.app e7475 e386)
private abbrev e7477 : Expr := (Expr.app e7452 e42)
private abbrev e7478 : Expr := (Expr.lam e6684 e7477)
private abbrev e7479 : Expr := (Expr.app e7478 e1094)
private abbrev e7480 : Expr := (Expr.app e7456 e42)
private abbrev e2361 : Expr := (Expr.lam e45 e2)
private abbrev e2362 : Expr := (Expr.lam e43 e2361)
private abbrev e4587 : Expr := (Expr.lam e4396 e2362)
private abbrev e7481 : Expr := (Expr.app e4587 e1090)
private abbrev e7482 : Expr := (Expr.app e7481 e386)
private abbrev e7483 : Expr := (Expr.app e7482 e1094)
private abbrev e7484 : Expr := (Expr.lam e6684 e2)
private abbrev e7485 : Expr := (Expr.lam e6683 e7484)
private abbrev e7486 : Expr := (Expr.app e7485 e386)
private abbrev e7487 : Expr := (Expr.lam e6684 e386)
private abbrev e7488 : Expr := (Expr.app e7487 e1094)
private abbrev e7489 : Expr := (Expr.app e4587 e974)
private abbrev e7490 : Expr := (Expr.app e7489 e606)
private abbrev e7491 : Expr := (Expr.app e7490 e952)
private abbrev e5661 : Expr := (Expr.app e974 e42)
private abbrev e5662 : Expr := (Expr.app e974 e44)
private abbrev e7492 : Expr := (Expr.lam e5662 e2)
private abbrev e7493 : Expr := (Expr.lam e5661 e7492)
private abbrev e7494 : Expr := (Expr.app e7493 e606)
private abbrev e7495 : Expr := (Expr.lam e5662 e606)
private abbrev e7496 : Expr := (Expr.app e7495 e952)
private abbrev e7100 : Expr := (Expr.app e7023 e7099)
private abbrev e7497 : Expr := (Expr.pi e6955 e7022)
private abbrev e1219 : Expr := (Expr.app e1218 e1)
private abbrev e7024 : Expr := (Expr.app e7023 e1219)
private abbrev e7025 : Expr := (Expr.lam e6955 e7024)
private abbrev e7498 : Expr := (Expr.app e7020 e2)
private abbrev e7499 : Expr := (Expr.pi e7498 e606)
private abbrev e7500 : Expr := (Expr.pi e6955 e7499)
private abbrev e7501 : Expr := (Expr.lam e6957 e7500)
private abbrev e7502 : Expr := (Expr.app e7501 e6959)
private abbrev e7026 : Expr := (Expr.app e7019 e7025)
private abbrev e7503 : Expr := (Expr.app e1183 e44)
private abbrev e7504 : Expr := (Expr.app e7010 e6937)
private abbrev e7505 : Expr := (Expr.app e7504 e2)
private abbrev e7506 : Expr := (Expr.pi e7505 e606)
private abbrev e7507 : Expr := (Expr.pi e7503 e7506)
private abbrev e7508 : Expr := (Expr.lam e6937 e7507)
private abbrev e7509 : Expr := (Expr.app e7508 e7007)
private abbrev e7510 : Expr := (Expr.app e7504 e7007)
private abbrev e7511 : Expr := (Expr.pi e7510 e606)
private abbrev e7512 : Expr := (Expr.pi e7503 e7511)
private abbrev e1223 : Expr := (Expr.app e873 e44)
private abbrev e7027 : Expr := (Expr.app e7026 e1223)
private abbrev e7513 : Expr := (Expr.app e1185 e2)
private abbrev e7514 : Expr := (Expr.app e7513 e1)
private abbrev e7515 : Expr := (Expr.app e7514 e2)
private abbrev e7516 : Expr := (Expr.app e7515 e1)
private abbrev e7517 : Expr := (Expr.pi e1 e7516)
private abbrev e7518 : Expr := (Expr.pi e3 e7517)
private abbrev e1225 : Expr := (Expr.const 174 [Level.zero])
private abbrev e7519 : Expr := (Expr.app e6943 e1)
private abbrev e7520 : Expr := (Expr.app e7519 e6937)
private abbrev e7521 : Expr := (Expr.app e7520 e1)
private abbrev e7522 : Expr := (Expr.pi e6937 e7521)
private abbrev e6967 : Expr := (Expr.app e1225 e6937)
private abbrev e7028 : Expr := (Expr.app e6967 e7007)
private abbrev e7029 : Expr := (Expr.app e7027 e7028)
private abbrev e7030 : Expr := (Expr.app e7009 e7029)
private abbrev e6939 : Expr := (Expr.app e6938 e1)
private abbrev e7523 : Expr := (Expr.pi e6937 e6939)
private abbrev e6940 : Expr := (Expr.app e1170 e6939)
private abbrev e6944 : Expr := (Expr.app e6943 e26)
private abbrev e6946 : Expr := (Expr.app e6944 e6945)
private abbrev e6947 : Expr := (Expr.app e6946 e2)
private abbrev e6948 : Expr := (Expr.pi e6947 e606)
private abbrev e6949 : Expr := (Expr.pi e1184 e6948)
private abbrev e6950 : Expr := (Expr.lam e6942 e6949)
private abbrev e6951 : Expr := (Expr.lam e40 e6950)
private abbrev e6952 : Expr := (Expr.app e6941 e6951)
private abbrev e6953 : Expr := (Expr.app e6952 e44)
private abbrev e6954 : Expr := (Expr.app e6953 e1)
private abbrev e6956 : Expr := (Expr.app e6943 e2)
private abbrev e6958 : Expr := (Expr.app e6956 e6957)
private abbrev e6960 : Expr := (Expr.app e6958 e6959)
private abbrev e6961 : Expr := (Expr.pi e6960 e606)
private abbrev e6962 : Expr := (Expr.app e1170 e6961)
private abbrev e6963 : Expr := (Expr.app e6962 e1219)
private abbrev e6964 : Expr := (Expr.lam e6955 e6963)
private abbrev e6965 : Expr := (Expr.app e6954 e6964)
private abbrev e6966 : Expr := (Expr.app e6965 e1223)
private abbrev e6968 : Expr := (Expr.app e6967 e1)
private abbrev e6969 : Expr := (Expr.app e6966 e6968)
private abbrev e6970 : Expr := (Expr.app e6940 e6969)
private abbrev e6971 : Expr := (Expr.lam e6937 e6970)
private abbrev e6972 : Expr := (Expr.app e6934 e6971)
private abbrev e7524 : Expr := (Expr.app e6921 e3142)
private abbrev e7525 : Expr := (Expr.app e362 e7524)
private abbrev e7526 : Expr := (Expr.app e7525 e44)
private abbrev e6866 : Expr := (Expr.fvar 5 e6716)
private abbrev e6973 : Expr := (Expr.app e6921 e181)
private abbrev e6974 : Expr := (Expr.app e362 e6973)
private abbrev e6975 : Expr := (Expr.app e6974 e44)
private abbrev e7532 : Expr := (Expr.app e6928 e58)
private abbrev e7533 : Expr := (Expr.app e7532 e1)
private abbrev e7534 : Expr := (Expr.pi e6975 e7533)
private abbrev e7535 : Expr := (Expr.pi e51 e7534)
private abbrev e6976 : Expr := (Expr.app e6866 e5114)
private abbrev e7536 : Expr := (Expr.app e6928 e3142)
private abbrev e7537 : Expr := (Expr.app e7536 e1)
private abbrev e7538 : Expr := (Expr.pi e7526 e7537)
private abbrev e7527 : Expr := (Expr.app e6976 e3141)
private abbrev e7530 : Expr := (Expr.fvar 8 e7526)
private abbrev e7539 : Expr := (Expr.app e7536 e7530)
private abbrev e7531 : Expr := (Expr.app e7527 e7530)
private abbrev e7528 : Expr := (Expr.app e7527 e1)
private abbrev e7529 : Expr := (Expr.lam e7526 e7528)
private abbrev e6977 : Expr := (Expr.app e6976 e2)
private abbrev e6978 : Expr := (Expr.app e6977 e1)
private abbrev e6979 : Expr := (Expr.lam e6975 e6978)
private abbrev e6980 : Expr := (Expr.lam e51 e6979)
private abbrev e7540 : Expr := (Expr.app e6932 e3142)
private abbrev e6981 : Expr := (Expr.app e6972 e6980)
private abbrev e7541 : Expr := (Expr.app e6928 e3013)
private abbrev e7542 : Expr := (Expr.app e7541 e1)
private abbrev e7543 : Expr := (Expr.pi e6924 e7542)
private abbrev e6984 : Expr := (Expr.fvar 7 e6924)
private abbrev e7544 : Expr := (Expr.app e7541 e6984)
private abbrev e6985 : Expr := (Expr.app e6981 e6984)
private abbrev e6982 : Expr := (Expr.app e6981 e1)
private abbrev e6983 : Expr := (Expr.lam e6924 e6982)
private abbrev e1150 : Expr := (Expr.app e1097 e181)
private abbrev e6842 : Expr := (Expr.app e1150 e3013)
private abbrev e6843 : Expr := (Expr.app e362 e6842)
private abbrev e6844 : Expr := (Expr.app e6843 e44)
private abbrev e7545 : Expr := (Expr.app e6705 e58)
private abbrev e7546 : Expr := (Expr.app e7545 e3013)
private abbrev e7547 : Expr := (Expr.app e7546 e1)
private abbrev e7548 : Expr := (Expr.pi e6844 e7547)
private abbrev e7549 : Expr := (Expr.pi e51 e7548)
private abbrev e1154 : Expr := (Expr.app e1097 e738)
private abbrev e1155 : Expr := (Expr.app e1154 e1)
private abbrev e1156 : Expr := (Expr.app e362 e1155)
private abbrev e1157 : Expr := (Expr.app e1156 e44)
private abbrev e1159 : Expr := (Expr.app e57 e26)
private abbrev e6795 : Expr := (Expr.app e6705 e1159)
private abbrev e6796 : Expr := (Expr.app e6795 e2)
private abbrev e6797 : Expr := (Expr.app e6796 e1)
private abbrev e6798 : Expr := (Expr.pi e1157 e6797)
private abbrev e6799 : Expr := (Expr.lam e51 e6798)
private abbrev e6800 : Expr := (Expr.app e963 e6799)
private abbrev e6845 : Expr := (Expr.app e6800 e3013)
private abbrev e1167 : Expr := (Expr.app e1114 e54)
private abbrev e1168 : Expr := (Expr.app e362 e1167)
private abbrev e1169 : Expr := (Expr.app e1168 e44)
private abbrev e6802 : Expr := (Expr.app e6711 e54)
private abbrev e6803 : Expr := (Expr.app e6802 e1)
private abbrev e6804 : Expr := (Expr.app e1170 e6803)
private abbrev e1177 : Expr := (Expr.app e1154 e54)
private abbrev e1178 : Expr := (Expr.app e1176 e1177)
private abbrev e1179 : Expr := (Expr.app e1097 e1159)
private abbrev e1180 : Expr := (Expr.app e1179 e54)
private abbrev e1181 : Expr := (Expr.app e362 e1180)
private abbrev e1182 : Expr := (Expr.app e1181 e1)
private abbrev e1186 : Expr := (Expr.app e57 e210)
private abbrev e1187 : Expr := (Expr.app e1097 e1186)
private abbrev e1188 : Expr := (Expr.app e1187 e54)
private abbrev e1189 : Expr := (Expr.app e362 e1188)
private abbrev e1190 : Expr := (Expr.app e1189 e44)
private abbrev e1191 : Expr := (Expr.app e1185 e1190)
private abbrev e1192 : Expr := (Expr.app e1191 e26)
private abbrev e1193 : Expr := (Expr.app e1189 e15)
private abbrev e1194 : Expr := (Expr.app e1192 e1193)
private abbrev e1195 : Expr := (Expr.app e1194 e2)
private abbrev e1196 : Expr := (Expr.pi e1195 e606)
private abbrev e1197 : Expr := (Expr.pi e1184 e1196)
private abbrev e1198 : Expr := (Expr.lam e1182 e1197)
private abbrev e1199 : Expr := (Expr.lam e40 e1198)
private abbrev e1200 : Expr := (Expr.app e1178 e1199)
private abbrev e1201 : Expr := (Expr.app e1200 e44)
private abbrev e1202 : Expr := (Expr.app e1201 e1)
private abbrev e1203 : Expr := (Expr.app e1183 e1177)
private abbrev e1204 : Expr := (Expr.app e1181 e44)
private abbrev e1205 : Expr := (Expr.app e1185 e1204)
private abbrev e1206 : Expr := (Expr.app e1205 e2)
private abbrev e1207 : Expr := (Expr.app e1181 e1180)
private abbrev e1208 : Expr := (Expr.app e1206 e1207)
private abbrev e1209 : Expr := (Expr.app e873 e1180)
private abbrev e1210 : Expr := (Expr.app e1208 e1209)
private abbrev e1211 : Expr := (Expr.pi e1210 e606)
private abbrev e1212 : Expr := (Expr.app e1170 e1211)
private abbrev e1220 : Expr := (Expr.app e1212 e1219)
private abbrev e1221 : Expr := (Expr.lam e1203 e1220)
private abbrev e1222 : Expr := (Expr.app e1202 e1221)
private abbrev e1224 : Expr := (Expr.app e1222 e1223)
private abbrev e1226 : Expr := (Expr.app e362 e1177)
private abbrev e1227 : Expr := (Expr.app e1226 e44)
private abbrev e1228 : Expr := (Expr.app e1225 e1227)
private abbrev e1229 : Expr := (Expr.app e1228 e1)
private abbrev e1230 : Expr := (Expr.app e1224 e1229)
private abbrev e6805 : Expr := (Expr.app e6804 e1230)
private abbrev e6806 : Expr := (Expr.lam e1169 e6805)
private abbrev e6846 : Expr := (Expr.app e6845 e6806)
private abbrev e1234 : Expr := (Expr.app e1154 e181)
private abbrev e1235 : Expr := (Expr.app e362 e1234)
private abbrev e1236 : Expr := (Expr.app e1235 e44)
private abbrev e6867 : Expr := (Expr.app e6866 e26)
private abbrev e6868 : Expr := (Expr.app e6867 e2)
private abbrev e6869 : Expr := (Expr.app e6868 e1)
private abbrev e6870 : Expr := (Expr.lam e1236 e6869)
private abbrev e6871 : Expr := (Expr.lam e51 e6870)
private abbrev e6872 : Expr := (Expr.app e6846 e6871)
private abbrev e6873 : Expr := (Expr.app e6872 e1)
private abbrev e6874 : Expr := (Expr.lam e6844 e6873)
private abbrev e6875 : Expr := (Expr.lam e51 e6874)
private abbrev e2823 : Expr := (Expr.app e57 e2818)
private abbrev e7550 : Expr := (Expr.app e1097 e2823)
private abbrev e7551 : Expr := (Expr.app e7550 e3013)
private abbrev e7552 : Expr := (Expr.app e362 e7551)
private abbrev e7553 : Expr := (Expr.app e7552 e44)
private abbrev e7554 : Expr := (Expr.app e6705 e2823)
private abbrev e7555 : Expr := (Expr.app e7554 e3013)
private abbrev e7556 : Expr := (Expr.app e7555 e1)
private abbrev e7557 : Expr := (Expr.pi e7553 e7556)
private abbrev e7558 : Expr := (Expr.app e6833 e2823)
private abbrev e6876 : Expr := (Expr.app e6862 e6875)
private abbrev e7559 : Expr := (Expr.app e6739 e1)
private abbrev e7560 : Expr := (Expr.pi e6738 e7559)
private abbrev e6877 : Expr := (Expr.app e6876 e6744)
private abbrev e396 : Expr := (Expr.app e27 e26)
private abbrev e1237 : Expr := (Expr.app e396 e2)
private abbrev e1238 : Expr := (Expr.app e1237 e1)
private abbrev e1239 : Expr := (Expr.lam e1236 e1238)
private abbrev e1240 : Expr := (Expr.lam e51 e1239)
private abbrev e6847 : Expr := (Expr.app e6846 e1240)
private abbrev e6848 : Expr := (Expr.app e6847 e1)
private abbrev e6849 : Expr := (Expr.lam e6844 e6848)
private abbrev e6850 : Expr := (Expr.lam e51 e6849)
private abbrev e6863 : Expr := (Expr.app e6862 e6850)
private abbrev e6864 : Expr := (Expr.app e6863 e6744)
private abbrev e6865 : Expr := (Expr.lam e6716 e6864)
private abbrev e5089 : Expr := (Expr.app e15 e3013)
private abbrev e6839 : Expr := (Expr.app e5089 e1)
private abbrev e6840 : Expr := (Expr.lam e6838 e6839)
private abbrev e6841 : Expr := (Expr.app e6835 e6840)
private abbrev e6851 : Expr := (Expr.app e6841 e6850)
private abbrev e6856 : Expr := (Expr.app e6851 e6744)
private abbrev e6857 : Expr := (Expr.lam e6716 e6856)
private abbrev e6858 : Expr := (Expr.lam e6710 e6857)
private abbrev e6852 : Expr := (Expr.app e6851 e15)
private abbrev e6853 : Expr := (Expr.lam e6716 e6852)
private abbrev e6854 : Expr := (Expr.lam e6710 e6853)
private abbrev e6855 : Expr := (Expr.lam e6738 e6854)
private abbrev e1132 : Expr := (Expr.app e1131 e27)
private abbrev e1133 : Expr := (Expr.app e362 e1132)
private abbrev e1134 : Expr := (Expr.app e1133 e44)
private abbrev e6788 : Expr := (Expr.app e6787 e210)
private abbrev e6789 : Expr := (Expr.app e6788 e1)
private abbrev e6790 : Expr := (Expr.pi e1134 e6789)
private abbrev e6791 : Expr := (Expr.lam e51 e6790)
private abbrev e6792 : Expr := (Expr.app e963 e6791)
private abbrev e6819 : Expr := (Expr.app e6792 e2434)
private abbrev e1143 : Expr := (Expr.app e1142 e26)
private abbrev e1144 : Expr := (Expr.app e362 e1143)
private abbrev e1145 : Expr := (Expr.app e1144 e44)
private abbrev e1146 : Expr := (Expr.app e15 e27)
private abbrev e1147 : Expr := (Expr.app e1146 e1)
private abbrev e1148 : Expr := (Expr.lam e1145 e1147)
private abbrev e6820 : Expr := (Expr.app e6819 e1148)
private abbrev e1151 : Expr := (Expr.app e1150 e27)
private abbrev e1152 : Expr := (Expr.app e362 e1151)
private abbrev e1153 : Expr := (Expr.app e1152 e44)
private abbrev e6801 : Expr := (Expr.app e6800 e210)
private abbrev e6807 : Expr := (Expr.app e6801 e6806)
private abbrev e6808 : Expr := (Expr.app e6807 e1240)
private abbrev e6809 : Expr := (Expr.app e6808 e1)
private abbrev e6810 : Expr := (Expr.lam e1153 e6809)
private abbrev e6811 : Expr := (Expr.lam e51 e6810)
private abbrev e6821 : Expr := (Expr.app e6820 e6811)
private abbrev e6822 : Expr := (Expr.app e6821 e15)
private abbrev e6823 : Expr := (Expr.lam e6716 e6822)
private abbrev e6824 : Expr := (Expr.lam e6710 e6823)
private abbrev e6825 : Expr := (Expr.lam e6728 e6824)
private abbrev e6826 : Expr := (Expr.lam e51 e6825)
private abbrev e6793 : Expr := (Expr.app e6792 e27)
private abbrev e6794 : Expr := (Expr.app e6793 e1148)
private abbrev e6812 : Expr := (Expr.app e6794 e6811)
private abbrev e6813 : Expr := (Expr.app e6812 e15)
private abbrev e6814 : Expr := (Expr.lam e6716 e6813)
private abbrev e6815 : Expr := (Expr.lam e6710 e6814)
private abbrev e6816 : Expr := (Expr.lam e1101 e6815)
private abbrev e6817 : Expr := (Expr.lam e51 e6816)
private abbrev e6818 : Expr := (Expr.lam e51 e6817)
private abbrev e1135 : Expr := (Expr.app e214 e2)
private abbrev e1136 : Expr := (Expr.app e1135 e210)
private abbrev e1137 : Expr := (Expr.app e1136 e1)
private abbrev e1138 : Expr := (Expr.pi e1134 e1137)
private abbrev e1139 : Expr := (Expr.lam e51 e1138)
private abbrev e1140 : Expr := (Expr.app e963 e1139)
private abbrev e1141 : Expr := (Expr.app e1140 e27)
private abbrev e1149 : Expr := (Expr.app e1141 e1148)
private abbrev e1158 : Expr := (Expr.bvar 9)
private abbrev e1160 : Expr := (Expr.app e1158 e1159)
private abbrev e1161 : Expr := (Expr.app e1160 e2)
private abbrev e1162 : Expr := (Expr.app e1161 e1)
private abbrev e1163 : Expr := (Expr.pi e1157 e1162)
private abbrev e1164 : Expr := (Expr.lam e51 e1163)
private abbrev e1165 : Expr := (Expr.app e963 e1164)
private abbrev e1166 : Expr := (Expr.app e1165 e210)
private abbrev e246 : Expr := (Expr.bvar 8)
private abbrev e1171 : Expr := (Expr.app e246 e738)
private abbrev e1172 : Expr := (Expr.app e1171 e54)
private abbrev e1173 : Expr := (Expr.app e1172 e1)
private abbrev e1174 : Expr := (Expr.app e1170 e1173)
private abbrev e1231 : Expr := (Expr.app e1174 e1230)
private abbrev e1232 : Expr := (Expr.lam e1169 e1231)
private abbrev e1233 : Expr := (Expr.app e1166 e1232)
private abbrev e1241 : Expr := (Expr.app e1233 e1240)
private abbrev e1242 : Expr := (Expr.app e1241 e1)
private abbrev e1243 : Expr := (Expr.lam e1153 e1242)
private abbrev e1244 : Expr := (Expr.lam e51 e1243)
private abbrev e1245 : Expr := (Expr.app e1149 e1244)
private abbrev e1246 : Expr := (Expr.app e1245 e15)
private abbrev e1247 : Expr := (Expr.lam e1123 e1246)
private abbrev e1248 : Expr := (Expr.lam e1113 e1247)
private abbrev e1249 : Expr := (Expr.lam e1101 e1248)
private abbrev e1250 : Expr := (Expr.lam e51 e1249)
private abbrev e1251 : Expr := (Expr.lam e51 e1250)
private abbrev e1252 : Expr := (Expr.lam e1104 e1251)

structure Reads (G : Context) : Prop where
  c0 : G.1.constType 170 1 e6 0
  c1 : G.1.constType 171 1 e12 0
  c3 : G.1.constType 15 0 e39 0
  c4 : G.1.constType 16 0 e40 0
  c5 : G.1.constType 17 0 e40 0
  c7 : G.1.constType 0 0 e39 0
  c8 : G.1.constType 1 0 e51 0
  c9 : G.1.constType 2 0 e52 0
  c18 : G.1.constType 13 1 e132 0
  c19 : G.1.constType 14 1 e170 0
  c21 : G.1.constType 11 1 e188 0
  c25 : G.1.constType 26 0 e302 0
  c29 : G.1.constType 31 1 e342 0
  c30 : G.1.constType 32 0 e350 0
  c47 : G.1.constType 157 1 e568 0
  c49 : G.1.constType 153 0 e3 0
  c74 : G.1.constType 19 1 e810 0
  c75 : G.1.constType 20 0 e271 0
  c76 : G.1.constType 21 0 e302 0
  c78 : G.1.constType 156 1 e881 0
  c79 : G.1.constType 953 2 e900 0
  c80 : G.1.constType 173 1 e917 0
  c81 : G.1.constType 174 1 e924 0
  c90 : G.1.constType 192 1 e1059 0
  c91 : G.1.constType 952 0 e1088 0
  v18 : G.1.constValue 13 e167 0
  v19 : G.1.constValue 14 e178 0
  v21 : G.1.constValue 11 e200 0
  v29 : G.1.constValue 31 e346 0
  v30 : G.1.constValue 32 e355 0
  v47 : G.1.constValue 157 e577 0
  v74 : G.1.constValue 19 e831 0
  v75 : G.1.constValue 20 e843 0
  v76 : G.1.constValue 21 e848 0
  v91 : G.1.constValue 952 e1096 0
  plain0 : G.1.natOpClass 170 = 0
  elim0 : G.1.eliminator 170 = false
  plain4 : G.1.natOpClass 16 = 0
  elim4 : G.1.eliminator 16 = false
  plain8 : G.1.natOpClass 1 = 0
  elim8 : G.1.eliminator 1 = false
  plain18 : G.1.natOpClass 13 = 0
  elim18 : G.1.eliminator 13 = false
  plain19 : G.1.natOpClass 14 = 0
  elim19 : G.1.eliminator 14 = false
  plain21 : G.1.natOpClass 11 = 0
  elim21 : G.1.eliminator 11 = false
  plain29 : G.1.natOpClass 31 = 0
  elim29 : G.1.eliminator 31 = false
  plain30 : G.1.natOpClass 32 = 0
  elim30 : G.1.eliminator 32 = false
  plain47 : G.1.natOpClass 157 = 0
  elim47 : G.1.eliminator 157 = false
  plain49 : G.1.natOpClass 153 = 0
  elim49 : G.1.eliminator 153 = false
  plain74 : G.1.natOpClass 19 = 0
  elim74 : G.1.eliminator 19 = false
  plain75 : G.1.natOpClass 20 = 0
  elim75 : G.1.eliminator 20 = false
  elim76 : G.1.eliminator 21 = false
  plain91 : G.1.natOpClass 952 = 0
  elim91 : G.1.eliminator 952 = false
  bool : NatReflectsReduction.BoolColumns G
  ofnat : NatWitnessOfNat.Slots G
  pprod : WitnessPProd.Slots G
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true
  literals : NaturalLiteral.NatColumns G.1
  recf : NatAddGo.RecFacts G
  zerof : NatAddGo.ZeroFacts G
  boolFalse : G.1.constType 16 0 BoolWitness.choice 0
  boolAddrFalse : G.1.boolCtorAddress 16 = some false
  class0 : G.1.natOpClass 170 = 0
  class4 : G.1.natOpClass 16 = 0
  class9 : G.1.natOpClass 2 = 15
  class25 : G.1.natOpClass 26 = 8
  class76 : G.1.natOpClass 21 = 9
  elimSucc : G.1.eliminator 2 = false

private theorem h17 (s : Reads G) : Core.Check G.1 G.2 e3 e39 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h641 (s : Reads G) : Core.Check G.1 G.2 e40 e39 :=
  baseFull (.check_const 15 0 0 [] e39 e39 rfl s.c3 (by lv) ⟨by decide, by decide⟩)

private theorem h662 (s : Reads G) : Core.Check G.1 G.2 e42 e40 :=
  baseFull (.check_const 16 0 0 [] e40 e40 rfl s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h666 (s : Reads G) : Core.Check G.1 G.2 e44 e40 :=
  baseFull (.check_const 17 0 0 [] e40 e40 rfl s.c5 (by lv) ⟨by decide, by decide⟩)

private theorem h866 (s : Reads G) : Core.Check G.1 G.2 e51 e39 :=
  baseFull (.check_const 0 0 0 [] e39 e39 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h890 (s : Reads G) : Core.Check G.1 G.2 e54 e51 :=
  baseFull (.check_const 1 0 0 [] e51 e51 rfl s.c8 (by lv) ⟨by decide, by decide⟩)

private theorem h904 (s : Reads G) : Core.Check G.1 G.2 e2434 e51 :=
  baseFull (.check_fvar 1 e51 ⟨by decide, by decide⟩)

private theorem h909 (s : Reads G) : Core.Check G.1 G.2 e57 e52 :=
  baseFull (.check_const 2 0 0 [] e52 e52 rfl s.c9 (by lv) ⟨by decide, by decide⟩)

private theorem h911 (s : Reads G) : Core.Check G.1 G.2 e2436 e51 :=
  baseFull (.check_app e57 e2434 e52 e51 e51 e51 e51 (h909 s) (.inl rfl) (h904 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2434] rfl e51 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2612 (s : Reads G) : Core.Check G.1 G.2 e2818 e51 :=
  baseFull (.check_fvar 3 e51 ⟨by decide, by decide⟩)

private theorem h3295 (s : Reads G) : Core.Check G.1 G.2 e3013 e51 :=
  baseFull (.check_fvar 2 e51 ⟨by decide, by decide⟩)

private theorem h3297 (s : Reads G) : Core.Check G.1 G.2 e3028 e51 :=
  baseFull (.check_app e57 e3013 e52 e51 e51 e51 e51 (h909 s) (.inl rfl) (h3295 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e51 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3606 (s : Reads G) : Core.Check G.1 G.2 e3141 e51 :=
  baseFull (.check_fvar 7 e51 ⟨by decide, by decide⟩)

private theorem h3607 (s : Reads G) : Core.Check G.1 G.2 e3142 e51 :=
  baseFull (.check_app e57 e3141 e52 e51 e51 e51 e51 (h909 s) (.inl rfl) (h3606 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3141] rfl e51 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3868 (s : Reads G) : Core.Check G.1 G.2 e2423 e51 :=
  baseFull (.check_fvar 0 e51 ⟨by decide, by decide⟩)

private theorem h5114 (s : Reads G) : Core.Check G.1 G.2 e361 e3555 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e6 e3555 rfl s.c0 (by lv) ⟨by decide, by decide⟩)

private theorem h5121 (s : Reads G) : Core.Check G.1 G.2 e362 e3556 :=
  baseFull (.check_app e361 e40 e3555 e39 e5 e39 e3556 (h5114 s) (.inl rfl) (h641 s) (fun h => (h rfl).elim) (by exact plugCorrect [e40] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5130 (s : Reads G) : Core.Check G.1 G.2 e364 e3561 :=
  baseFull (.check_const 31 1 0 [Level.zero] e342 e3561 rfl s.c29 (by lv) ⟨by decide, by decide⟩)

private theorem h5137 (s : Reads G) : Core.Check G.1 G.2 e365 e3563 :=
  baseFull (.check_app e364 e51 e3561 e39 e3560 e39 e3563 (h5130 s) (.inl rfl) (h866 s) (fun h => (h rfl).elim) (by exact plugCorrect [e51] rfl e3560 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5147 (s : Reads G) : Core.Check G.1 G.2 e368 e350 :=
  baseFull (.check_const 32 0 0 [] e350 e350 rfl s.c30 (by lv) ⟨by decide, by decide⟩)

private theorem h5184 (s : Reads G) : Core.Red G.1 G.2 e364 e3576 :=
  baseFull (.red_delta 31 1 0 [Level.zero] e346 e342 e3576 rfl s.plain29 s.elim29 s.v29 s.c29 (by lv) ⟨by decide, by decide⟩)

private theorem h5185 (s : Reads G) : Core.Red G.1 G.2 e365 e3577 :=
  baseFull (.red_app e364 e3576 e51 (h5184 s) ⟨by decide, by decide⟩)

private theorem h5191 (s : Reads G) : Core.Red G.1 G.2 e3577 e3581 :=
  baseFull (.red_beta e39 e3575 e51 e3581 (by exact plugCorrect [e51] rfl e3575 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5203 (s : Reads G) : Core.Red G.1 G.2 e368 e355 :=
  baseFull (.red_delta 32 0 0 [] e355 e350 e355 rfl s.plain30 s.elim30 s.v30 s.c30 (by lv) ⟨by decide, by decide⟩)

private theorem h5330 (s : Reads G) : Core.Check G.1 G.2 e386 e51 :=
  baseFull (.check_nat 0 0 0 e39 (by unfold natBounded; decide) s.natAddr s.c7 s.nat ⟨by decide, by decide⟩)

private theorem h5337 (s : Reads G) : Core.Check G.1 G.2 e387 e3622 :=
  baseFull (.check_app e365 e386 e3563 e51 e3562 e51 e3622 (h5137 s) (.inl rfl) (h5330 s) (fun h => (h rfl).elim) (by exact plugCorrect [e386] rfl e3562 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5338 (s : Reads G) : Core.Check G.1 G.2 e388 e3621 :=
  baseFull (.check_app e368 e386 e350 e51 e349 e51 e3621 (h5147 s) (.inl rfl) (h5330 s) (fun h => (h rfl).elim) (by exact plugCorrect [e386] rfl e349 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5340 (s : Reads G) : Core.Check G.1 G.2 e389 e51 :=
  baseFull (.check_app e387 e388 e3622 e3621 e51 e3621 e51 (h5337 s) (.inl rfl) (h5338 s) (fun h => (h rfl).elim) (by exact plugCorrect [e388] rfl e51 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5455 (s : Reads G) : Core.Red G.1 G.2 e387 e3676 :=
  baseFull (.red_app e365 e3577 e386 (h5185 s) ⟨by decide, by decide⟩)

private theorem h5456 (s : Reads G) : Core.Red G.1 G.2 e389 e3677 :=
  baseFull (.red_app e387 e3676 e388 (h5455 s) ⟨by decide, by decide⟩)

private theorem h5457 (s : Reads G) : Core.Red G.1 G.2 e3676 e3678 :=
  baseFull (.red_app e3577 e3581 e386 (h5191 s) ⟨by decide, by decide⟩)

private theorem h5460 (s : Reads G) : Core.Red G.1 G.2 e3678 e3679 :=
  baseFull (.red_beta e51 e3580 e386 e3679 (by exact plugCorrect [e386] rfl e3580 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5461 (s : Reads G) : Core.Red G.1 G.2 e3676 e3679 :=
  baseFull (.red_trans e3676 e3678 e3679 (h5457 s) (h5460 s) ⟨by decide, by decide⟩)

private theorem h5462 (s : Reads G) : Core.Red G.1 G.2 e3677 e3680 :=
  baseFull (.red_app e3676 e3679 e388 (h5461 s) ⟨by decide, by decide⟩)

private theorem h5466 (s : Reads G) : Core.Red G.1 G.2 e3680 e3681 :=
  baseFull (.red_beta e3621 e343 e388 e3681 (by exact plugCorrect [e388] rfl e343 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5467 (s : Reads G) : Core.Red G.1 G.2 e3677 e3681 :=
  baseFull (.red_trans e3677 e3680 e3681 (h5462 s) (h5466 s) ⟨by decide, by decide⟩)

private theorem h5468 (s : Reads G) : Core.Red G.1 G.2 e388 e3682 :=
  baseFull (.red_app e368 e355 e386 (h5203 s) ⟨by decide, by decide⟩)

private theorem h5472 (s : Reads G) : Core.Red G.1 G.2 e3682 e3684 :=
  baseFull (.red_beta e51 e354 e386 e3684 (by exact plugCorrect [e386] rfl e354 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5473 (s : Reads G) : Core.Red G.1 G.2 e388 e3684 :=
  baseFull (.red_trans e388 e3682 e3684 (h5468 s) (h5472 s) ⟨by decide, by decide⟩)

private theorem h5477 (s : Reads G) : Core.Red G.1 G.2 e3681 e386 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 28 0 e388 e3684 e386 (.inr (h5473 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨29,2,1,0,0,[Level.zero],[e51,e386,e386],s.ofnat.fields,by decide,s.ofnat.parent,IotaWitness.spine 29 [Level.zero] [e51,e386,e386],getOfLookup rfl,⟨rfl,⟨0,s.ofnat.data⟩,rfl,s.ofnat.universes.symm⟩⟩

private theorem h5478 (s : Reads G) : Core.Red G.1 G.2 e386 e54 :=
  NaturalLiteral.zeroLaw s.literals

private theorem h5480 (s : Reads G) : Core.DefEq G.1 G.2 e386 e54 true :=
  baseFull (.defeq_red e386 e54 e54 true true false (h5478 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 1 [] []) s.elim8 s.plain8) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5481 (s : Reads G) : Core.DefEq G.1 G.2 e3681 e54 true :=
  baseFull (.defeq_red e3681 e386 e54 true true true (h5477 s) (fun _ => h5480 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5482 (s : Reads G) : Core.DefEq G.1 G.2 e3677 e54 true :=
  baseFull (.defeq_red e3677 e3681 e54 true true true (h5467 s) (fun _ => h5481 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5483 (s : Reads G) : Core.DefEq G.1 G.2 e389 e54 true :=
  baseFull (.defeq_red e389 e3677 e54 true true true (h5456 s) (fun _ => h5482 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5484 (s : Reads G) : Core.DefEq G.1 G.2 e54 e389 true :=
  baseFull (.defeq_symm e54 e389 true true (h5483 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h6975 (s : Reads G) : Core.Check G.1 G.2 e606 e3 :=
  baseFull (.check_const 153 0 0 [] e3 e3 rfl s.c49 (by lv) ⟨by decide, by decide⟩)

private theorem h7887 (s : Reads G) : Core.Red G.1 G.2 e1089 e4404 :=
  baseFull (.red_delta 157 1 0 [(Level.succ Level.zero)] e577 e568 e4404 rfl s.plain47 s.elim47 s.v47 s.c47 (by lv) ⟨by decide, by decide⟩)

private theorem h10393 (s : Reads G) : Core.Check G.1 G.2 e5114 e51 :=
  baseFull (.check_fvar 6 e51 ⟨by decide, by decide⟩)

private theorem h10394 (s : Reads G) : Core.Check G.1 G.2 e5115 e51 :=
  baseFull (.check_app e57 e5114 e52 e51 e51 e51 e51 (h909 s) (.inl rfl) (h10393 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5114] rfl e51 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10872 (s : Reads G) : Core.Check G.1 G.2 e872 e3570 :=
  baseFull (.check_const 171 1 0 [(Level.succ Level.zero)] e12 e3570 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h10873 (s : Reads G) : Core.Check G.1 G.2 e873 e3572 :=
  baseFull (.check_app e872 e40 e3570 e39 e3569 e39 e3572 (h10872 s) (.inl rfl) (h641 s) (fun h => (h rfl).elim) (by exact plugCorrect [e40] rfl e3569 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12107 (s : Reads G) : Core.Check G.1 G.2 e963 e5632 :=
  baseFull (.check_const 11 1 0 [Level.zero] e188 e5632 rfl s.c21 (by lv) ⟨by decide, by decide⟩)

private theorem h12593 (s : Reads G) : Core.Red G.1 G.2 e303 e5775 :=
  baseFull (.red_delta 14 1 0 [(Level.succ Level.zero)] e178 e170 e5775 rfl s.plain19 s.elim19 s.v19 s.c19 (by lv) ⟨by decide, by decide⟩)

private theorem h12594 (s : Reads G) : Core.Red G.1 G.2 e304 e5776 :=
  baseFull (.red_app e303 e5775 e267 (h12593 s) ⟨by decide, by decide⟩)

private theorem h12605 (s : Reads G) : Core.Red G.1 G.2 e5776 e5785 :=
  baseFull (.red_beta e3208 e5774 e267 e5785 (by exact plugCorrect [e267] rfl e5774 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12696 (s : Reads G) : Core.Red G.1 G.2 e5768 e5843 :=
  baseFull (.red_delta 13 1 0 [(Level.succ Level.zero)] e167 e132 e5843 rfl s.plain18 s.elim18 s.v18 s.c18 (by lv) ⟨by decide, by decide⟩)

private theorem h12697 (s : Reads G) : Core.Red G.1 G.2 e5780 e5844 :=
  baseFull (.red_app e5768 e5843 e267 (h12696 s) ⟨by decide, by decide⟩)

private theorem h12745 (s : Reads G) : Core.Red G.1 G.2 e5844 e5869 :=
  baseFull (.red_beta e3208 e5842 e267 e5869 (by exact plugCorrect [e267] rfl e5842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12832 (s : Reads G) : Core.Red G.1 G.2 e5896 e5911 :=
  baseFull (.red_beta e3208 e5894 e5850 e5911 (by exact plugCorrect [e5850] rfl e5894 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13183 (s : Reads G) : Core.Red G.1 G.2 e5963 e6082 :=
  baseFull (.red_delta 11 1 0 [(Level.succ Level.zero)] e200 e188 e6082 rfl s.plain21 s.elim21 s.v21 s.c21 (by lv) ⟨by decide, by decide⟩)

private theorem h14973 (s : Reads G) : Core.Check G.1 G.2 e1097 e302 :=
  baseFull (.check_const 21 0 0 [] e302 e302 rfl s.c76 (by lv) ⟨by decide, by decide⟩)

private theorem h14974 (s : Reads G) : Core.Check G.1 G.2 e6694 e266 :=
  baseFull (.check_app e1097 e2423 e302 e51 e266 e51 e266 (h14973 s) (.inl rfl) (h3868 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2423] rfl e266 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14975 (s : Reads G) : Core.Check G.1 G.2 e6700 e40 :=
  baseFull (.check_app e6694 e2434 e266 e51 e40 e51 e40 (h14974 s) (.inl rfl) (h904 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2434] rfl e40 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14977 (s : Reads G) : Core.Check G.1 G.2 e6701 e849 :=
  baseFull (.check_app e362 e6700 e3556 e40 e849 e40 e849 (h5121 s) (.inl rfl) (h14975 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6700] rfl e849 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14978 (s : Reads G) : Core.Check G.1 G.2 e6702 e3 :=
  baseFull (.check_app e6701 e44 e849 e40 e3 e40 e3 (h14977 s) (.inl rfl) (h666 s) (fun h => (h rfl).elim) (by exact plugCorrect [e44] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14980 (s : Reads G) : Core.Check G.1 G.2 e6703 e39 :=
  baseFull (.check_pi e6702 e3 e3 e3 e39 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6704] rfl e3 0 (by decide)) (h14978 s) (.inl rfl) (h17 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h14981 (s : Reads G) : Core.Check G.1 G.2 e6699 e39 :=
  baseFull (.check_pi e51 e6698 e6703 e39 e39 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e2434] rfl e6698 0 (by decide)) (h866 s) (.inl rfl) (h14980 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h14982 (s : Reads G) : Core.Check G.1 G.2 e1104 e39 :=
  baseFull (.check_pi e51 e1103 e6699 e39 e39 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e2423] rfl e1103 0 (by decide)) (h866 s) (.inl rfl) (h14981 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15055 (s : Reads G) : Core.Check G.1 G.2 e6725 e266 :=
  baseFull (.check_app e1097 e2434 e302 e51 e266 e51 e266 (h14973 s) (.inl rfl) (h904 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2434] rfl e266 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15057 (s : Reads G) : Core.Check G.1 G.2 e6736 e40 :=
  baseFull (.check_app e6725 e3013 e266 e51 e40 e51 e40 (h15055 s) (.inl rfl) (h3295 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e40 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15059 (s : Reads G) : Core.Check G.1 G.2 e6737 e849 :=
  baseFull (.check_app e362 e6736 e3556 e40 e849 e40 e849 (h5121 s) (.inl rfl) (h15057 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6736] rfl e849 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15060 (s : Reads G) : Core.Check G.1 G.2 e6738 e3 :=
  baseFull (.check_app e6737 e44 e849 e40 e3 e40 e3 (h15059 s) (.inl rfl) (h666 s) (fun h => (h rfl).elim) (by exact plugCorrect [e44] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15078 (s : Reads G) : Core.Check G.1 G.2 e1105 e266 :=
  baseFull (.check_app e1097 e389 e302 e51 e266 e51 e266 (h14973 s) (.inl rfl) (h5340 s) (fun h => (h rfl).elim) (by exact plugCorrect [e389] rfl e266 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15079 (s : Reads G) : Core.Check G.1 G.2 e6748 e40 :=
  baseFull (.check_app e1105 e2434 e266 e51 e40 e51 e40 (h15078 s) (.inl rfl) (h904 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2434] rfl e40 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15081 (s : Reads G) : Core.Check G.1 G.2 e6749 e849 :=
  baseFull (.check_app e362 e6748 e3556 e40 e849 e40 e849 (h5121 s) (.inl rfl) (h15079 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6748] rfl e849 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15082 (s : Reads G) : Core.Check G.1 G.2 e6750 e3 :=
  baseFull (.check_app e6749 e44 e849 e40 e3 e40 e3 (h15081 s) (.inl rfl) (h666 s) (fun h => (h rfl).elim) (by exact plugCorrect [e44] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15087 (s : Reads G) : Core.Check G.1 G.2 e6705 e1104 :=
  baseFull (.check_fvar 0 e1104 ⟨by decide, by decide⟩)

private theorem h15100 (s : Reads G) : Core.Check G.1 G.2 e6706 e6757 :=
  baseFull (.check_app e6705 e389 e1104 e51 e1103 e51 e6757 (h15087 s) (.inl rfl) (h5340 s) (fun h => (h rfl).elim) (by exact plugCorrect [e389] rfl e1103 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15102 (s : Reads G) : Core.Check G.1 G.2 e6751 e6758 :=
  baseFull (.check_app e6706 e2434 e6757 e51 e6756 e51 e6758 (h15100 s) (.inl rfl) (h904 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2434] rfl e6756 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15103 (s : Reads G) : Core.Check G.1 G.2 e6754 e6750 :=
  baseFull (.check_fvar 2 e6750 ⟨by decide, by decide⟩)

private theorem h15105 (s : Reads G) : Core.Check G.1 G.2 e6755 e3 :=
  baseFull (.check_app e6751 e6754 e6758 e6750 e3 e6750 e3 (h15102 s) (.inl rfl) (h15103 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6754] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15106 (s : Reads G) : Core.Check G.1 G.2 e6753 e3 :=
  baseFull (.check_pi e6750 e6752 e6755 e3 e3 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6754] rfl e6752 0 (by decide)) (h15082 s) (.inl rfl) (h15105 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15107 (s : Reads G) : Core.Check G.1 G.2 e6710 e3 :=
  baseFull (.check_pi e51 e6709 e6753 e39 e3 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e2434] rfl e6709 0 (by decide)) (h866 s) (.inl rfl) (h15106 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15131 (s : Reads G) : Core.Check G.1 G.2 e6760 e266 :=
  baseFull (.check_app e1097 e2436 e302 e51 e266 e51 e266 (h14973 s) (.inl rfl) (h911 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2436] rfl e266 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15133 (s : Reads G) : Core.Check G.1 G.2 e6769 e40 :=
  baseFull (.check_app e6760 e3028 e266 e51 e40 e51 e40 (h15131 s) (.inl rfl) (h3297 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3028] rfl e40 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15135 (s : Reads G) : Core.Check G.1 G.2 e6770 e849 :=
  baseFull (.check_app e362 e6769 e3556 e40 e849 e40 e849 (h5121 s) (.inl rfl) (h15133 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6769] rfl e849 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15136 (s : Reads G) : Core.Check G.1 G.2 e6771 e3 :=
  baseFull (.check_app e6770 e44 e849 e40 e3 e40 e3 (h15135 s) (.inl rfl) (h666 s) (fun h => (h rfl).elim) (by exact plugCorrect [e44] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15154 (s : Reads G) : Core.Check G.1 G.2 e6764 e6781 :=
  baseFull (.check_app e6705 e2436 e1104 e51 e1103 e51 e6781 (h15087 s) (.inl rfl) (h911 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2436] rfl e1103 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15162 (s : Reads G) : Core.Check G.1 G.2 e6772 e6782 :=
  baseFull (.check_app e6764 e3028 e6781 e51 e6780 e51 e6782 (h15154 s) (.inl rfl) (h3297 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3028] rfl e6780 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15163 (s : Reads G) : Core.Check G.1 G.2 e6775 e6771 :=
  baseFull (.check_fvar 3 e6771 ⟨by decide, by decide⟩)

private theorem h15165 (s : Reads G) : Core.Check G.1 G.2 e6776 e3 :=
  baseFull (.check_app e6772 e6775 e6782 e6771 e3 e6771 e3 (h15162 s) (.inl rfl) (h15163 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6775] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15166 (s : Reads G) : Core.Check G.1 G.2 e6774 e3 :=
  baseFull (.check_pi e6771 e6773 e6776 e3 e3 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6775] rfl e6773 0 (by decide)) (h15136 s) (.inl rfl) (h15165 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15167 (s : Reads G) : Core.Check G.1 G.2 e6768 e3 :=
  baseFull (.check_pi e51 e6767 e6774 e39 e3 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e3013] rfl e6767 0 (by decide)) (h866 s) (.inl rfl) (h15166 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15168 (s : Reads G) : Core.Check G.1 G.2 e6716 e3 :=
  baseFull (.check_pi e51 e6715 e6768 e39 e3 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e2434] rfl e6715 0 (by decide)) (h866 s) (.inl rfl) (h15167 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15173 (s : Reads G) : Core.Check G.1 G.2 e6729 e6785 :=
  baseFull (.check_app e6705 e2434 e1104 e51 e1103 e51 e6785 (h15087 s) (.inl rfl) (h904 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2434] rfl e1103 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15175 (s : Reads G) : Core.Check G.1 G.2 e6739 e6786 :=
  baseFull (.check_app e6729 e3013 e6785 e51 e6784 e51 e6786 (h15173 s) (.inl rfl) (h3295 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e6784 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15176 (s : Reads G) : Core.Check G.1 G.2 e6744 e6738 :=
  baseFull (.check_fvar 3 e6738 ⟨by decide, by decide⟩)

private theorem h15178 (s : Reads G) : Core.Check G.1 G.2 e6745 e3 :=
  baseFull (.check_app e6739 e6744 e6786 e6738 e3 e6738 e3 (h15175 s) (.inl rfl) (h15176 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6744] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15179 (s : Reads G) : Core.Check G.1 G.2 e6746 e3 :=
  baseFull (.check_pi e6716 e6745 e6745 e3 e3 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6783] rfl e6745 0 (by decide)) (h15168 s) (.inl rfl) (h15178 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15180 (s : Reads G) : Core.Check G.1 G.2 e6747 e3 :=
  baseFull (.check_pi e6710 e6746 e6746 e3 e3 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6759] rfl e6746 0 (by decide)) (h15107 s) (.inl rfl) (h15179 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15181 (s : Reads G) : Core.Check G.1 G.2 e6743 e3 :=
  baseFull (.check_pi e6738 e6742 e6747 e3 e3 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6744] rfl e6742 0 (by decide)) (h15060 s) (.inl rfl) (h15180 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15182 (s : Reads G) : Core.Check G.1 G.2 e6735 e3 :=
  baseFull (.check_pi e51 e6734 e6743 e39 e3 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e3013] rfl e6734 0 (by decide)) (h866 s) (.inl rfl) (h15181 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15183 (s : Reads G) : Core.Check G.1 G.2 e6724 e3 :=
  baseFull (.check_pi e51 e6723 e6735 e39 e3 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e2434] rfl e6723 0 (by decide)) (h866 s) (.inl rfl) (h15182 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15184 (s : Reads G) : Core.Check G.1 G.2 e1130 e3 :=
  baseFull (.check_pi e1104 e1129 e6724 e39 e3 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6705] rfl e1129 0 (by decide)) (h14982 s) (.inl rfl) (h15183 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15353 (s : Reads G) : Core.Check G.1 G.2 e6878 e266 :=
  baseFull (.check_app e1097 e2818 e302 e51 e266 e51 e266 (h14973 s) (.inl rfl) (h2612 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2818] rfl e266 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15354 (s : Reads G) : Core.Check G.1 G.2 e6879 e40 :=
  baseFull (.check_app e6878 e3013 e266 e51 e40 e51 e40 (h15353 s) (.inl rfl) (h3295 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e40 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15356 (s : Reads G) : Core.Check G.1 G.2 e6880 e849 :=
  baseFull (.check_app e362 e6879 e3556 e40 e849 e40 e849 (h5121 s) (.inl rfl) (h15354 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6879] rfl e849 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15357 (s : Reads G) : Core.Check G.1 G.2 e6881 e3 :=
  baseFull (.check_app e6880 e44 e849 e40 e3 e40 e3 (h15356 s) (.inl rfl) (h666 s) (fun h => (h rfl).elim) (by exact plugCorrect [e44] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15372 (s : Reads G) : Core.Check G.1 G.2 e6882 e6892 :=
  baseFull (.check_app e6705 e2818 e1104 e51 e1103 e51 e6892 (h15087 s) (.inl rfl) (h2612 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2818] rfl e1103 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15378 (s : Reads G) : Core.Check G.1 G.2 e6883 e6893 :=
  baseFull (.check_app e6882 e3013 e6892 e51 e6891 e51 e6893 (h15372 s) (.inl rfl) (h3295 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e6891 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15379 (s : Reads G) : Core.Check G.1 G.2 e6886 e6881 :=
  baseFull (.check_fvar 4 e6881 ⟨by decide, by decide⟩)

private theorem h15381 (s : Reads G) : Core.Check G.1 G.2 e6887 e3 :=
  baseFull (.check_app e6883 e6886 e6893 e6881 e3 e6881 e3 (h15378 s) (.inl rfl) (h15379 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6886] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15382 (s : Reads G) : Core.Check G.1 G.2 e6885 e3 :=
  baseFull (.check_pi e6881 e6884 e6887 e3 e3 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6886] rfl e6884 0 (by decide)) (h15357 s) (.inl rfl) (h15381 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15384 (s : Reads G) : Core.Check G.1 G.2 e6833 e718 :=
  baseFull (.check_lam e51 e6832 e6885 e3 e3 e39 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e2818] rfl e6832 0 (by decide)) (h866 s) (.inl rfl) (h15382 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15400 (s : Reads G) : Core.Check G.1 G.2 e6834 e6900 :=
  baseFull (.check_app e963 e6833 e5632 e718 e187 e718 e6900 (h12107 s) (.inl rfl) (h15384 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6833] rfl e187 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15407 (s : Reads G) : Core.Check G.1 G.2 e6835 e6903 :=
  baseFull (.check_app e6834 e2434 e6900 e51 e6899 e51 e6903 (h15400 s) (.inl rfl) (h904 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2434] rfl e6899 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15409 (s : Reads G) : Core.Check G.1 G.2 e1142 e266 :=
  baseFull (.check_app e1097 e54 e302 e51 e266 e51 e266 (h14973 s) (.inl rfl) (h890 s) (fun h => (h rfl).elim) (by exact plugCorrect [e54] rfl e266 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15410 (s : Reads G) : Core.Check G.1 G.2 e6836 e40 :=
  baseFull (.check_app e1142 e3013 e266 e51 e40 e51 e40 (h15409 s) (.inl rfl) (h3295 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e40 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15412 (s : Reads G) : Core.Check G.1 G.2 e6837 e849 :=
  baseFull (.check_app e362 e6836 e3556 e40 e849 e40 e849 (h5121 s) (.inl rfl) (h15410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6836] rfl e849 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15413 (s : Reads G) : Core.Check G.1 G.2 e6838 e3 :=
  baseFull (.check_app e6837 e44 e849 e40 e3 e40 e3 (h15412 s) (.inl rfl) (h666 s) (fun h => (h rfl).elim) (by exact plugCorrect [e44] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15418 (s : Reads G) : Core.Check G.1 G.2 e6759 e6710 :=
  baseFull (.check_fvar 4 e6710 ⟨by decide, by decide⟩)

private theorem h15427 (s : Reads G) : Core.Check G.1 G.2 e6859 e6911 :=
  baseFull (.check_app e6759 e3013 e6710 e51 e6709 e51 e6911 (h15418 s) (.inl rfl) (h3295 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e6709 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15428 (s : Reads G) : Core.Check G.1 G.2 e6904 e6838 :=
  baseFull (.check_fvar 5 e6838 ⟨by decide, by decide⟩)

private theorem h15434 (s : Reads G) : Core.DefEq G.1 G.2 e1142 e1105 true :=
  baseFull (.defeq_app e1097 e54 e1097 e389 true true (fun h => (h rfl).elim) (fun _ => h5484 s) (.shape_const e1142 21 [] [e54] (Spine.spine_app _ e54 _ [] (Spine.spine_head e1097 (fun _ _ h => nomatch h))) s.elim76 (by rw [s.class76]; decide) (by rw [s.class76]; decide)) (.shape_const e1105 21 [] [e389] (Spine.spine_app _ e389 _ [] (Spine.spine_head e1097 (fun _ _ h => nomatch h))) s.elim76 (by rw [s.class76]; decide) (by rw [s.class76]; decide)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h15435 (s : Reads G) : Core.DefEq G.1 G.2 e6836 e6906 false :=
  baseFull (.defeq_app_ev e1142 e3013 e1105 e3013 e6836 e6906 false false (fun _ => relax (h15434 s) (by decide) (by decide)) (fun h => (h rfl).elim) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class4, s.class76, s.class0, s.class25, s.class9,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class4, s.class76, s.class0, s.class25, s.class9,Expr.fvb]⟩, (by simp [primitiveClass,s.class4, s.class76, s.class0, s.class25, s.class9]), (by simp [primitiveClass,s.class4, s.class76, s.class0, s.class25, s.class9])⟩ ⟨by decide,by decide,.inl rfl⟩)

private theorem h15440 (s : Reads G) : Core.DefEq G.1 G.2 e6837 e6907 false :=
  baseFull (.defeq_app e362 e6836 e362 e6906 false false (fun h => (h rfl).elim) (fun _ => h15435 s) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e40,e6836]) s.elim0 s.plain0) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e40,e6906]) s.elim0 s.plain0) ⟨by decide,by decide,.inl rfl⟩)

private theorem h15445 (s : Reads G) : Core.DefEq G.1 G.2 e6838 e6908 false :=
  baseFull (.defeq_app e6837 e44 e6907 e44 false false (fun _ => h15440 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e40,e6836,e44]) s.elim0 s.plain0) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e40,e6906,e44]) s.elim0 s.plain0) ⟨by decide,by decide,.inl rfl⟩)

private theorem h15448 (s : Reads G) : Core.Check G.1 G.2 e6905 e6912 :=
  baseFull (.check_app_open e6859 e6904 e6911 e6908 e6910 e6838 e6912 (h15427 s) (.inl rfl) (h15428 s) (fun _ => h15445 s) trivial (by exact plugCorrect [e6904] rfl e6910 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15452 (s : Reads G) : Core.Check G.1 G.2 e6861 e6913 :=
  baseFull (.check_lam e6838 e6860 e6905 e6912 e6910 e3 5 Level.zero (by decide) (by exact plugCorrect [e6904] rfl e6860 0 (by decide)) (h15413 s) (.inl rfl) (h15448 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15467 (s : Reads G) : Core.Red G.1 G.2 e6894 e6917 :=
  baseFull (.red_beta e51 e6832 e54 e6917 (by exact plugCorrect [e54] rfl e6832 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15479 (s : Reads G) : Core.DefEq G.1 G.2 e6914 e6706 true :=
  baseFull (.defeq_app e6705 e54 e6705 e389 true true (fun h => (h rfl).elim) (fun _ => h5484 s) (.shape_other _ e6705 [e54] (Spine.spine_app _ e54 _ [] (Spine.spine_head e6705 (fun _ _ h => nomatch h))) (by trivial)) (.shape_other _ e6705 [e389] (Spine.spine_app _ e389 _ [] (Spine.spine_head e6705 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h15484 (s : Reads G) : Core.DefEq G.1 G.2 e6915 e6909 true :=
  baseFull (.defeq_app e6914 e3013 e6706 e3013 true true (fun _ => h15479 s) (fun h => (h rfl).elim) (.shape_other _ e6705 [e54,e3013] (Spine.spine_app _ e3013 _ [e54] (Spine.spine_app _ e54 _ [] (Spine.spine_head e6705 (fun _ _ h => nomatch h)))) (by trivial)) (.shape_other _ e6705 [e389,e3013] (Spine.spine_app _ e3013 _ [e389] (Spine.spine_app _ e389 _ [] (Spine.spine_head e6705 (fun _ _ h => nomatch h)))) (by trivial)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h15489 (s : Reads G) : Core.DefEq G.1 G.2 e6919 e6920 true :=
  baseFull (.defeq_app e6915 e6918 e6909 e6918 true true (fun _ => h15484 s) (fun h => (h rfl).elim) (.shape_other _ e6705 [e54,e3013,e6918] (Spine.spine_app _ e6918 _ [e54,e3013] (Spine.spine_app _ e3013 _ [e54] (Spine.spine_app _ e54 _ [] (Spine.spine_head e6705 (fun _ _ h => nomatch h))))) (by trivial)) (.shape_other _ e6705 [e389,e3013,e6918] (Spine.spine_app _ e6918 _ [e389,e3013] (Spine.spine_app _ e3013 _ [e389] (Spine.spine_app _ e389 _ [] (Spine.spine_head e6705 (fun _ _ h => nomatch h))))) (by trivial)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h15490 (s : Reads G) : Core.DefEq G.1 G.2 e6917 e6913 true :=
  baseFull (.defeq_pi e6838 e6838 e6916 e6910 e6919 e6920 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6918] rfl e6916 0 (by decide)) (by exact plugCorrect [e6918] rfl e6910 0 (by decide)) (fun _ => h15489 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h15491 (s : Reads G) : Core.DefEq G.1 G.2 e6894 e6913 true :=
  baseFull (.defeq_red e6894 e6917 e6913 true true true (h15467 s) (fun _ => h15490 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15492 (s : Reads G) : Core.DefEq G.1 G.2 e6913 e6894 true :=
  baseFull (.defeq_symm e6913 e6894 true true (h15491 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15494 (s : Reads G) : Core.Check G.1 G.2 e6862 e6902 :=
  baseFull (.check_app e6835 e6861 e6903 e6894 e6902 e6913 e6902 (h15407 s) (.inl rfl) (h15452 s) (fun _ => h15492 s) (by exact plugCorrect [e6861] rfl e6902 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15629 (s : Reads G) : Core.Check G.1 G.2 e6921 e266 :=
  baseFull (.check_app e1097 e5115 e302 e51 e266 e51 e266 (h14973 s) (.inl rfl) (h10394 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5115] rfl e266 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15630 (s : Reads G) : Core.Check G.1 G.2 e6922 e40 :=
  baseFull (.check_app e6921 e3013 e266 e51 e40 e51 e40 (h15629 s) (.inl rfl) (h3295 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e40 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15632 (s : Reads G) : Core.Check G.1 G.2 e6923 e849 :=
  baseFull (.check_app e362 e6922 e3556 e40 e849 e40 e849 (h5121 s) (.inl rfl) (h15630 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6922] rfl e849 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15633 (s : Reads G) : Core.Check G.1 G.2 e6924 e3 :=
  baseFull (.check_app e6923 e44 e849 e40 e3 e40 e3 (h15632 s) (.inl rfl) (h666 s) (fun h => (h rfl).elim) (by exact plugCorrect [e44] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15649 (s : Reads G) : Core.Check G.1 G.2 e6986 e40 :=
  baseFull (.check_app e6921 e3141 e266 e51 e40 e51 e40 (h15629 s) (.inl rfl) (h3606 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3141] rfl e40 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15651 (s : Reads G) : Core.Check G.1 G.2 e6987 e849 :=
  baseFull (.check_app e362 e6986 e3556 e40 e849 e40 e849 (h5121 s) (.inl rfl) (h15649 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6986] rfl e849 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15652 (s : Reads G) : Core.Check G.1 G.2 e6988 e3 :=
  baseFull (.check_app e6987 e44 e849 e40 e3 e40 e3 (h15651 s) (.inl rfl) (h666 s) (fun h => (h rfl).elim) (by exact plugCorrect [e44] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15671 (s : Reads G) : Core.Check G.1 G.2 e6928 e6995 :=
  baseFull (.check_app e6705 e5115 e1104 e51 e1103 e51 e6995 (h15087 s) (.inl rfl) (h10394 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5115] rfl e1103 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15674 (s : Reads G) : Core.Check G.1 G.2 e6989 e6996 :=
  baseFull (.check_app e6928 e3141 e6995 e51 e6994 e51 e6996 (h15671 s) (.inl rfl) (h3606 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3141] rfl e6994 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15675 (s : Reads G) : Core.Check G.1 G.2 e6992 e6988 :=
  baseFull (.check_fvar 8 e6988 ⟨by decide, by decide⟩)

private theorem h15677 (s : Reads G) : Core.Check G.1 G.2 e6993 e3 :=
  baseFull (.check_app e6989 e6992 e6996 e6988 e3 e6988 e3 (h15674 s) (.inl rfl) (h15675 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6992] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15678 (s : Reads G) : Core.Check G.1 G.2 e6991 e3 :=
  baseFull (.check_pi e6988 e6990 e6993 e3 e3 8 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6992] rfl e6990 0 (by decide)) (h15652 s) (.inl rfl) (h15677 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15680 (s : Reads G) : Core.Check G.1 G.2 e6932 e718 :=
  baseFull (.check_lam e51 e6931 e6991 e3 e3 e39 7 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e3141] rfl e6931 0 (by decide)) (h866 s) (.inl rfl) (h15678 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15696 (s : Reads G) : Core.Check G.1 G.2 e6933 e7003 :=
  baseFull (.check_app e963 e6932 e5632 e718 e187 e718 e7003 (h12107 s) (.inl rfl) (h15680 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6932] rfl e187 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15703 (s : Reads G) : Core.Check G.1 G.2 e6934 e7006 :=
  baseFull (.check_app e6933 e3013 e7003 e51 e7002 e51 e7006 (h15696 s) (.inl rfl) (h3295 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3013] rfl e7002 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15705 (s : Reads G) : Core.Check G.1 G.2 e6935 e40 :=
  baseFull (.check_app e6921 e54 e266 e51 e40 e51 e40 (h15629 s) (.inl rfl) (h890 s) (fun h => (h rfl).elim) (by exact plugCorrect [e54] rfl e40 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15707 (s : Reads G) : Core.Check G.1 G.2 e6936 e849 :=
  baseFull (.check_app e362 e6935 e3556 e40 e849 e40 e849 (h5121 s) (.inl rfl) (h15705 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6935] rfl e849 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15708 (s : Reads G) : Core.Check G.1 G.2 e6937 e3 :=
  baseFull (.check_app e6936 e44 e849 e40 e3 e40 e3 (h15707 s) (.inl rfl) (h666 s) (fun h => (h rfl).elim) (by exact plugCorrect [e44] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15759 (s : Reads G) : Core.Check G.1 G.2 e1170 e7031 :=
  baseFull (.check_const 156 1 0 [Level.zero] e881 e7031 rfl s.c78 (by lv) ⟨by decide, by decide⟩)

private theorem h15766 (s : Reads G) : Core.Check G.1 G.2 e6938 e7032 :=
  baseFull (.check_app e6928 e54 e6995 e51 e6994 e51 e7032 (h15671 s) (.inl rfl) (h890 s) (fun h => (h rfl).elim) (by exact plugCorrect [e54] rfl e6994 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15767 (s : Reads G) : Core.Check G.1 G.2 e7007 e6937 :=
  baseFull (.check_fvar 7 e6937 ⟨by decide, by decide⟩)

private theorem h15769 (s : Reads G) : Core.Check G.1 G.2 e7008 e3 :=
  baseFull (.check_app e6938 e7007 e7032 e6937 e3 e6937 e3 (h15766 s) (.inl rfl) (h15767 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7007] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15774 (s : Reads G) : Core.Check G.1 G.2 e7009 e7033 :=
  baseFull (.check_app e1170 e7008 e7031 e3 e880 e3 e7033 (h15759 s) (.inl rfl) (h15769 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7008] rfl e880 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15789 (s : Reads G) : Core.Check G.1 G.2 e1175 e7045 :=
  baseFull (.check_const 953 2 0 [Level.zero,(Level.succ Level.zero)] e900 e7045 rfl s.c79 (by lv) ⟨by decide, by decide⟩)

private theorem h15820 (s : Reads G) : Core.Check G.1 G.2 e1176 e7057 :=
  baseFull (.check_app e1175 e40 e7045 e39 e7044 e39 e7057 (h15789 s) (.inl rfl) (h641 s) (fun h => (h rfl).elim) (by exact plugCorrect [e40] rfl e7044 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15848 (s : Reads G) : Core.Check G.1 G.2 e6941 e7065 :=
  baseFull (.check_app e1176 e6935 e7057 e40 e7056 e40 e7065 (h15820 s) (.inl rfl) (h15705 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6935] rfl e7056 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15867 (s : Reads G) : Core.Check G.1 G.2 e7066 e40 :=
  baseFull (.check_fvar 8 e40 ⟨by decide, by decide⟩)

private theorem h15869 (s : Reads G) : Core.Check G.1 G.2 e7067 e3 :=
  baseFull (.check_app e6936 e7066 e849 e40 e3 e40 e3 (h15707 s) (.inl rfl) (h15867 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7066] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15879 (s : Reads G) : Core.Check G.1 G.2 e1183 e849 :=
  baseFull (.check_app e362 e44 e3556 e40 e849 e40 e849 (h5121 s) (.inl rfl) (h666 s) (fun h => (h rfl).elim) (by exact plugCorrect [e44] rfl e849 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15880 (s : Reads G) : Core.Check G.1 G.2 e7068 e3 :=
  baseFull (.check_app e1183 e7066 e849 e40 e3 e40 e3 (h15879 s) (.inl rfl) (h15867 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7066] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15886 (s : Reads G) : Core.Check G.1 G.2 e1185 e7081 :=
  baseFull (.check_const 173 1 0 [Level.zero] e917 e7081 rfl s.c80 (by lv) ⟨by decide, by decide⟩)

private theorem h15891 (s : Reads G) : Core.Check G.1 G.2 e6943 e7082 :=
  baseFull (.check_app e1185 e6937 e7081 e3 e7080 e3 e7082 (h15886 s) (.inl rfl) (h15708 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6937] rfl e7080 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15893 (s : Reads G) : Core.Check G.1 G.2 e7010 e7079 :=
  baseFull (.check_app e6943 e7007 e7082 e6937 e7079 e6937 e7079 (h15891 s) (.inl rfl) (h15767 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7007] rfl e7079 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15898 (s : Reads G) : Core.Check G.1 G.2 e7069 e7083 :=
  baseFull (.check_app e7010 e7067 e7079 e3 e914 e3 e7083 (h15893 s) (.inl rfl) (h15869 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7067] rfl e914 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15899 (s : Reads G) : Core.Check G.1 G.2 e7074 e7067 :=
  baseFull (.check_fvar 9 e7067 ⟨by decide, by decide⟩)

private theorem h15901 (s : Reads G) : Core.Check G.1 G.2 e7075 e3 :=
  baseFull (.check_app e7069 e7074 e7083 e7067 e3 e7067 e3 (h15898 s) (.inl rfl) (h15899 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7074] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15903 (s : Reads G) : Core.Check G.1 G.2 e7076 e3 :=
  baseFull (.check_pi e7075 e606 e606 e3 e3 10 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e7084] rfl e606 0 (by decide)) (h15901 s) (.inl rfl) (h6975 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15904 (s : Reads G) : Core.Check G.1 G.2 e7077 e3 :=
  baseFull (.check_pi e7068 e7076 e7076 e3 e3 10 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e7078] rfl e7076 0 (by decide)) (h15880 s) (.inl rfl) (h15903 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15906 (s : Reads G) : Core.Check G.1 G.2 e7073 e7083 :=
  baseFull (.check_lam e7067 e7072 e7077 e3 e3 e3 9 Level.zero (by decide) (by exact plugCorrect [e7074] rfl e7072 0 (by decide)) (h15869 s) (.inl rfl) (h15904 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15912 (s : Reads G) : Core.Check G.1 G.2 e7016 e7059 :=
  baseFull (.check_lam e40 e7015 e7073 e7083 e7058 e39 8 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e7066] rfl e7015 0 (by decide)) (h641 s) (.inl rfl) (h15906 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15929 (s : Reads G) : Core.Check G.1 G.2 e7017 e7091 :=
  baseFull (.check_app e6941 e7016 e7065 e7059 e7064 e7059 e7091 (h15848 s) (.inl rfl) (h15912 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7016] rfl e7064 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15939 (s : Reads G) : Core.Check G.1 G.2 e7018 e7095 :=
  baseFull (.check_app e7017 e44 e7091 e40 e7090 e40 e7095 (h15929 s) (.inl rfl) (h666 s) (fun h => (h rfl).elim) (by exact plugCorrect [e44] rfl e7090 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15944 (s : Reads G) : Core.Check G.1 G.2 e7019 e7097 :=
  baseFull (.check_app e7018 e7007 e7095 e6937 e7094 e6937 e7097 (h15939 s) (.inl rfl) (h15767 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7007] rfl e7094 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15946 (s : Reads G) : Core.Check G.1 G.2 e6955 e3 :=
  baseFull (.check_app e1183 e6935 e849 e40 e3 e40 e3 (h15879 s) (.inl rfl) (h15705 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6935] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15953 (s : Reads G) : Core.Check G.1 G.2 e6957 e3 :=
  baseFull (.check_app e6936 e6935 e849 e40 e3 e40 e3 (h15707 s) (.inl rfl) (h15705 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6935] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15958 (s : Reads G) : Core.Check G.1 G.2 e7020 e7101 :=
  baseFull (.check_app e7010 e6957 e7079 e3 e914 e3 e7101 (h15893 s) (.inl rfl) (h15953 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6957] rfl e914 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15963 (s : Reads G) : Core.Check G.1 G.2 e6959 e6957 :=
  baseFull (.check_app e873 e6935 e3572 e40 e3571 e40 e6957 (h10873 s) (.inl rfl) (h15705 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6935] rfl e3571 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15965 (s : Reads G) : Core.Check G.1 G.2 e7021 e3 :=
  baseFull (.check_app e7020 e6959 e7101 e6957 e3 e6957 e3 (h15958 s) (.inl rfl) (h15963 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6959] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15967 (s : Reads G) : Core.Check G.1 G.2 e7022 e3 :=
  baseFull (.check_pi e7021 e606 e606 e3 e3 8 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e7102] rfl e606 0 (by decide)) (h15965 s) (.inl rfl) (h6975 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15972 (s : Reads G) : Core.Check G.1 G.2 e7023 e7103 :=
  baseFull (.check_app e1170 e7022 e7031 e3 e880 e3 e7103 (h15759 s) (.inl rfl) (h15967 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7022] rfl e880 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15983 (s : Reads G) : Core.Check G.1 G.2 e1213 e7110 :=
  baseFull (.check_const 192 1 0 [(Level.succ Level.zero)] e1059 e7110 rfl s.c90 (by lv) ⟨by decide, by decide⟩)

private theorem h15994 (s : Reads G) : Core.Check G.1 G.2 e1214 e7114 :=
  baseFull (.check_app e1213 e40 e7110 e39 e7109 e39 e7114 (h15983 s) (.inl rfl) (h641 s) (fun h => (h rfl).elim) (by exact plugCorrect [e40] rfl e7109 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15996 (s : Reads G) : Core.Check G.1 G.2 e1215 e1088 :=
  baseFull (.check_const 952 0 0 [] e1088 e1088 rfl s.c91 (by lv) ⟨by decide, by decide⟩)

private theorem h16014 (s : Reads G) : Core.Check G.1 G.2 e1216 e7122 :=
  baseFull (.check_app e1214 e1215 e7114 e1088 e7113 e1088 e7122 (h15994 s) (.inl rfl) (h15996 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1215] rfl e7113 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16029 (s : Reads G) : Core.Check G.1 G.2 e1217 e7129 :=
  baseFull (.check_app e1216 e44 e7122 e40 e7121 e40 e7129 (h16014 s) (.inl rfl) (h666 s) (fun h => (h rfl).elim) (by exact plugCorrect [e44] rfl e7121 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16039 (s : Reads G) : Core.Check G.1 G.2 e1218 e7134 :=
  baseFull (.check_app e1217 e42 e7129 e40 e7128 e40 e7134 (h16029 s) (.inl rfl) (h662 s) (fun h => (h rfl).elim) (by exact plugCorrect [e42] rfl e7128 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16040 (s : Reads G) : Core.Check G.1 G.2 e7098 e6955 :=
  baseFull (.check_fvar 8 e6955 ⟨by decide, by decide⟩)

private theorem h16054 (s : Reads G) : Core.Red G.1 G.2 e7135 e7140 :=
  baseFull (.red_beta e51 e847 e5115 e7140 (by exact plugCorrect [e5115] rfl e847 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16055 (s : Reads G) : Core.Red G.1 G.2 e7136 e7141 :=
  baseFull (.red_app e7135 e7140 e54 (h16054 s) ⟨by decide, by decide⟩)

private theorem h16058 (s : Reads G) : Core.Red G.1 G.2 e7141 e7142 :=
  baseFull (.red_beta e51 e7139 e54 e7142 (by exact plugCorrect [e54] rfl e7139 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16059 (s : Reads G) : Core.Red G.1 G.2 e7136 e7142 :=
  baseFull (.red_trans e7136 e7141 e7142 (h16055 s) (h16058 s) ⟨by decide, by decide⟩)

private theorem h16060 (s : Reads G) : Core.Red G.1 G.2 e7137 e7143 :=
  baseFull (.red_app e304 e5776 e5115 (h12594 s) ⟨by decide, by decide⟩)

private theorem h16061 (s : Reads G) : Core.Red G.1 G.2 e7138 e7144 :=
  baseFull (.red_app e7137 e7143 e844 (h16060 s) ⟨by decide, by decide⟩)

private theorem h16062 (s : Reads G) : Core.Red G.1 G.2 e7142 e7145 :=
  baseFull (.red_app e7138 e7144 e54 (h16061 s) ⟨by decide, by decide⟩)

private theorem h16063 (s : Reads G) : Core.Red G.1 G.2 e7143 e7146 :=
  baseFull (.red_app e5776 e5785 e5115 (h12605 s) ⟨by decide, by decide⟩)

private theorem h16070 (s : Reads G) : Core.Red G.1 G.2 e7146 e7150 :=
  baseFull (.red_beta e51 e5784 e5115 e7150 (by exact plugCorrect [e5115] rfl e5784 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16071 (s : Reads G) : Core.Red G.1 G.2 e7143 e7150 :=
  baseFull (.red_trans e7143 e7146 e7150 (h16063 s) (h16070 s) ⟨by decide, by decide⟩)

private theorem h16072 (s : Reads G) : Core.Red G.1 G.2 e7144 e7151 :=
  baseFull (.red_app e7143 e7150 e844 (h16071 s) ⟨by decide, by decide⟩)

private theorem h16078 (s : Reads G) : Core.Red G.1 G.2 e7151 e7153 :=
  baseFull (.red_beta e3397 e7149 e844 e7153 (by exact plugCorrect [e844] rfl e7149 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16079 (s : Reads G) : Core.Red G.1 G.2 e7144 e7153 :=
  baseFull (.red_trans e7144 e7151 e7153 (h16072 s) (h16078 s) ⟨by decide, by decide⟩)

private theorem h16080 (s : Reads G) : Core.Red G.1 G.2 e7145 e7154 :=
  baseFull (.red_app e7144 e7153 e54 (h16079 s) ⟨by decide, by decide⟩)

private theorem h16081 (s : Reads G) : Core.Red G.1 G.2 e7147 e7155 :=
  baseFull (.red_app e5780 e5844 e5115 (h12697 s) ⟨by decide, by decide⟩)

private theorem h16082 (s : Reads G) : Core.Red G.1 G.2 e7152 e7156 :=
  baseFull (.red_app e7147 e7155 e844 (h16081 s) ⟨by decide, by decide⟩)

private theorem h16083 (s : Reads G) : Core.Red G.1 G.2 e7155 e7157 :=
  baseFull (.red_app e5844 e5869 e5115 (h12745 s) ⟨by decide, by decide⟩)

private theorem h16087 (s : Reads G) : Core.Red G.1 G.2 e7157 e7159 :=
  baseFull (.red_beta e51 e5868 e5115 e7159 (by exact plugCorrect [e5115] rfl e5868 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16088 (s : Reads G) : Core.Red G.1 G.2 e7155 e7159 :=
  baseFull (.red_trans e7155 e7157 e7159 (h16083 s) (h16087 s) ⟨by decide, by decide⟩)

private theorem h16089 (s : Reads G) : Core.Red G.1 G.2 e7156 e7160 :=
  baseFull (.red_app e7155 e7159 e844 (h16088 s) ⟨by decide, by decide⟩)

private theorem h16114 (s : Reads G) : Core.Red G.1 G.2 e7160 e7173 :=
  baseFull (.red_beta e3397 e7158 e844 e7173 (by exact plugCorrect [e844] rfl e7158 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16128 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e5114 true :=
  baseFull (.stuck_fvar e5114 e51 6 [] (by decide) (Spine.spine_head e5114 (fun _ _ h => nomatch h)))

private theorem h16129 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e5115 false :=
  baseFull (.stuck_succ 2 e5114 e5114 true (by decide) s.class9 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h16128 s))

private theorem h16130 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e5115 e5114 :=
  baseFull (.nat_safe_stuck e57 e5114 (h16129 s) ⟨by decide, by decide⟩)

private theorem h16131 (s : Reads G) : Core.Red G.1 G.2 e7173 e7176 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e5850) (z := e7164) (s := e7171) (mj := e5115) (ts := []) (x := e5114) (safe := e5114) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h16130 s)

private theorem h16132 (s : Reads G) : Core.Red G.1 G.2 e7174 e7177 :=
  baseFull (.red_app e5896 e5911 e7164 (h12832 s) ⟨by decide, by decide⟩)

private theorem h16147 (s : Reads G) : Core.Red G.1 G.2 e7177 e7182 :=
  baseFull (.red_beta e5900 e5910 e7164 e7182 (by exact plugCorrect [e7164] rfl e5910 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16148 (s : Reads G) : Core.Red G.1 G.2 e7174 e7182 :=
  baseFull (.red_trans e7174 e7177 e7182 (h16132 s) (h16147 s) ⟨by decide, by decide⟩)

private theorem h16149 (s : Reads G) : Core.Red G.1 G.2 e7175 e7183 :=
  baseFull (.red_app e7174 e7182 e7171 (h16148 s) ⟨by decide, by decide⟩)

private theorem h16160 (s : Reads G) : Core.Red G.1 G.2 e7183 e7187 :=
  baseFull (.red_beta e5904 e7181 e7171 e7187 (by exact plugCorrect [e7171] rfl e7181 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16161 (s : Reads G) : Core.Red G.1 G.2 e7175 e7187 :=
  baseFull (.red_trans e7175 e7183 e7187 (h16149 s) (h16160 s) ⟨by decide, by decide⟩)

private theorem h16162 (s : Reads G) : Core.Red G.1 G.2 e7176 e7188 :=
  baseFull (.red_app e7175 e7187 e5114 (h16161 s) ⟨by decide, by decide⟩)

private theorem h16168 (s : Reads G) : Core.Red G.1 G.2 e7188 e7191 :=
  baseFull (.red_beta e51 e7186 e5114 e7191 (by exact plugCorrect [e5114] rfl e7186 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16193 (s : Reads G) : Core.Red G.1 G.2 e7189 e7203 :=
  baseFull (.red_beta e51 e7170 e5114 e7203 (by exact plugCorrect [e5114] rfl e7170 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16194 (s : Reads G) : Core.Red G.1 G.2 e7191 e7204 :=
  baseFull (.red_app e7189 e7203 e7190 (h16193 s) ⟨by decide, by decide⟩)

private theorem h16202 (s : Reads G) : Core.Red G.1 G.2 e7204 e7207 :=
  baseFull (.red_beta e7195 e7202 e7190 e7207 (by exact plugCorrect [e7190] rfl e7202 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16203 (s : Reads G) : Core.Red G.1 G.2 e7191 e7207 :=
  baseFull (.red_trans e7191 e7204 e7207 (h16194 s) (h16202 s) ⟨by decide, by decide⟩)

private theorem h16204 (s : Reads G) : Core.Red G.1 G.2 e7188 e7207 :=
  baseFull (.red_trans e7188 e7191 e7207 (h16168 s) (h16203 s) ⟨by decide, by decide⟩)

private theorem h16205 (s : Reads G) : Core.Red G.1 G.2 e7176 e7207 :=
  baseFull (.red_trans e7176 e7188 e7207 (h16162 s) (h16204 s) ⟨by decide, by decide⟩)

private theorem h16206 (s : Reads G) : Core.Red G.1 G.2 e7173 e7207 :=
  baseFull (.red_trans e7173 e7176 e7207 (h16131 s) (h16205 s) ⟨by decide, by decide⟩)

private theorem h16207 (s : Reads G) : Core.Red G.1 G.2 e7160 e7207 :=
  baseFull (.red_trans e7160 e7173 e7207 (h16114 s) (h16206 s) ⟨by decide, by decide⟩)

private theorem h16208 (s : Reads G) : Core.Red G.1 G.2 e7156 e7207 :=
  baseFull (.red_trans e7156 e7160 e7207 (h16089 s) (h16207 s) ⟨by decide, by decide⟩)

private theorem h16209 (s : Reads G) : Core.Red G.1 G.2 e7152 e7207 :=
  baseFull (.red_trans e7152 e7156 e7207 (h16082 s) (h16208 s) ⟨by decide, by decide⟩)

private theorem h16216 (s : Reads G) : Core.Red G.1 G.2 e7153 e7205 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e7152 e7207 e7205 (.inr (h16209 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e7196,e7195,e7205,e7190],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e7196,e7195,e7205,e7190],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h16217 (s : Reads G) : Core.Red G.1 G.2 e7154 e7208 :=
  baseFull (.red_app e7153 e7205 e54 (h16216 s) ⟨by decide, by decide⟩)

private theorem h16219 (s : Reads G) : Core.Red G.1 G.2 e844 e843 :=
  baseFull (.red_delta 20 0 0 [] e843 e271 e843 rfl s.plain75 s.elim75 s.v75 s.c75 (by lv) ⟨by decide, by decide⟩)

private theorem h16220 (s : Reads G) : Core.Red G.1 G.2 e7199 e7209 :=
  baseFull (.red_app e844 e843 e5115 (h16219 s) ⟨by decide, by decide⟩)

private theorem h16221 (s : Reads G) : Core.Red G.1 G.2 e7205 e7210 :=
  baseFull (.red_app e7199 e7209 e7190 (h16220 s) ⟨by decide, by decide⟩)

private theorem h16222 (s : Reads G) : Core.Red G.1 G.2 e7208 e7211 :=
  baseFull (.red_app e7205 e7210 e54 (h16221 s) ⟨by decide, by decide⟩)

private theorem h16242 (s : Reads G) : Core.Red G.1 G.2 e7209 e7220 :=
  baseFull (.red_beta e51 e842 e5115 e7220 (by exact plugCorrect [e5115] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16243 (s : Reads G) : Core.Red G.1 G.2 e7210 e7221 :=
  baseFull (.red_app e7209 e7220 e7190 (h16242 s) ⟨by decide, by decide⟩)

private theorem h16249 (s : Reads G) : Core.Red G.1 G.2 e7221 e7223 :=
  baseFull (.red_beta e7212 e7219 e7190 e7223 (by exact plugCorrect [e7190] rfl e7219 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16250 (s : Reads G) : Core.Red G.1 G.2 e7210 e7223 :=
  baseFull (.red_trans e7210 e7221 e7223 (h16243 s) (h16249 s) ⟨by decide, by decide⟩)

private theorem h16251 (s : Reads G) : Core.Red G.1 G.2 e7211 e7224 :=
  baseFull (.red_app e7210 e7223 e54 (h16250 s) ⟨by decide, by decide⟩)

private theorem h16262 (s : Reads G) : Core.Red G.1 G.2 e7224 e7229 :=
  baseFull (.red_beta e51 e7222 e54 e7229 (by exact plugCorrect [e54] rfl e7222 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16263 (s : Reads G) : Core.Red G.1 G.2 e7211 e7229 :=
  baseFull (.red_trans e7211 e7224 e7229 (h16251 s) (h16262 s) ⟨by decide, by decide⟩)

private theorem h16285 (s : Reads G) : Core.Red G.1 G.2 e832 e7244 :=
  baseFull (.red_delta 19 1 0 [(Level.succ Level.zero)] e831 e810 e7244 rfl s.plain74 s.elim74 s.v74 s.c74 (by lv) ⟨by decide, by decide⟩)

private theorem h16286 (s : Reads G) : Core.Red G.1 G.2 e833 e7245 :=
  baseFull (.red_app e832 e7244 e276 (h16285 s) ⟨by decide, by decide⟩)

private theorem h16287 (s : Reads G) : Core.Red G.1 G.2 e7213 e7246 :=
  baseFull (.red_app e833 e7245 e5115 (h16286 s) ⟨by decide, by decide⟩)

private theorem h16288 (s : Reads G) : Core.Red G.1 G.2 e7225 e7247 :=
  baseFull (.red_app e7213 e7246 e54 (h16287 s) ⟨by decide, by decide⟩)

private theorem h16289 (s : Reads G) : Core.Red G.1 G.2 e7226 e7248 :=
  baseFull (.red_app e7225 e7247 e836 (h16288 s) ⟨by decide, by decide⟩)

private theorem h16290 (s : Reads G) : Core.Red G.1 G.2 e7227 e7249 :=
  baseFull (.red_app e7226 e7248 e289 (h16289 s) ⟨by decide, by decide⟩)

private theorem h16291 (s : Reads G) : Core.Red G.1 G.2 e7228 e7250 :=
  baseFull (.red_app e7227 e7249 e296 (h16290 s) ⟨by decide, by decide⟩)

private theorem h16292 (s : Reads G) : Core.Red G.1 G.2 e7229 e7251 :=
  baseFull (.red_app e7228 e7250 e7190 (h16291 s) ⟨by decide, by decide⟩)

private theorem h16317 (s : Reads G) : Core.Red G.1 G.2 e7245 e7266 :=
  baseFull (.red_beta e3228 e7243 e276 e7266 (by exact plugCorrect [e276] rfl e7243 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16318 (s : Reads G) : Core.Red G.1 G.2 e7246 e7267 :=
  baseFull (.red_app e7245 e7266 e5115 (h16317 s) ⟨by decide, by decide⟩)

private theorem h16333 (s : Reads G) : Core.Red G.1 G.2 e7267 e7274 :=
  baseFull (.red_beta e51 e7265 e5115 e7274 (by exact plugCorrect [e5115] rfl e7265 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16334 (s : Reads G) : Core.Red G.1 G.2 e7246 e7274 :=
  baseFull (.red_trans e7246 e7267 e7274 (h16318 s) (h16333 s) ⟨by decide, by decide⟩)

private theorem h16335 (s : Reads G) : Core.Red G.1 G.2 e7247 e7275 :=
  baseFull (.red_app e7246 e7274 e54 (h16334 s) ⟨by decide, by decide⟩)

private theorem h16363 (s : Reads G) : Core.Red G.1 G.2 e7275 e7288 :=
  baseFull (.red_beta e51 e7273 e54 e7288 (by exact plugCorrect [e54] rfl e7273 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16364 (s : Reads G) : Core.Red G.1 G.2 e7247 e7288 :=
  baseFull (.red_trans e7247 e7275 e7288 (h16335 s) (h16363 s) ⟨by decide, by decide⟩)

private theorem h16365 (s : Reads G) : Core.Red G.1 G.2 e7248 e7289 :=
  baseFull (.red_app e7247 e7288 e836 (h16364 s) ⟨by decide, by decide⟩)

private theorem h16378 (s : Reads G) : Core.Red G.1 G.2 e7289 e7294 :=
  baseFull (.red_beta e5180 e7287 e836 e7294 (by exact plugCorrect [e836] rfl e7287 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16379 (s : Reads G) : Core.Red G.1 G.2 e7248 e7294 :=
  baseFull (.red_trans e7248 e7289 e7294 (h16365 s) (h16378 s) ⟨by decide, by decide⟩)

private theorem h16380 (s : Reads G) : Core.Red G.1 G.2 e7249 e7295 :=
  baseFull (.red_app e7248 e7294 e289 (h16379 s) ⟨by decide, by decide⟩)

private theorem h16388 (s : Reads G) : Core.Red G.1 G.2 e7295 e7300 :=
  baseFull (.red_beta e3239 e7293 e289 e7300 (by exact plugCorrect [e289] rfl e7293 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16389 (s : Reads G) : Core.Red G.1 G.2 e7249 e7300 :=
  baseFull (.red_trans e7249 e7295 e7300 (h16380 s) (h16388 s) ⟨by decide, by decide⟩)

private theorem h16390 (s : Reads G) : Core.Red G.1 G.2 e7250 e7301 :=
  baseFull (.red_app e7249 e7300 e296 (h16389 s) ⟨by decide, by decide⟩)

private theorem h16396 (s : Reads G) : Core.Red G.1 G.2 e7301 e7304 :=
  baseFull (.red_beta e3243 e7299 e296 e7304 (by exact plugCorrect [e296] rfl e7299 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16397 (s : Reads G) : Core.Red G.1 G.2 e7250 e7304 :=
  baseFull (.red_trans e7250 e7301 e7304 (h16390 s) (h16396 s) ⟨by decide, by decide⟩)

private theorem h16398 (s : Reads G) : Core.Red G.1 G.2 e7251 e7305 :=
  baseFull (.red_app e7250 e7304 e7190 (h16397 s) ⟨by decide, by decide⟩)

private theorem h16399 (s : Reads G) : Core.Red G.1 G.2 e7278 e7306 :=
  baseFull (.red_app e5963 e6082 e7277 (h13183 s) ⟨by decide, by decide⟩)

private theorem h16400 (s : Reads G) : Core.Red G.1 G.2 e7279 e7307 :=
  baseFull (.red_app e7278 e7306 e5115 (h16399 s) ⟨by decide, by decide⟩)

private theorem h16401 (s : Reads G) : Core.Red G.1 G.2 e7291 e7308 :=
  baseFull (.red_app e7279 e7307 e7290 (h16400 s) ⟨by decide, by decide⟩)

private theorem h16402 (s : Reads G) : Core.Red G.1 G.2 e7304 e7309 :=
  baseFull (.red_app e7291 e7308 e7303 (h16401 s) ⟨by decide, by decide⟩)

private theorem h16403 (s : Reads G) : Core.Red G.1 G.2 e7305 e7310 :=
  baseFull (.red_app e7304 e7309 e7190 (h16402 s) ⟨by decide, by decide⟩)

private theorem h16431 (s : Reads G) : Core.Red G.1 G.2 e7306 e7323 :=
  baseFull (.red_beta e3208 e6081 e7277 e7323 (by exact plugCorrect [e7277] rfl e6081 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16432 (s : Reads G) : Core.Red G.1 G.2 e7307 e7324 :=
  baseFull (.red_app e7306 e7323 e5115 (h16431 s) ⟨by decide, by decide⟩)

private theorem h16439 (s : Reads G) : Core.Red G.1 G.2 e7324 e7327 :=
  baseFull (.red_beta e51 e7322 e5115 e7327 (by exact plugCorrect [e5115] rfl e7322 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16440 (s : Reads G) : Core.Red G.1 G.2 e7307 e7327 :=
  baseFull (.red_trans e7307 e7324 e7327 (h16432 s) (h16439 s) ⟨by decide, by decide⟩)

private theorem h16441 (s : Reads G) : Core.Red G.1 G.2 e7308 e7328 :=
  baseFull (.red_app e7307 e7327 e7290 (h16440 s) ⟨by decide, by decide⟩)

private theorem h16452 (s : Reads G) : Core.Red G.1 G.2 e7328 e7332 :=
  baseFull (.red_beta e7311 e7326 e7290 e7332 (by exact plugCorrect [e7290] rfl e7326 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16453 (s : Reads G) : Core.Red G.1 G.2 e7308 e7332 :=
  baseFull (.red_trans e7308 e7328 e7332 (h16441 s) (h16452 s) ⟨by decide, by decide⟩)

private theorem h16454 (s : Reads G) : Core.Red G.1 G.2 e7309 e7333 :=
  baseFull (.red_app e7308 e7332 e7303 (h16453 s) ⟨by decide, by decide⟩)

private theorem h16467 (s : Reads G) : Core.Red G.1 G.2 e7333 e7338 :=
  baseFull (.red_beta e7313 e7331 e7303 e7338 (by exact plugCorrect [e7303] rfl e7331 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16480 (s : Reads G) : Core.Red G.1 G.2 e7338 e7342 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e7277) (z := e7290) (s := e7336) (mj := e5115) (ts := []) (x := e5114) (safe := e5114) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h16130 s)

private theorem h16501 (s : Reads G) : Core.Red G.1 G.2 e7339 e7352 :=
  baseFull (.red_beta e3208 e5894 e7277 e7352 (by exact plugCorrect [e7277] rfl e5894 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16502 (s : Reads G) : Core.Red G.1 G.2 e7340 e7353 :=
  baseFull (.red_app e7339 e7352 e7290 (h16501 s) ⟨by decide, by decide⟩)

private theorem h16516 (s : Reads G) : Core.Red G.1 G.2 e7353 e7358 :=
  baseFull (.red_beta e7311 e7351 e7290 e7358 (by exact plugCorrect [e7290] rfl e7351 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16517 (s : Reads G) : Core.Red G.1 G.2 e7340 e7358 :=
  baseFull (.red_trans e7340 e7353 e7358 (h16502 s) (h16516 s) ⟨by decide, by decide⟩)

private theorem h16518 (s : Reads G) : Core.Red G.1 G.2 e7341 e7359 :=
  baseFull (.red_app e7340 e7358 e7336 (h16517 s) ⟨by decide, by decide⟩)

private theorem h16529 (s : Reads G) : Core.Red G.1 G.2 e7359 e7363 :=
  baseFull (.red_beta e7345 e7357 e7336 e7363 (by exact plugCorrect [e7336] rfl e7357 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16530 (s : Reads G) : Core.Red G.1 G.2 e7341 e7363 :=
  baseFull (.red_trans e7341 e7359 e7363 (h16518 s) (h16529 s) ⟨by decide, by decide⟩)

private theorem h16531 (s : Reads G) : Core.Red G.1 G.2 e7342 e7364 :=
  baseFull (.red_app e7341 e7363 e5114 (h16530 s) ⟨by decide, by decide⟩)

private theorem h16537 (s : Reads G) : Core.Red G.1 G.2 e7364 e7367 :=
  baseFull (.red_beta e51 e7362 e5114 e7367 (by exact plugCorrect [e5114] rfl e7362 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16543 (s : Reads G) : Core.Red G.1 G.2 e7365 e7370 :=
  baseFull (.red_beta e51 e7335 e5114 e7370 (by exact plugCorrect [e5114] rfl e7335 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16544 (s : Reads G) : Core.Red G.1 G.2 e7367 e7371 :=
  baseFull (.red_app e7365 e7370 e7366 (h16543 s) ⟨by decide, by decide⟩)

private theorem h16546 (s : Reads G) : Core.Red G.1 G.2 e7371 e7369 :=
  baseFull (.red_beta e7368 e7369 e7366 e7369 (by exact plugCorrect [e7366] rfl e7369 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16562 (s : Reads G) : Core.Red G.1 G.2 e7369 e7382 :=
  baseFull (.red_beta e51 e7302 e5114 e7382 (by exact plugCorrect [e5114] rfl e7302 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16563 (s : Reads G) : Core.Red G.1 G.2 e7371 e7382 :=
  baseFull (.red_trans e7371 e7369 e7382 (h16546 s) (h16562 s) ⟨by decide, by decide⟩)

private theorem h16564 (s : Reads G) : Core.Red G.1 G.2 e7367 e7382 :=
  baseFull (.red_trans e7367 e7371 e7382 (h16544 s) (h16563 s) ⟨by decide, by decide⟩)

private theorem h16565 (s : Reads G) : Core.Red G.1 G.2 e7364 e7382 :=
  baseFull (.red_trans e7364 e7367 e7382 (h16537 s) (h16564 s) ⟨by decide, by decide⟩)

private theorem h16566 (s : Reads G) : Core.Red G.1 G.2 e7342 e7382 :=
  baseFull (.red_trans e7342 e7364 e7382 (h16531 s) (h16565 s) ⟨by decide, by decide⟩)

private theorem h16567 (s : Reads G) : Core.Red G.1 G.2 e7338 e7382 :=
  baseFull (.red_trans e7338 e7342 e7382 (h16480 s) (h16566 s) ⟨by decide, by decide⟩)

private theorem h16568 (s : Reads G) : Core.Red G.1 G.2 e7333 e7382 :=
  baseFull (.red_trans e7333 e7338 e7382 (h16467 s) (h16567 s) ⟨by decide, by decide⟩)

private theorem h16569 (s : Reads G) : Core.Red G.1 G.2 e7309 e7382 :=
  baseFull (.red_trans e7309 e7333 e7382 (h16454 s) (h16568 s) ⟨by decide, by decide⟩)

private theorem h16570 (s : Reads G) : Core.Red G.1 G.2 e7310 e7383 :=
  baseFull (.red_app e7309 e7382 e7190 (h16569 s) ⟨by decide, by decide⟩)

private theorem h16571 (s : Reads G) : Core.Red G.1 G.2 e7375 e7384 :=
  baseFull (.red_app e5963 e6082 e7374 (h13183 s) ⟨by decide, by decide⟩)

private theorem h16572 (s : Reads G) : Core.Red G.1 G.2 e7376 e7385 :=
  baseFull (.red_app e7375 e7384 e54 (h16571 s) ⟨by decide, by decide⟩)

private theorem h16573 (s : Reads G) : Core.Red G.1 G.2 e7378 e7386 :=
  baseFull (.red_app e7376 e7385 e7377 (h16572 s) ⟨by decide, by decide⟩)

private theorem h16574 (s : Reads G) : Core.Red G.1 G.2 e7382 e7387 :=
  baseFull (.red_app e7378 e7386 e7381 (h16573 s) ⟨by decide, by decide⟩)

private theorem h16575 (s : Reads G) : Core.Red G.1 G.2 e7383 e7388 :=
  baseFull (.red_app e7382 e7387 e7190 (h16574 s) ⟨by decide, by decide⟩)

private theorem h16603 (s : Reads G) : Core.Red G.1 G.2 e7384 e7401 :=
  baseFull (.red_beta e3208 e6081 e7374 e7401 (by exact plugCorrect [e7374] rfl e6081 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16604 (s : Reads G) : Core.Red G.1 G.2 e7385 e7402 :=
  baseFull (.red_app e7384 e7401 e54 (h16603 s) ⟨by decide, by decide⟩)

private theorem h16612 (s : Reads G) : Core.Red G.1 G.2 e7402 e7405 :=
  baseFull (.red_beta e51 e7400 e54 e7405 (by exact plugCorrect [e54] rfl e7400 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16613 (s : Reads G) : Core.Red G.1 G.2 e7385 e7405 :=
  baseFull (.red_trans e7385 e7402 e7405 (h16604 s) (h16612 s) ⟨by decide, by decide⟩)

private theorem h16614 (s : Reads G) : Core.Red G.1 G.2 e7386 e7406 :=
  baseFull (.red_app e7385 e7405 e7377 (h16613 s) ⟨by decide, by decide⟩)

private theorem h16625 (s : Reads G) : Core.Red G.1 G.2 e7406 e7410 :=
  baseFull (.red_beta e7389 e7404 e7377 e7410 (by exact plugCorrect [e7377] rfl e7404 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16626 (s : Reads G) : Core.Red G.1 G.2 e7386 e7410 :=
  baseFull (.red_trans e7386 e7406 e7410 (h16614 s) (h16625 s) ⟨by decide, by decide⟩)

private theorem h16627 (s : Reads G) : Core.Red G.1 G.2 e7387 e7411 :=
  baseFull (.red_app e7386 e7410 e7381 (h16626 s) ⟨by decide, by decide⟩)

private theorem h16640 (s : Reads G) : Core.Red G.1 G.2 e7411 e7416 :=
  baseFull (.red_beta e7391 e7409 e7381 e7416 (by exact plugCorrect [e7381] rfl e7409 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16654 (s : Reads G) : Core.Red G.1 G.2 e7416 e7420 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e7374) (z := e7377) (s := e7414) (mj := e54) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h16669 (s : Reads G) : Core.Red G.1 G.2 e7418 e7425 :=
  baseFull (.red_beta e3208 e2413 e7374 e7425 (by exact plugCorrect [e7374] rfl e2413 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16670 (s : Reads G) : Core.Red G.1 G.2 e7419 e7426 :=
  baseFull (.red_app e7418 e7425 e7377 (h16669 s) ⟨by decide, by decide⟩)

private theorem h16673 (s : Reads G) : Core.Red G.1 G.2 e7426 e7427 :=
  baseFull (.red_beta e7389 e7424 e7377 e7427 (by exact plugCorrect [e7377] rfl e7424 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16674 (s : Reads G) : Core.Red G.1 G.2 e7419 e7427 :=
  baseFull (.red_trans e7419 e7426 e7427 (h16670 s) (h16673 s) ⟨by decide, by decide⟩)

private theorem h16675 (s : Reads G) : Core.Red G.1 G.2 e7420 e7428 :=
  baseFull (.red_app e7419 e7427 e7414 (h16674 s) ⟨by decide, by decide⟩)

private theorem h16677 (s : Reads G) : Core.Red G.1 G.2 e7428 e7377 :=
  baseFull (.red_beta e7423 e7377 e7414 e7377 (by exact plugCorrect [e7414] rfl e7377 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16681 (s : Reads G) : Core.Red G.1 G.2 e7377 e7429 :=
  baseFull (.red_beta e51 e288 e5114 e7429 (by exact plugCorrect [e5114] rfl e288 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16682 (s : Reads G) : Core.Red G.1 G.2 e7428 e7429 :=
  baseFull (.red_trans e7428 e7377 e7429 (h16677 s) (h16681 s) ⟨by decide, by decide⟩)

private theorem h16683 (s : Reads G) : Core.Red G.1 G.2 e7420 e7429 :=
  baseFull (.red_trans e7420 e7428 e7429 (h16675 s) (h16682 s) ⟨by decide, by decide⟩)

private theorem h16684 (s : Reads G) : Core.Red G.1 G.2 e7416 e7429 :=
  baseFull (.red_trans e7416 e7420 e7429 (h16654 s) (h16683 s) ⟨by decide, by decide⟩)

private theorem h16685 (s : Reads G) : Core.Red G.1 G.2 e7411 e7429 :=
  baseFull (.red_trans e7411 e7416 e7429 (h16640 s) (h16684 s) ⟨by decide, by decide⟩)

private theorem h16686 (s : Reads G) : Core.Red G.1 G.2 e7387 e7429 :=
  baseFull (.red_trans e7387 e7411 e7429 (h16627 s) (h16685 s) ⟨by decide, by decide⟩)

private theorem h16687 (s : Reads G) : Core.Red G.1 G.2 e7388 e7430 :=
  baseFull (.red_app e7387 e7429 e7190 (h16686 s) ⟨by decide, by decide⟩)

private theorem h16689 (s : Reads G) : Core.Red G.1 G.2 e7430 e42 :=
  baseFull (.red_beta e7212 e42 e7190 e42 (by exact plugCorrect [e7190] rfl e42 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16690 (s : Reads G) : Core.Red G.1 G.2 e7388 e42 :=
  baseFull (.red_trans e7388 e7430 e42 (h16687 s) (h16689 s) ⟨by decide, by decide⟩)

private theorem h16691 (s : Reads G) : Core.DefEq G.1 G.2 e7388 e42 true :=
  baseFull (.defeq_red e7388 e42 e42 true true false (h16690 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 16 [] []) s.elim4 s.plain4) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16692 (s : Reads G) : Core.DefEq G.1 G.2 e7383 e42 true :=
  baseFull (.defeq_red e7383 e7388 e42 true true true (h16575 s) (fun _ => h16691 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16693 (s : Reads G) : Core.DefEq G.1 G.2 e7310 e42 true :=
  baseFull (.defeq_red e7310 e7383 e42 true true true (h16570 s) (fun _ => h16692 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16694 (s : Reads G) : Core.DefEq G.1 G.2 e7305 e42 true :=
  baseFull (.defeq_red e7305 e7310 e42 true true true (h16403 s) (fun _ => h16693 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16695 (s : Reads G) : Core.DefEq G.1 G.2 e7251 e42 true :=
  baseFull (.defeq_red e7251 e7305 e42 true true true (h16398 s) (fun _ => h16694 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16696 (s : Reads G) : Core.DefEq G.1 G.2 e7229 e42 true :=
  baseFull (.defeq_red e7229 e7251 e42 true true true (h16292 s) (fun _ => h16695 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16697 (s : Reads G) : Core.DefEq G.1 G.2 e7211 e42 true :=
  baseFull (.defeq_red e7211 e7229 e42 true true true (h16263 s) (fun _ => h16696 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16698 (s : Reads G) : Core.DefEq G.1 G.2 e7208 e42 true :=
  baseFull (.defeq_red e7208 e7211 e42 true true true (h16222 s) (fun _ => h16697 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16699 (s : Reads G) : Core.DefEq G.1 G.2 e7154 e42 true :=
  baseFull (.defeq_red e7154 e7208 e42 true true true (h16217 s) (fun _ => h16698 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16700 (s : Reads G) : Core.DefEq G.1 G.2 e7145 e42 true :=
  baseFull (.defeq_red e7145 e7154 e42 true true true (h16080 s) (fun _ => h16699 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16701 (s : Reads G) : Core.DefEq G.1 G.2 e7142 e42 true :=
  baseFull (.defeq_red e7142 e7145 e42 true true true (h16062 s) (fun _ => h16700 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16702 (s : Reads G) : Core.DefEq G.1 G.2 e7136 e42 true :=
  baseFull (.defeq_red e7136 e7142 e42 true true true (h16059 s) (fun _ => h16701 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16703 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e42 2 :=
  baseFull (.normal_shape e42 2 (.inr rfl) (NatAddGo.shapeConst (IotaWitness.spine 16 [] []) s.elim4 s.plain4))

private theorem h16704 (s : Reads G) : Core.DefEq G.1 G.2 e6935 e42 false :=
  baseFull (.defeq_delta_nat 21 0 e848 e302 e6935 e42 e42 e42 [e5115,e54] false false (by rw [s.class76]; decide) (by rw [s.class76]; decide) s.v76 s.c76 (by lv) rfl (by decide) (fun _ => relax (h16702 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class4, s.class76, s.class0, s.class25, s.class9,Expr.fvb]) (fun _ => h16703 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h16710 (s : Reads G) : Core.DefEq G.1 G.2 e6955 e7130 false :=
  baseFull (.defeq_app e1183 e6935 e1183 e42 false false (fun h => (h rfl).elim) (fun _ => h16704 s) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e40,e44,e6935]) s.elim0 s.plain0) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e40,e44,e42]) s.elim0 s.plain0) ⟨by decide,by decide,.inl rfl⟩)

private theorem h16712 (s : Reads G) : Core.Check G.1 G.2 e7099 e7133 :=
  baseFull (.check_app_open e1218 e7098 e7134 e7130 e7133 e6955 e7133 (h16039 s) (.inl rfl) (h16040 s) (fun _ => h16710 s) trivial (by exact plugCorrect [e7098] rfl e7133 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16714 (s : Reads G) : Core.Red G.1 G.2 e1215 e1096 :=
  baseFull (.red_delta 952 0 0 [] e1096 e1088 e1096 rfl s.plain91 s.elim91 s.v91 s.c91 (by lv) ⟨by decide, by decide⟩)

private theorem h16715 (s : Reads G) : Core.Red G.1 G.2 e7124 e7431 :=
  baseFull (.red_app e1215 e1096 e44 (h16714 s) ⟨by decide, by decide⟩)

private theorem h16722 (s : Reads G) : Core.Red G.1 G.2 e7431 e7434 :=
  baseFull (.red_beta e40 e1095 e44 e7434 (by exact plugCorrect [e44] rfl e1095 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16723 (s : Reads G) : Core.Red G.1 G.2 e1091 e7435 :=
  baseFull (.red_app e1089 e4404 e1090 (h7887 s) ⟨by decide, by decide⟩)

private theorem h16724 (s : Reads G) : Core.Red G.1 G.2 e7432 e7436 :=
  baseFull (.red_app e1091 e7435 e44 (h16723 s) ⟨by decide, by decide⟩)

private theorem h16725 (s : Reads G) : Core.Red G.1 G.2 e7433 e7437 :=
  baseFull (.red_app e7432 e7436 e386 (h16724 s) ⟨by decide, by decide⟩)

private theorem h16726 (s : Reads G) : Core.Red G.1 G.2 e7434 e7438 :=
  baseFull (.red_app e7433 e7437 e1094 (h16725 s) ⟨by decide, by decide⟩)

private theorem h16737 (s : Reads G) : Core.Red G.1 G.2 e7435 e7445 :=
  baseFull (.red_beta e4396 e4403 e1090 e7445 (by exact plugCorrect [e1090] rfl e4403 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16738 (s : Reads G) : Core.Red G.1 G.2 e7436 e7446 :=
  baseFull (.red_app e7435 e7445 e44 (h16737 s) ⟨by decide, by decide⟩)

private theorem h16745 (s : Reads G) : Core.Red G.1 G.2 e7446 e7449 :=
  baseFull (.red_beta e40 e7444 e44 e7449 (by exact plugCorrect [e44] rfl e7444 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16746 (s : Reads G) : Core.Red G.1 G.2 e7436 e7449 :=
  baseFull (.red_trans e7436 e7446 e7449 (h16738 s) (h16745 s) ⟨by decide, by decide⟩)

private theorem h16747 (s : Reads G) : Core.Red G.1 G.2 e7437 e7450 :=
  baseFull (.red_app e7436 e7449 e386 (h16746 s) ⟨by decide, by decide⟩)

private theorem h16757 (s : Reads G) : Core.Red G.1 G.2 e7450 e7454 :=
  baseFull (.red_beta e6683 e7448 e386 e7454 (by exact plugCorrect [e386] rfl e7448 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16758 (s : Reads G) : Core.Red G.1 G.2 e7437 e7454 :=
  baseFull (.red_trans e7437 e7450 e7454 (h16747 s) (h16757 s) ⟨by decide, by decide⟩)

private theorem h16759 (s : Reads G) : Core.Red G.1 G.2 e7438 e7455 :=
  baseFull (.red_app e7437 e7454 e1094 (h16758 s) ⟨by decide, by decide⟩)

private theorem h16766 (s : Reads G) : Core.Red G.1 G.2 e7455 e7457 :=
  baseFull (.red_beta e6684 e7453 e1094 e7457 (by exact plugCorrect [e1094] rfl e7453 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16777 (s : Reads G) : Core.Red G.1 G.2 e7457 e7460 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) true (f := e1090) (l := e386) (r := e1094) (major := e44) (.inl rfl) rfl rfl rfl rfl

private theorem h16786 (s : Reads G) : Core.Red G.1 G.2 e7458 e7462 :=
  baseFull (.red_beta e4396 e2365 e1090 e7462 (by exact plugCorrect [e1090] rfl e2365 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16787 (s : Reads G) : Core.Red G.1 G.2 e7459 e7463 :=
  baseFull (.red_app e7458 e7462 e386 (h16786 s) ⟨by decide, by decide⟩)

private theorem h16789 (s : Reads G) : Core.Red G.1 G.2 e7463 e7461 :=
  baseFull (.red_beta e6683 e7461 e386 e7461 (by exact plugCorrect [e386] rfl e7461 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16790 (s : Reads G) : Core.Red G.1 G.2 e7459 e7461 :=
  baseFull (.red_trans e7459 e7463 e7461 (h16787 s) (h16789 s) ⟨by decide, by decide⟩)

private theorem h16791 (s : Reads G) : Core.Red G.1 G.2 e7460 e7464 :=
  baseFull (.red_app e7459 e7461 e1094 (h16790 s) ⟨by decide, by decide⟩)

private theorem h16792 (s : Reads G) : Core.Red G.1 G.2 e7464 e1094 :=
  baseFull (.red_beta e6684 e1 e1094 e1094 (by exact plugCorrect [e1094] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16793 (s : Reads G) : Core.Red G.1 G.2 e7460 e1094 :=
  baseFull (.red_trans e7460 e7464 e1094 (h16791 s) (h16792 s) ⟨by decide, by decide⟩)

private theorem h16794 (s : Reads G) : Core.Red G.1 G.2 e7457 e1094 :=
  baseFull (.red_trans e7457 e7460 e1094 (h16777 s) (h16793 s) ⟨by decide, by decide⟩)

private theorem h16795 (s : Reads G) : Core.Red G.1 G.2 e7455 e1094 :=
  baseFull (.red_trans e7455 e7457 e1094 (h16766 s) (h16794 s) ⟨by decide, by decide⟩)

private theorem h16796 (s : Reads G) : Core.Red G.1 G.2 e7438 e1094 :=
  baseFull (.red_trans e7438 e7455 e1094 (h16759 s) (h16795 s) ⟨by decide, by decide⟩)

private theorem h16797 (s : Reads G) : Core.Red G.1 G.2 e7434 e1094 :=
  baseFull (.red_trans e7434 e7438 e1094 (h16726 s) (h16796 s) ⟨by decide, by decide⟩)

private theorem h16798 (s : Reads G) : Core.Red G.1 G.2 e7431 e1094 :=
  baseFull (.red_trans e7431 e7434 e1094 (h16722 s) (h16797 s) ⟨by decide, by decide⟩)

private theorem h16799 (s : Reads G) : Core.Red G.1 G.2 e7124 e1094 :=
  baseFull (.red_trans e7124 e7431 e1094 (h16715 s) (h16798 s) ⟨by decide, by decide⟩)

private theorem h16800 (s : Reads G) : Core.Red G.1 G.2 e7131 e7465 :=
  baseFull (.red_app e1215 e1096 e42 (h16714 s) ⟨by decide, by decide⟩)

private theorem h16807 (s : Reads G) : Core.Red G.1 G.2 e7465 e7468 :=
  baseFull (.red_beta e40 e1095 e42 e7468 (by exact plugCorrect [e42] rfl e1095 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16808 (s : Reads G) : Core.Red G.1 G.2 e7466 e7469 :=
  baseFull (.red_app e1091 e7435 e42 (h16723 s) ⟨by decide, by decide⟩)

private theorem h16809 (s : Reads G) : Core.Red G.1 G.2 e7467 e7470 :=
  baseFull (.red_app e7466 e7469 e386 (h16808 s) ⟨by decide, by decide⟩)

private theorem h16810 (s : Reads G) : Core.Red G.1 G.2 e7468 e7471 :=
  baseFull (.red_app e7467 e7470 e1094 (h16809 s) ⟨by decide, by decide⟩)

private theorem h16811 (s : Reads G) : Core.Red G.1 G.2 e7469 e7472 :=
  baseFull (.red_app e7435 e7445 e42 (h16737 s) ⟨by decide, by decide⟩)

private theorem h16818 (s : Reads G) : Core.Red G.1 G.2 e7472 e7475 :=
  baseFull (.red_beta e40 e7444 e42 e7475 (by exact plugCorrect [e42] rfl e7444 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16819 (s : Reads G) : Core.Red G.1 G.2 e7469 e7475 :=
  baseFull (.red_trans e7469 e7472 e7475 (h16811 s) (h16818 s) ⟨by decide, by decide⟩)

private theorem h16820 (s : Reads G) : Core.Red G.1 G.2 e7470 e7476 :=
  baseFull (.red_app e7469 e7475 e386 (h16819 s) ⟨by decide, by decide⟩)

private theorem h16824 (s : Reads G) : Core.Red G.1 G.2 e7476 e7478 :=
  baseFull (.red_beta e6683 e7474 e386 e7478 (by exact plugCorrect [e386] rfl e7474 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16825 (s : Reads G) : Core.Red G.1 G.2 e7470 e7478 :=
  baseFull (.red_trans e7470 e7476 e7478 (h16820 s) (h16824 s) ⟨by decide, by decide⟩)

private theorem h16826 (s : Reads G) : Core.Red G.1 G.2 e7471 e7479 :=
  baseFull (.red_app e7470 e7478 e1094 (h16825 s) ⟨by decide, by decide⟩)

private theorem h16829 (s : Reads G) : Core.Red G.1 G.2 e7479 e7480 :=
  baseFull (.red_beta e6684 e7477 e1094 e7480 (by exact plugCorrect [e1094] rfl e7477 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16836 (s : Reads G) : Core.Red G.1 G.2 e7480 e7483 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) false (f := e1090) (l := e386) (r := e1094) (major := e42) (.inl rfl) rfl rfl rfl rfl

private theorem h16840 (s : Reads G) : Core.Red G.1 G.2 e7481 e7485 :=
  baseFull (.red_beta e4396 e2362 e1090 e7485 (by exact plugCorrect [e1090] rfl e2362 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16841 (s : Reads G) : Core.Red G.1 G.2 e7482 e7486 :=
  baseFull (.red_app e7481 e7485 e386 (h16840 s) ⟨by decide, by decide⟩)

private theorem h16843 (s : Reads G) : Core.Red G.1 G.2 e7486 e7487 :=
  baseFull (.red_beta e6683 e7484 e386 e7487 (by exact plugCorrect [e386] rfl e7484 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16844 (s : Reads G) : Core.Red G.1 G.2 e7482 e7487 :=
  baseFull (.red_trans e7482 e7486 e7487 (h16841 s) (h16843 s) ⟨by decide, by decide⟩)

private theorem h16845 (s : Reads G) : Core.Red G.1 G.2 e7483 e7488 :=
  baseFull (.red_app e7482 e7487 e1094 (h16844 s) ⟨by decide, by decide⟩)

private theorem h16847 (s : Reads G) : Core.Red G.1 G.2 e7488 e386 :=
  baseFull (.red_beta e6684 e386 e1094 e386 (by exact plugCorrect [e1094] rfl e386 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16848 (s : Reads G) : Core.Red G.1 G.2 e7483 e386 :=
  baseFull (.red_trans e7483 e7488 e386 (h16845 s) (h16847 s) ⟨by decide, by decide⟩)

private theorem h16849 (s : Reads G) : Core.Red G.1 G.2 e7480 e386 :=
  baseFull (.red_trans e7480 e7483 e386 (h16836 s) (h16848 s) ⟨by decide, by decide⟩)

private theorem h16850 (s : Reads G) : Core.Red G.1 G.2 e7479 e386 :=
  baseFull (.red_trans e7479 e7480 e386 (h16829 s) (h16849 s) ⟨by decide, by decide⟩)

private theorem h16851 (s : Reads G) : Core.Red G.1 G.2 e7471 e386 :=
  baseFull (.red_trans e7471 e7479 e386 (h16826 s) (h16850 s) ⟨by decide, by decide⟩)

private theorem h16852 (s : Reads G) : Core.Red G.1 G.2 e7468 e386 :=
  baseFull (.red_trans e7468 e7471 e386 (h16810 s) (h16851 s) ⟨by decide, by decide⟩)

private theorem h16853 (s : Reads G) : Core.Red G.1 G.2 e7465 e386 :=
  baseFull (.red_trans e7465 e7468 e386 (h16807 s) (h16852 s) ⟨by decide, by decide⟩)

private theorem h16854 (s : Reads G) : Core.Red G.1 G.2 e7131 e386 :=
  baseFull (.red_trans e7131 e7465 e386 (h16800 s) (h16853 s) ⟨by decide, by decide⟩)

private theorem h16857 (s : Reads G) : Core.Red G.1 G.2 e7132 e42 :=
  baseFull (.red_nat_beq_greater 26 0 e302 e7124 e7131 e1094 e386 (⟨[1],by decide⟩ : Core.Primitive.Literal) (⟨[],by decide⟩ : Core.Primitive.Literal) s.class25 s.c25 ⟨true,false⟩ ⟨true,false⟩ (by intro fromLit h; cases fromLit <;> first | exact h16799 s | cases h) (by intro fromLit h; cases fromLit <;> first | rfl | cases h) (by intro fromLit h; cases fromLit <;> first | exact h16854 s | cases h) (by intro fromLit h; cases fromLit <;> first | rfl | cases h) 16 0 BoolWitness.choice s.boolAddrFalse s.boolFalse (⟨[1],by decide⟩ : Core.Primitive.Literal) (by decide) (by unfold Core.Primitive.Sum; first | exact .nat_add_nil | exact .nat_add_snoc 0 false false .nat_add_nil (by decide)) ⟨by decide, by decide⟩)

private theorem h16864 (s : Reads G) : Core.Red G.1 G.2 e7133 e7491 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) false (f := e974) (l := e606) (r := e952) (major := e7132) (.inr (h16857 s)) rfl rfl rfl rfl

private theorem h16868 (s : Reads G) : Core.Red G.1 G.2 e7489 e7493 :=
  baseFull (.red_beta e4396 e2362 e974 e7493 (by exact plugCorrect [e974] rfl e2362 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16869 (s : Reads G) : Core.Red G.1 G.2 e7490 e7494 :=
  baseFull (.red_app e7489 e7493 e606 (h16868 s) ⟨by decide, by decide⟩)

private theorem h16874 (s : Reads G) : Core.Red G.1 G.2 e7494 e7495 :=
  baseFull (.red_beta e5661 e7492 e606 e7495 (by exact plugCorrect [e606] rfl e7492 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16875 (s : Reads G) : Core.Red G.1 G.2 e7490 e7495 :=
  baseFull (.red_trans e7490 e7494 e7495 (h16869 s) (h16874 s) ⟨by decide, by decide⟩)

private theorem h16876 (s : Reads G) : Core.Red G.1 G.2 e7491 e7496 :=
  baseFull (.red_app e7490 e7495 e952 (h16875 s) ⟨by decide, by decide⟩)

private theorem h16878 (s : Reads G) : Core.Red G.1 G.2 e7496 e606 :=
  baseFull (.red_beta e5662 e606 e952 e606 (by exact plugCorrect [e952] rfl e606 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16879 (s : Reads G) : Core.Red G.1 G.2 e7491 e606 :=
  baseFull (.red_trans e7491 e7496 e606 (h16876 s) (h16878 s) ⟨by decide, by decide⟩)

private theorem h16880 (s : Reads G) : Core.Red G.1 G.2 e7133 e606 :=
  baseFull (.red_trans e7133 e7491 e606 (h16864 s) (h16879 s) ⟨by decide, by decide⟩)

private theorem h16883 (s : Reads G) : Core.DefEq G.1 G.2 e7133 e606 true :=
  baseFull (.defeq_red e7133 e606 e606 true true false (h16880 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 153 [] []) s.elim49 s.plain49) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16885 (s : Reads G) : Core.Check G.1 G.2 e7100 e7022 :=
  baseFull (.check_app e7023 e7099 e7103 e606 e7022 e7133 e7022 (h15972 s) (.inl rfl) (h16712 s) (fun _ => h16883 s) (by exact plugCorrect [e7099] rfl e7022 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16887 (s : Reads G) : Core.Check G.1 G.2 e7025 e7497 :=
  baseFull (.check_lam e6955 e7024 e7100 e7022 e7022 e3 8 Level.zero (by decide) (by exact plugCorrect [e7098] rfl e7024 0 (by decide)) (h15946 s) (.inl rfl) (h16885 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h16902 (s : Reads G) : Core.Red G.1 G.2 e7085 e7501 :=
  baseFull (.red_beta e40 e7015 e6935 e7501 (by exact plugCorrect [e6935] rfl e7015 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16903 (s : Reads G) : Core.Red G.1 G.2 e7086 e7502 :=
  baseFull (.red_app e7085 e7501 e6959 (h16902 s) ⟨by decide, by decide⟩)

private theorem h16912 (s : Reads G) : Core.Red G.1 G.2 e7502 e7497 :=
  baseFull (.red_beta e6957 e7500 e6959 e7497 (by exact plugCorrect [e6959] rfl e7500 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16913 (s : Reads G) : Core.Red G.1 G.2 e7086 e7497 :=
  baseFull (.red_trans e7086 e7502 e7497 (h16903 s) (h16912 s) ⟨by decide, by decide⟩)

private theorem h16916 (s : Reads G) : Core.DefEq G.1 G.2 e7086 e7497 true :=
  baseFull (.defeq_red e7086 e7497 e7497 true true false (h16913 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e7497 [] (Spine.spine_head e7497 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16917 (s : Reads G) : Core.DefEq G.1 G.2 e7497 e7086 true :=
  baseFull (.defeq_symm e7497 e7086 true true (h16916 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16919 (s : Reads G) : Core.Check G.1 G.2 e7026 e7096 :=
  baseFull (.check_app e7019 e7025 e7097 e7086 e7096 e7497 e7096 (h15944 s) (.inl rfl) (h16887 s) (fun _ => h16917 s) (by exact plugCorrect [e7025] rfl e7096 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16931 (s : Reads G) : Core.Red G.1 G.2 e7092 e7508 :=
  baseFull (.red_beta e40 e7015 e44 e7508 (by exact plugCorrect [e44] rfl e7015 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16932 (s : Reads G) : Core.Red G.1 G.2 e7096 e7509 :=
  baseFull (.red_app e7092 e7508 e7007 (h16931 s) ⟨by decide, by decide⟩)

private theorem h16938 (s : Reads G) : Core.Red G.1 G.2 e7509 e7512 :=
  baseFull (.red_beta e6937 e7507 e7007 e7512 (by exact plugCorrect [e7007] rfl e7507 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16939 (s : Reads G) : Core.Red G.1 G.2 e7096 e7512 :=
  baseFull (.red_trans e7096 e7509 e7512 (h16932 s) (h16938 s) ⟨by decide, by decide⟩)

private theorem h16943 (s : Reads G) : Core.Check G.1 G.2 e1223 e7503 :=
  baseFull (.check_app e873 e44 e3572 e40 e3571 e40 e7503 (h10873 s) (.inl rfl) (h666 s) (fun h => (h rfl).elim) (by exact plugCorrect [e44] rfl e3571 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16945 (s : Reads G) : Core.Check G.1 G.2 e7027 e7511 :=
  baseFull (.check_app e7026 e1223 e7096 e7503 e7511 e7503 e7511 (h16919 s) (.inr (h16939 s)) (h16943 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1223] rfl e7511 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16953 (s : Reads G) : Core.Check G.1 G.2 e1225 e7518 :=
  baseFull (.check_const 174 1 0 [Level.zero] e924 e7518 rfl s.c81 (by lv) ⟨by decide, by decide⟩)

private theorem h16962 (s : Reads G) : Core.Check G.1 G.2 e6967 e7522 :=
  baseFull (.check_app e1225 e6937 e7518 e3 e7517 e3 e7522 (h16953 s) (.inl rfl) (h15708 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6937] rfl e7517 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16968 (s : Reads G) : Core.Check G.1 G.2 e7028 e7510 :=
  baseFull (.check_app e6967 e7007 e7522 e6937 e7521 e6937 e7510 (h16962 s) (.inl rfl) (h15767 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7007] rfl e7521 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16970 (s : Reads G) : Core.Check G.1 G.2 e7029 e606 :=
  baseFull (.check_app e7027 e7028 e7511 e7510 e606 e7510 e606 (h16945 s) (.inl rfl) (h16968 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7028] rfl e606 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16972 (s : Reads G) : Core.Check G.1 G.2 e7030 e7008 :=
  baseFull (.check_app e7009 e7029 e7033 e606 e7008 e606 e7008 (h15774 s) (.inl rfl) (h16970 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7029] rfl e7008 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16976 (s : Reads G) : Core.Check G.1 G.2 e6971 e7523 :=
  baseFull (.check_lam e6937 e6970 e7030 e7008 e6939 e3 7 Level.zero (by decide) (by exact plugCorrect [e7007] rfl e6970 0 (by decide)) (h15708 s) (.inl rfl) (h16972 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h16981 (s : Reads G) : Core.Red G.1 G.2 e6997 e7523 :=
  baseFull (.red_beta e51 e6931 e54 e7523 (by exact plugCorrect [e54] rfl e6931 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16984 (s : Reads G) : Core.DefEq G.1 G.2 e6997 e7523 true :=
  baseFull (.defeq_red e6997 e7523 e7523 true true false (h16981 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e7523 [] (Spine.spine_head e7523 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16985 (s : Reads G) : Core.DefEq G.1 G.2 e7523 e6997 true :=
  baseFull (.defeq_symm e7523 e6997 true true (h16984 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16987 (s : Reads G) : Core.Check G.1 G.2 e6972 e7005 :=
  baseFull (.check_app e6934 e6971 e7006 e6997 e7005 e7523 e7005 (h15703 s) (.inl rfl) (h16976 s) (fun _ => h16985 s) (by exact plugCorrect [e6971] rfl e7005 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16996 (s : Reads G) : Core.Check G.1 G.2 e7524 e40 :=
  baseFull (.check_app e6921 e3142 e266 e51 e40 e51 e40 (h15629 s) (.inl rfl) (h3607 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3142] rfl e40 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16998 (s : Reads G) : Core.Check G.1 G.2 e7525 e849 :=
  baseFull (.check_app e362 e7524 e3556 e40 e849 e40 e849 (h5121 s) (.inl rfl) (h16996 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7524] rfl e849 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16999 (s : Reads G) : Core.Check G.1 G.2 e7526 e3 :=
  baseFull (.check_app e7525 e44 e849 e40 e3 e40 e3 (h16998 s) (.inl rfl) (h666 s) (fun h => (h rfl).elim) (by exact plugCorrect [e44] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17004 (s : Reads G) : Core.Check G.1 G.2 e6866 e6716 :=
  baseFull (.check_fvar 5 e6716 ⟨by decide, by decide⟩)

private theorem h17013 (s : Reads G) : Core.Check G.1 G.2 e6976 e7535 :=
  baseFull (.check_app e6866 e5114 e6716 e51 e6715 e51 e7535 (h17004 s) (.inl rfl) (h10393 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5114] rfl e6715 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17017 (s : Reads G) : Core.Check G.1 G.2 e7527 e7538 :=
  baseFull (.check_app e6976 e3141 e7535 e51 e7534 e51 e7538 (h17013 s) (.inl rfl) (h3606 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3141] rfl e7534 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17018 (s : Reads G) : Core.Check G.1 G.2 e7530 e7526 :=
  baseFull (.check_fvar 8 e7526 ⟨by decide, by decide⟩)

private theorem h17021 (s : Reads G) : Core.Check G.1 G.2 e7531 e7539 :=
  baseFull (.check_app e7527 e7530 e7538 e7526 e7537 e7526 e7539 (h17017 s) (.inl rfl) (h17018 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7530] rfl e7537 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17025 (s : Reads G) : Core.Check G.1 G.2 e7529 e7538 :=
  baseFull (.check_lam e7526 e7528 e7531 e7539 e7537 e3 8 Level.zero (by decide) (by exact plugCorrect [e7530] rfl e7528 0 (by decide)) (h16999 s) (.inl rfl) (h17021 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h17036 (s : Reads G) : Core.Check G.1 G.2 e6980 e7535 :=
  baseFull (.check_lam e51 e6979 e7529 e7538 e7534 e39 7 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e3141] rfl e6979 0 (by decide)) (h866 s) (.inl rfl) (h17025 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h17051 (s : Reads G) : Core.Red G.1 G.2 e7540 e7538 :=
  baseFull (.red_beta e51 e6931 e3142 e7538 (by exact plugCorrect [e3142] rfl e6931 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17054 (s : Reads G) : Core.DefEq G.1 G.2 e7540 e7538 true :=
  baseFull (.defeq_red e7540 e7538 e7538 true true false (h17051 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e7538 [] (Spine.spine_head e7538 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h17055 (s : Reads G) : Core.DefEq G.1 G.2 e7538 e7540 true :=
  baseFull (.defeq_symm e7538 e7540 true true (h17054 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h17056 (s : Reads G) : Core.DefEq G.1 G.2 e7535 e6999 true :=
  baseFull (.defeq_pi e51 e51 e7534 e6998 e7538 e7540 7 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e3141] rfl e7534 0 (by decide)) (by exact plugCorrect [e3141] rfl e6998 0 (by decide)) (fun _ => h17055 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h17058 (s : Reads G) : Core.Check G.1 G.2 e6981 e7004 :=
  baseFull (.check_app e6972 e6980 e7005 e6999 e7004 e7535 e7004 (h16987 s) (.inl rfl) (h17036 s) (fun _ => h17056 s) (by exact plugCorrect [e6980] rfl e7004 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17067 (s : Reads G) : Core.Red G.1 G.2 e7004 e7543 :=
  baseFull (.red_beta e51 e6931 e3013 e7543 (by exact plugCorrect [e3013] rfl e6931 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17068 (s : Reads G) : Core.Check G.1 G.2 e6984 e6924 :=
  baseFull (.check_fvar 7 e6924 ⟨by decide, by decide⟩)

private theorem h17071 (s : Reads G) : Core.Check G.1 G.2 e6985 e7544 :=
  baseFull (.check_app e6981 e6984 e7004 e6924 e7542 e6924 e7544 (h17058 s) (.inr (h17067 s)) (h17068 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6984] rfl e7542 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17075 (s : Reads G) : Core.Check G.1 G.2 e6983 e7543 :=
  baseFull (.check_lam e6924 e6982 e6985 e7544 e7542 e3 7 Level.zero (by decide) (by exact plugCorrect [e6984] rfl e6982 0 (by decide)) (h15633 s) (.inl rfl) (h17071 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h17092 (s : Reads G) : Core.Check G.1 G.2 e6875 e7549 :=
  baseFull (.check_lam e51 e6874 e6983 e7543 e7548 e39 6 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5114] rfl e6874 0 (by decide)) (h866 s) (.inl rfl) (h17075 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h17117 (s : Reads G) : Core.Red G.1 G.2 e7558 e7557 :=
  baseFull (.red_beta e51 e6832 e2823 e7557 (by exact plugCorrect [e2823] rfl e6832 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17120 (s : Reads G) : Core.DefEq G.1 G.2 e7558 e7557 true :=
  baseFull (.defeq_red e7558 e7557 e7557 true true false (h17117 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e7557 [] (Spine.spine_head e7557 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h17121 (s : Reads G) : Core.DefEq G.1 G.2 e7557 e7558 true :=
  baseFull (.defeq_symm e7557 e7558 true true (h17120 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h17122 (s : Reads G) : Core.DefEq G.1 G.2 e7549 e6896 true :=
  baseFull (.defeq_pi e51 e51 e7548 e6895 e7557 e7558 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e2818] rfl e7548 0 (by decide)) (by exact plugCorrect [e2818] rfl e6895 0 (by decide)) (fun _ => h17121 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h17124 (s : Reads G) : Core.Check G.1 G.2 e6876 e6901 :=
  baseFull (.check_app e6862 e6875 e6902 e6896 e6901 e7549 e6901 (h15494 s) (.inl rfl) (h17092 s) (fun _ => h17122 s) (by exact plugCorrect [e6875] rfl e6901 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17136 (s : Reads G) : Core.Red G.1 G.2 e6901 e7560 :=
  baseFull (.red_beta e51 e6832 e2434 e7560 (by exact plugCorrect [e2434] rfl e6832 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17140 (s : Reads G) : Core.Check G.1 G.2 e6877 e6745 :=
  baseFull (.check_app e6876 e6744 e6901 e6738 e7559 e6738 e6745 (h17124 s) (.inr (h17136 s)) (h15176 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6744] rfl e7559 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17142 (s : Reads G) : Core.Check G.1 G.2 e6865 e6746 :=
  baseFull (.check_lam e6716 e6864 e6877 e6745 e6745 e3 5 Level.zero (by decide) (by exact plugCorrect [e6866] rfl e6864 0 (by decide)) (h15168 s) (.inl rfl) (h17140 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h17144 (s : Reads G) : Core.Check G.1 G.2 e6858 e6747 :=
  baseFull (.check_lam e6710 e6857 e6865 e6746 e6746 e3 4 Level.zero (by decide) (by exact plugCorrect [e6759] rfl e6857 0 (by decide)) (h15107 s) (.inl rfl) (h17142 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h17152 (s : Reads G) : Core.Check G.1 G.2 e6855 e6743 :=
  baseFull (.check_lam e6738 e6854 e6858 e6747 e6742 e3 3 Level.zero (by decide) (by exact plugCorrect [e6744] rfl e6854 0 (by decide)) (h15060 s) (.inl rfl) (h17144 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h17170 (s : Reads G) : Core.Check G.1 G.2 e6826 e6735 :=
  baseFull (.check_lam e51 e6825 e6855 e6743 e6734 e39 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e3013] rfl e6825 0 (by decide)) (h866 s) (.inl rfl) (h17152 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h17191 (s : Reads G) : Core.Check G.1 G.2 e6818 e6724 :=
  baseFull (.check_lam e51 e6817 e6826 e6735 e6723 e39 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e2434] rfl e6817 0 (by decide)) (h866 s) (.inl rfl) (h17170 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h17230 (s : Reads G) : Core.Check G.1 G.2 e1252 e1130 :=
  baseFull (.check_lam e1104 e1251 e6818 e6724 e1129 e39 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6705] rfl e1251 0 (by decide)) (h14982 s) (.inl rfl) (h17191 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e1130
def declValue : Expr := e1252
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "le_of_ble_eq_true") "match_1_1"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h15184 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h17230 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 15 => (ConLeche.Name.str .anonymous "Bool")
  | 952 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "ctorIdx")
  | 16 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "false")
  | 17 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "true")
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 953 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "casesOn")
  | 171 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "refl")
  | 153 => (ConLeche.Name.str .anonymous "False")
  | 156 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "False") "elim")
  | 173 => (ConLeche.Name.str .anonymous "HEq")
  | 174 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HEq") "refl")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 21 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble")
  | 11 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "casesOn")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 1 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | 192 => (ConLeche.Name.str .anonymous "noConfusion_of_Nat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 969).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 969)) := by decide

end VLean.TermAdmission.NatProofNatLeOfBleMatch

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatBleSuccMatch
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
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e36 : Expr := (Expr.pi e1 e1)
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e335 : Expr := (Expr.pi e1 e256)
private abbrev e369 : Expr := (Expr.const 10 [(Level.param 0)])
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e370 : Expr := (Expr.app e369 e8)
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e371 : Expr := (Expr.app e370 e5)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e360 : Expr := (Expr.app e45 e7)
private abbrev e372 : Expr := (Expr.pi e371 e360)
private abbrev e373 : Expr := (Expr.pi e1 e372)
private abbrev e90 : Expr := (Expr.app e8 e7)
private abbrev e374 : Expr := (Expr.pi e373 e90)
private abbrev e375 : Expr := (Expr.pi e1 e374)
private abbrev e376 : Expr := (Expr.pi e335 e375)
private abbrev e359 : Expr := (Expr.const 7 [(Level.param 0),(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e377 : Expr := (Expr.app e359 e90)
private abbrev e378 : Expr := (Expr.app e370 e7)
private abbrev e379 : Expr := (Expr.app e377 e378)
private abbrev e380 : Expr := (Expr.pi e373 e379)
private abbrev e381 : Expr := (Expr.pi e1 e380)
private abbrev e382 : Expr := (Expr.pi e335 e381)
private abbrev e339 : Expr := (Expr.const 1 [])
private abbrev e456 : Expr := (Expr.app e7 e339)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e445 : Expr := (Expr.app e37 e5)
private abbrev e457 : Expr := (Expr.app e45 e445)
private abbrev e458 : Expr := (Expr.pi e1 e457)
private abbrev e79 : Expr := (Expr.app e45 e8)
private abbrev e459 : Expr := (Expr.pi e458 e79)
private abbrev e460 : Expr := (Expr.pi e456 e459)
private abbrev e461 : Expr := (Expr.pi e1 e460)
private abbrev e462 : Expr := (Expr.pi e335 e461)
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e527 : Expr := (Expr.const 28 [(Level.param 0)])
private abbrev e528 : Expr := (Expr.app e527 e7)
private abbrev e529 : Expr := (Expr.app e528 e5)
private abbrev e530 : Expr := (Expr.pi e529 e8)
private abbrev e531 : Expr := (Expr.pi e1 e530)
private abbrev e532 : Expr := (Expr.pi e2 e531)
private abbrev e541 : Expr := (Expr.const 28 [Level.zero])
private abbrev e542 : Expr := (Expr.app e541 e1)
private abbrev e543 : Expr := (Expr.app e542 e5)
private abbrev e544 : Expr := (Expr.pi e1 e543)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e575 : Expr := (Expr.pi e256 e22)
private abbrev e577 : Expr := (Expr.const 15 [])
private abbrev e579 : Expr := (Expr.pi e1 e577)
private abbrev e580 : Expr := (Expr.pi e1 e579)
private abbrev e437 : Expr := (Expr.const 10 [(Level.succ Level.zero)])
private abbrev e581 : Expr := (Expr.lam e1 e579)
private abbrev e584 : Expr := (Expr.app e437 e581)
private abbrev e585 : Expr := (Expr.app e584 e5)
private abbrev e586 : Expr := (Expr.pi e585 e579)
private abbrev e587 : Expr := (Expr.pi e1 e586)
private abbrev e442 : Expr := (Expr.pi e1 e335)
private abbrev e588 : Expr := (Expr.app e45 e339)
private abbrev e589 : Expr := (Expr.app e588 e5)
private abbrev e590 : Expr := (Expr.pi e1 e589)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e591 : Expr := (Expr.app e50 e445)
private abbrev e592 : Expr := (Expr.app e591 e339)
private abbrev e593 : Expr := (Expr.pi e1 e592)
private abbrev e97 : Expr := (Expr.bvar 6)
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e594 : Expr := (Expr.app e97 e40)
private abbrev e595 : Expr := (Expr.app e594 e445)
private abbrev e596 : Expr := (Expr.pi e1 e595)
private abbrev e597 : Expr := (Expr.pi e1 e596)
private abbrev e69 : Expr := (Expr.bvar 5)
private abbrev e218 : Expr := (Expr.app e69 e50)
private abbrev e219 : Expr := (Expr.app e218 e45)
private abbrev e598 : Expr := (Expr.pi e597 e219)
private abbrev e599 : Expr := (Expr.pi e593 e598)
private abbrev e600 : Expr := (Expr.pi e590 e599)
private abbrev e601 : Expr := (Expr.pi e1 e600)
private abbrev e602 : Expr := (Expr.pi e1 e601)
private abbrev e603 : Expr := (Expr.pi e442 e602)
private abbrev e842 : Expr := (Expr.pi e5 e9)
private abbrev e843 : Expr := (Expr.pi e256 e842)
private abbrev e844 : Expr := (Expr.pi e5 e843)
private abbrev e845 : Expr := (Expr.pi e256 e844)
private abbrev e999 : Expr := (Expr.const 170 [(Level.param 0)])
private abbrev e1244 : Expr := (Expr.app e999 e7)
private abbrev e1245 : Expr := (Expr.app e1244 e5)
private abbrev e1246 : Expr := (Expr.app e1245 e5)
private abbrev e1247 : Expr := (Expr.pi e5 e1246)
private abbrev e1248 : Expr := (Expr.pi e256 e1247)
private abbrev e1014 : Expr := (Expr.const 173 [(Level.param 0)])
private abbrev e1253 : Expr := (Expr.app e1014 e7)
private abbrev e1254 : Expr := (Expr.app e1253 e5)
private abbrev e1255 : Expr := (Expr.app e1254 e7)
private abbrev e1256 : Expr := (Expr.app e1255 e5)
private abbrev e1257 : Expr := (Expr.pi e5 e1256)
private abbrev e1258 : Expr := (Expr.pi e256 e1257)
private abbrev e761 : Expr := (Expr.const 153 [])
private abbrev e1368 : Expr := (Expr.pi e761 e7)
private abbrev e1369 : Expr := (Expr.pi e256 e1368)
private abbrev e355 : Expr := (Expr.sort (Level.param 1))
private abbrev e888 : Expr := (Expr.const 170 [(Level.param 1)])
private abbrev e1375 : Expr := (Expr.app e888 e8)
private abbrev e1376 : Expr := (Expr.app e1375 e7)
private abbrev e1377 : Expr := (Expr.app e1376 e5)
private abbrev e1378 : Expr := (Expr.pi e1377 e256)
private abbrev e1379 : Expr := (Expr.pi e7 e1378)
private abbrev e1380 : Expr := (Expr.app e888 e45)
private abbrev e1381 : Expr := (Expr.app e1380 e8)
private abbrev e1382 : Expr := (Expr.app e1381 e5)
private abbrev e609 : Expr := (Expr.app e8 e45)
private abbrev e1383 : Expr := (Expr.const 171 [(Level.param 1)])
private abbrev e1384 : Expr := (Expr.app e1383 e50)
private abbrev e1385 : Expr := (Expr.app e1384 e45)
private abbrev e1386 : Expr := (Expr.app e609 e1385)
private abbrev e80 : Expr := (Expr.app e79 e7)
private abbrev e1387 : Expr := (Expr.pi e1386 e80)
private abbrev e1388 : Expr := (Expr.pi e1382 e1387)
private abbrev e1389 : Expr := (Expr.pi e8 e1388)
private abbrev e1390 : Expr := (Expr.pi e1379 e1389)
private abbrev e1391 : Expr := (Expr.pi e5 e1390)
private abbrev e1392 : Expr := (Expr.pi e355 e1391)
private abbrev e1430 : Expr := (Expr.pi e5 e1)
private abbrev e1003 : Expr := (Expr.app e999 e45)
private abbrev e1004 : Expr := (Expr.app e1003 e7)
private abbrev e1431 : Expr := (Expr.app e1004 e5)
private abbrev e1439 : Expr := (Expr.const 18 [(Level.succ Level.zero)])
private abbrev e1440 : Expr := (Expr.lam e577 e9)
private abbrev e1441 : Expr := (Expr.app e1439 e1440)
private abbrev e1442 : Expr := (Expr.app e1441 e761)
private abbrev e1443 : Expr := (Expr.const 150 [])
private abbrev e1444 : Expr := (Expr.app e1442 e1443)
private abbrev e1516 : Expr := (Expr.const 26 [])
private abbrev e1517 : Expr := (Expr.app e1516 e79)
private abbrev e1518 : Expr := (Expr.app e1517 e360)
private abbrev e1519 : Expr := (Expr.app e1444 e1518)
private abbrev e1520 : Expr := (Expr.pi e1431 e1519)
private abbrev e1521 : Expr := (Expr.pi e8 e1520)
private abbrev e1522 : Expr := (Expr.pi e7 e1521)
private abbrev e1523 : Expr := (Expr.pi e1430 e1522)
private abbrev e1524 : Expr := (Expr.pi e256 e1523)
private abbrev e1527 : Expr := (Expr.pi e577 e1)
private abbrev e1432 : Expr := (Expr.pi e577 e256)
private abbrev e641 : Expr := (Expr.const 16 [])
private abbrev e1528 : Expr := (Expr.app e7 e641)
private abbrev e636 : Expr := (Expr.const 17 [])
private abbrev e1529 : Expr := (Expr.app e8 e636)
private abbrev e1530 : Expr := (Expr.pi e1529 e79)
private abbrev e1531 : Expr := (Expr.pi e1528 e1530)
private abbrev e1532 : Expr := (Expr.pi e577 e1531)
private abbrev e1533 : Expr := (Expr.pi e1432 e1532)
private abbrev e425 : Expr := (Expr.const 13 [(Level.param 0)])
private abbrev e426 : Expr := (Expr.app e425 e8)
private abbrev e427 : Expr := (Expr.app e426 e7)
private abbrev e428 : Expr := (Expr.app e427 e5)
private abbrev e429 : Expr := (Expr.proj 7 0 e428)
private abbrev e430 : Expr := (Expr.lam e373 e429)
private abbrev e431 : Expr := (Expr.lam e1 e430)
private abbrev e432 : Expr := (Expr.lam e335 e431)
private abbrev e383 : Expr := (Expr.const 3 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e345 : Expr := (Expr.app e45 e5)
private abbrev e384 : Expr := (Expr.app e359 e345)
private abbrev e385 : Expr := (Expr.app e369 e45)
private abbrev e386 : Expr := (Expr.app e385 e5)
private abbrev e387 : Expr := (Expr.app e384 e386)
private abbrev e388 : Expr := (Expr.lam e1 e387)
private abbrev e389 : Expr := (Expr.app e383 e388)
private abbrev e397 : Expr := (Expr.const 8 [(Level.param 0),(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e398 : Expr := (Expr.app e8 e339)
private abbrev e399 : Expr := (Expr.app e397 e398)
private abbrev e353 : Expr := (Expr.const 4 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e400 : Expr := (Expr.app e399 e353)
private abbrev e340 : Expr := (Expr.app e5 e339)
private abbrev e402 : Expr := (Expr.const 5 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e403 : Expr := (Expr.app e340 e402)
private abbrev e404 : Expr := (Expr.app e400 e403)
private abbrev e405 : Expr := (Expr.app e404 e402)
private abbrev e406 : Expr := (Expr.app e389 e405)
private abbrev e407 : Expr := (Expr.app e50 e40)
private abbrev e408 : Expr := (Expr.app e397 e407)
private abbrev e100 : Expr := (Expr.app e50 e7)
private abbrev e409 : Expr := (Expr.app e359 e100)
private abbrev e410 : Expr := (Expr.app e369 e50)
private abbrev e411 : Expr := (Expr.app e410 e7)
private abbrev e412 : Expr := (Expr.app e409 e411)
private abbrev e413 : Expr := (Expr.app e408 e412)
private abbrev e414 : Expr := (Expr.app e8 e40)
private abbrev e415 : Expr := (Expr.app e414 e5)
private abbrev e416 : Expr := (Expr.app e413 e415)
private abbrev e417 : Expr := (Expr.app e416 e5)
private abbrev e418 : Expr := (Expr.lam e387 e417)
private abbrev e419 : Expr := (Expr.lam e1 e418)
private abbrev e420 : Expr := (Expr.app e406 e419)
private abbrev e421 : Expr := (Expr.app e420 e7)
private abbrev e422 : Expr := (Expr.lam e373 e421)
private abbrev e423 : Expr := (Expr.lam e1 e422)
private abbrev e424 : Expr := (Expr.lam e335 e423)
private abbrev e463 : Expr := (Expr.const 3 [(Level.param 0)])
private abbrev e464 : Expr := (Expr.app e463 e45)
private abbrev e465 : Expr := (Expr.app e464 e7)
private abbrev e466 : Expr := (Expr.app e50 e5)
private abbrev e467 : Expr := (Expr.lam e466 e90)
private abbrev e468 : Expr := (Expr.lam e1 e467)
private abbrev e469 : Expr := (Expr.app e465 e468)
private abbrev e470 : Expr := (Expr.app e469 e8)
private abbrev e471 : Expr := (Expr.lam e458 e470)
private abbrev e472 : Expr := (Expr.lam e456 e471)
private abbrev e473 : Expr := (Expr.lam e1 e472)
private abbrev e474 : Expr := (Expr.lam e335 e473)
private abbrev e533 : Expr := (Expr.proj 28 0 e5)
private abbrev e534 : Expr := (Expr.lam e529 e533)
private abbrev e535 : Expr := (Expr.lam e1 e534)
private abbrev e536 : Expr := (Expr.lam e2 e535)
private abbrev e550 : Expr := (Expr.const 29 [Level.zero])
private abbrev e551 : Expr := (Expr.app e550 e1)
private abbrev e552 : Expr := (Expr.app e551 e5)
private abbrev e553 : Expr := (Expr.app e552 e5)
private abbrev e554 : Expr := (Expr.lam e1 e553)
private abbrev e433 : Expr := (Expr.const 14 [(Level.succ Level.zero)])
private abbrev e582 : Expr := (Expr.app e433 e581)
private abbrev e583 : Expr := (Expr.app e582 e7)
private abbrev e655 : Expr := (Expr.const 20 [])
private abbrev e656 : Expr := (Expr.app e583 e655)
private abbrev e657 : Expr := (Expr.app e656 e5)
private abbrev e658 : Expr := (Expr.lam e1 e657)
private abbrev e659 : Expr := (Expr.lam e1 e658)
private abbrev e627 : Expr := (Expr.const 19 [(Level.succ Level.zero)])
private abbrev e628 : Expr := (Expr.app e584 e7)
private abbrev e629 : Expr := (Expr.pi e628 e577)
private abbrev e630 : Expr := (Expr.lam e1 e629)
private abbrev e631 : Expr := (Expr.lam e1 e630)
private abbrev e632 : Expr := (Expr.app e627 e631)
private abbrev e633 : Expr := (Expr.app e632 e8)
private abbrev e634 : Expr := (Expr.app e633 e5)
private abbrev e635 : Expr := (Expr.app e584 e339)
private abbrev e637 : Expr := (Expr.lam e635 e636)
private abbrev e638 : Expr := (Expr.lam e1 e637)
private abbrev e639 : Expr := (Expr.app e634 e638)
private abbrev e640 : Expr := (Expr.app e584 e445)
private abbrev e642 : Expr := (Expr.lam e640 e641)
private abbrev e643 : Expr := (Expr.lam e1 e642)
private abbrev e644 : Expr := (Expr.app e639 e643)
private abbrev e645 : Expr := (Expr.app e584 e40)
private abbrev e503 : Expr := (Expr.proj 7 0 e5)
private abbrev e646 : Expr := (Expr.app e503 e7)
private abbrev e647 : Expr := (Expr.lam e645 e646)
private abbrev e648 : Expr := (Expr.lam e1 e647)
private abbrev e649 : Expr := (Expr.lam e1 e648)
private abbrev e650 : Expr := (Expr.app e644 e649)
private abbrev e651 : Expr := (Expr.app e650 e7)
private abbrev e652 : Expr := (Expr.lam e1 e651)
private abbrev e653 : Expr := (Expr.lam e585 e652)
private abbrev e654 : Expr := (Expr.lam e1 e653)
private abbrev e475 : Expr := (Expr.const 11 [(Level.param 0)])
private abbrev e604 : Expr := (Expr.app e97 e5)
private abbrev e605 : Expr := (Expr.app e604 e50)
private abbrev e606 : Expr := (Expr.lam e1 e605)
private abbrev e607 : Expr := (Expr.app e475 e606)
private abbrev e608 : Expr := (Expr.app e607 e50)
private abbrev e610 : Expr := (Expr.app e608 e609)
private abbrev e147 : Expr := (Expr.bvar 7)
private abbrev e611 : Expr := (Expr.app e147 e40)
private abbrev e612 : Expr := (Expr.app e611 e5)
private abbrev e613 : Expr := (Expr.lam e1 e612)
private abbrev e614 : Expr := (Expr.app e475 e613)
private abbrev e615 : Expr := (Expr.app e614 e50)
private abbrev e341 : Expr := (Expr.app e8 e5)
private abbrev e616 : Expr := (Expr.app e615 e341)
private abbrev e91 : Expr := (Expr.app e90 e5)
private abbrev e617 : Expr := (Expr.lam e1 e91)
private abbrev e618 : Expr := (Expr.app e616 e617)
private abbrev e619 : Expr := (Expr.lam e1 e618)
private abbrev e620 : Expr := (Expr.app e610 e619)
private abbrev e621 : Expr := (Expr.lam e597 e620)
private abbrev e622 : Expr := (Expr.lam e593 e621)
private abbrev e623 : Expr := (Expr.lam e590 e622)
private abbrev e624 : Expr := (Expr.lam e1 e623)
private abbrev e625 : Expr := (Expr.lam e1 e624)
private abbrev e626 : Expr := (Expr.lam e442 e625)
private abbrev e1543 : Expr := (Expr.const 157 [(Level.succ Level.zero)])
private abbrev e1544 : Expr := (Expr.lam e577 e1)
private abbrev e1545 : Expr := (Expr.app e1543 e1544)
private abbrev e1546 : Expr := (Expr.app e1545 e5)
private abbrev e683 : Expr := (Expr.natLit 0)
private abbrev e1547 : Expr := (Expr.app e1546 e683)
private abbrev e539 : Expr := (Expr.natLit 1)
private abbrev e1548 : Expr := (Expr.app e1547 e539)
private abbrev e1549 : Expr := (Expr.lam e577 e1548)
private abbrev e1534 : Expr := (Expr.const 18 [(Level.param 0)])
private abbrev e1535 : Expr := (Expr.app e1534 e45)
private abbrev e1536 : Expr := (Expr.app e1535 e7)
private abbrev e1537 : Expr := (Expr.app e1536 e5)
private abbrev e1538 : Expr := (Expr.app e1537 e8)
private abbrev e1539 : Expr := (Expr.lam e1529 e1538)
private abbrev e1540 : Expr := (Expr.lam e1528 e1539)
private abbrev e1541 : Expr := (Expr.lam e577 e1540)
private abbrev e1542 : Expr := (Expr.lam e1432 e1541)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4974 : Expr := (Expr.app e37 e4972)
private abbrev e5315 : Expr := (Expr.app e541 e7)
private abbrev e5316 : Expr := (Expr.app e5315 e5)
private abbrev e5317 : Expr := (Expr.pi e5316 e8)
private abbrev e5318 : Expr := (Expr.pi e1 e5317)
private abbrev e5319 : Expr := (Expr.pi e0 e5318)
private abbrev e537 : Expr := (Expr.const 31 [Level.zero])
private abbrev e5320 : Expr := (Expr.pi e543 e1)
private abbrev e5321 : Expr := (Expr.pi e1 e5320)
private abbrev e538 : Expr := (Expr.app e537 e1)
private abbrev e555 : Expr := (Expr.const 32 [])
private abbrev e5415 : Expr := (Expr.pi e1 e0)
private abbrev e5416 : Expr := (Expr.app e437 e8)
private abbrev e5417 : Expr := (Expr.app e5416 e5)
private abbrev e5418 : Expr := (Expr.pi e5417 e360)
private abbrev e5419 : Expr := (Expr.pi e1 e5418)
private abbrev e5420 : Expr := (Expr.const 13 [(Level.succ Level.zero)])
private abbrev e5421 : Expr := (Expr.app e5420 e8)
private abbrev e5422 : Expr := (Expr.app e5421 e7)
private abbrev e5423 : Expr := (Expr.app e5422 e5)
private abbrev e5424 : Expr := (Expr.proj 7 0 e5423)
private abbrev e5425 : Expr := (Expr.lam e5419 e5424)
private abbrev e5426 : Expr := (Expr.lam e1 e5425)
private abbrev e5427 : Expr := (Expr.lam e5415 e5426)
private abbrev e5450 : Expr := (Expr.const 3 [(Level.succ Level.zero)])
private abbrev e5451 : Expr := (Expr.const 7 [(Level.succ Level.zero),(Level.succ Level.zero)])
private abbrev e5452 : Expr := (Expr.app e5451 e345)
private abbrev e5453 : Expr := (Expr.app e437 e45)
private abbrev e5454 : Expr := (Expr.app e5453 e5)
private abbrev e5455 : Expr := (Expr.app e5452 e5454)
private abbrev e5456 : Expr := (Expr.lam e1 e5455)
private abbrev e5457 : Expr := (Expr.app e5450 e5456)
private abbrev e5458 : Expr := (Expr.const 8 [(Level.succ Level.zero),(Level.succ Level.zero)])
private abbrev e5459 : Expr := (Expr.app e5458 e398)
private abbrev e5460 : Expr := (Expr.const 4 [(Level.succ Level.zero)])
private abbrev e5461 : Expr := (Expr.app e5459 e5460)
private abbrev e5462 : Expr := (Expr.const 5 [(Level.succ Level.zero)])
private abbrev e5463 : Expr := (Expr.app e340 e5462)
private abbrev e5464 : Expr := (Expr.app e5461 e5463)
private abbrev e5465 : Expr := (Expr.app e5464 e5462)
private abbrev e5466 : Expr := (Expr.app e5457 e5465)
private abbrev e5467 : Expr := (Expr.app e5458 e407)
private abbrev e5468 : Expr := (Expr.app e5451 e100)
private abbrev e5469 : Expr := (Expr.app e437 e50)
private abbrev e5470 : Expr := (Expr.app e5469 e7)
private abbrev e5471 : Expr := (Expr.app e5468 e5470)
private abbrev e5472 : Expr := (Expr.app e5467 e5471)
private abbrev e5473 : Expr := (Expr.app e5472 e415)
private abbrev e5474 : Expr := (Expr.app e5473 e5)
private abbrev e5475 : Expr := (Expr.lam e5455 e5474)
private abbrev e5476 : Expr := (Expr.lam e1 e5475)
private abbrev e5477 : Expr := (Expr.app e5466 e5476)
private abbrev e5478 : Expr := (Expr.app e5477 e7)
private abbrev e5479 : Expr := (Expr.lam e5419 e5478)
private abbrev e5480 : Expr := (Expr.lam e1 e5479)
private abbrev e5481 : Expr := (Expr.lam e5415 e5480)
private abbrev e5527 : Expr := (Expr.lam e5316 e533)
private abbrev e5528 : Expr := (Expr.lam e1 e5527)
private abbrev e5529 : Expr := (Expr.lam e0 e5528)
private abbrev e5530 : Expr := (Expr.app e5529 e1)
private abbrev e5533 : Expr := (Expr.lam e543 e533)
private abbrev e5534 : Expr := (Expr.lam e1 e5533)
private abbrev e5543 : Expr := (Expr.app e5450 e45)
private abbrev e5692 : Expr := (Expr.app e5543 e7)
private abbrev e5693 : Expr := (Expr.app e5692 e468)
private abbrev e5694 : Expr := (Expr.app e5693 e8)
private abbrev e5695 : Expr := (Expr.lam e458 e5694)
private abbrev e5696 : Expr := (Expr.lam e456 e5695)
private abbrev e5697 : Expr := (Expr.lam e1 e5696)
private abbrev e5698 : Expr := (Expr.lam e5415 e5697)
private abbrev e1971 : Expr := (Expr.const 11 [(Level.succ Level.zero)])
private abbrev e5950 : Expr := (Expr.pi e0 e22)
private abbrev e576 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e1808 : Expr := (Expr.pi e577 e9)
private abbrev e4145 : Expr := (Expr.pi e577 e1808)
private abbrev e578 : Expr := (Expr.app e576 e577)
private abbrev e660 : Expr := (Expr.const 21 [])
private abbrev e5937 : Expr := (Expr.app e660 e4964)
private abbrev e5946 : Expr := (Expr.app e5937 e4972)
private abbrev e5947 : Expr := (Expr.app e578 e5946)
private abbrev e5948 : Expr := (Expr.app e5947 e636)
private abbrev e5965 : Expr := (Expr.fvar 2 e1)
private abbrev e6030 : Expr := (Expr.app e542 e683)
private abbrev e6031 : Expr := (Expr.pi e6030 e1)
private abbrev e684 : Expr := (Expr.app e538 e683)
private abbrev e685 : Expr := (Expr.app e555 e683)
private abbrev e686 : Expr := (Expr.app e684 e685)
private abbrev e687 : Expr := (Expr.app e660 e686)
private abbrev e6171 : Expr := (Expr.app e5427 e581)
private abbrev e6175 : Expr := (Expr.app e581 e7)
private abbrev e6176 : Expr := (Expr.pi e585 e6175)
private abbrev e6177 : Expr := (Expr.pi e1 e6176)
private abbrev e6178 : Expr := (Expr.app e5420 e581)
private abbrev e6179 : Expr := (Expr.app e6178 e7)
private abbrev e6180 : Expr := (Expr.app e6179 e5)
private abbrev e6181 : Expr := (Expr.proj 7 0 e6180)
private abbrev e6182 : Expr := (Expr.lam e6177 e6181)
private abbrev e6183 : Expr := (Expr.lam e1 e6182)
private abbrev e6193 : Expr := (Expr.app e5481 e581)
private abbrev e6196 : Expr := (Expr.app e581 e5)
private abbrev e6197 : Expr := (Expr.app e5451 e6196)
private abbrev e6198 : Expr := (Expr.app e6197 e585)
private abbrev e6199 : Expr := (Expr.lam e1 e6198)
private abbrev e6200 : Expr := (Expr.app e5450 e6199)
private abbrev e6201 : Expr := (Expr.app e581 e339)
private abbrev e6202 : Expr := (Expr.app e5458 e6201)
private abbrev e6203 : Expr := (Expr.app e6202 e5460)
private abbrev e6204 : Expr := (Expr.app e6203 e5463)
private abbrev e6205 : Expr := (Expr.app e6204 e5462)
private abbrev e6206 : Expr := (Expr.app e6200 e6205)
private abbrev e6207 : Expr := (Expr.app e581 e40)
private abbrev e6208 : Expr := (Expr.app e5458 e6207)
private abbrev e6209 : Expr := (Expr.app e5451 e6175)
private abbrev e6210 : Expr := (Expr.app e6209 e628)
private abbrev e6211 : Expr := (Expr.app e6208 e6210)
private abbrev e6212 : Expr := (Expr.app e6211 e415)
private abbrev e6213 : Expr := (Expr.app e6212 e5)
private abbrev e6214 : Expr := (Expr.lam e6198 e6213)
private abbrev e6215 : Expr := (Expr.lam e1 e6214)
private abbrev e6216 : Expr := (Expr.app e6206 e6215)
private abbrev e6217 : Expr := (Expr.app e6216 e7)
private abbrev e6218 : Expr := (Expr.lam e6177 e6217)
private abbrev e6219 : Expr := (Expr.lam e1 e6218)
private abbrev e6241 : Expr := (Expr.app e6199 e339)
private abbrev e6242 : Expr := (Expr.app e6199 e5)
private abbrev e6243 : Expr := (Expr.app e6199 e40)
private abbrev e6244 : Expr := (Expr.pi e6242 e6243)
private abbrev e6245 : Expr := (Expr.pi e1 e6244)
private abbrev e771 : Expr := (Expr.app e7 e5)
private abbrev e6246 : Expr := (Expr.app e6200 e8)
private abbrev e6247 : Expr := (Expr.app e6246 e7)
private abbrev e6248 : Expr := (Expr.app e6247 e5)
private abbrev e6249 : Expr := (Expr.app e771 e6248)
private abbrev e6250 : Expr := (Expr.lam e1 e6249)
private abbrev e6251 : Expr := (Expr.lam e6245 e6250)
private abbrev e6252 : Expr := (Expr.lam e6241 e6251)
private abbrev e342 : Expr := (Expr.app e45 e40)
private abbrev e343 : Expr := (Expr.pi e341 e342)
private abbrev e344 : Expr := (Expr.pi e1 e343)
private abbrev e5545 : Expr := (Expr.app e5543 e8)
private abbrev e5547 : Expr := (Expr.app e5545 e7)
private abbrev e5549 : Expr := (Expr.app e5547 e5)
private abbrev e5551 : Expr := (Expr.app e771 e5549)
private abbrev e5553 : Expr := (Expr.lam e1 e5551)
private abbrev e5555 : Expr := (Expr.lam e344 e5553)
private abbrev e5557 : Expr := (Expr.lam e340 e5555)
private abbrev e5559 : Expr := (Expr.lam e5415 e5557)
private abbrev e6237 : Expr := (Expr.app e5559 e6199)
private abbrev e6224 : Expr := (Expr.app e655 e339)
private abbrev e6225 : Expr := (Expr.app e6224 e5462)
private abbrev e6226 : Expr := (Expr.app e6203 e6225)
private abbrev e6227 : Expr := (Expr.app e6226 e5462)
private abbrev e6253 : Expr := (Expr.app e6252 e6227)
private abbrev e6238 : Expr := (Expr.app e6237 e6227)
private abbrev e6228 : Expr := (Expr.app e6200 e6227)
private abbrev e6254 : Expr := (Expr.app e6228 e7)
private abbrev e6255 : Expr := (Expr.app e6254 e5)
private abbrev e6256 : Expr := (Expr.app e771 e6255)
private abbrev e6257 : Expr := (Expr.lam e1 e6256)
private abbrev e6258 : Expr := (Expr.lam e6245 e6257)
private abbrev e6229 : Expr := (Expr.app e655 e40)
private abbrev e6230 : Expr := (Expr.app e6229 e5)
private abbrev e6231 : Expr := (Expr.app e6211 e6230)
private abbrev e6232 : Expr := (Expr.app e6231 e5)
private abbrev e6233 : Expr := (Expr.lam e6198 e6232)
private abbrev e6234 : Expr := (Expr.lam e1 e6233)
private abbrev e6259 : Expr := (Expr.app e6258 e6234)
private abbrev e6239 : Expr := (Expr.app e6238 e6234)
private abbrev e6260 : Expr := (Expr.app e6234 e5)
private abbrev e6235 : Expr := (Expr.app e6228 e6234)
private abbrev e6261 : Expr := (Expr.app e6235 e5)
private abbrev e6262 : Expr := (Expr.app e6260 e6261)
private abbrev e6263 : Expr := (Expr.lam e1 e6262)
private abbrev e5627 : Expr := (Expr.pi e1 e5415)
private abbrev e6306 : Expr := (Expr.app e1971 e606)
private abbrev e6307 : Expr := (Expr.app e6306 e50)
private abbrev e6308 : Expr := (Expr.app e6307 e609)
private abbrev e6309 : Expr := (Expr.app e1971 e613)
private abbrev e6310 : Expr := (Expr.app e6309 e50)
private abbrev e6311 : Expr := (Expr.app e6310 e341)
private abbrev e6312 : Expr := (Expr.app e6311 e617)
private abbrev e6313 : Expr := (Expr.lam e1 e6312)
private abbrev e6314 : Expr := (Expr.app e6308 e6313)
private abbrev e6315 : Expr := (Expr.lam e597 e6314)
private abbrev e6316 : Expr := (Expr.lam e593 e6315)
private abbrev e6317 : Expr := (Expr.lam e590 e6316)
private abbrev e6318 : Expr := (Expr.lam e1 e6317)
private abbrev e6319 : Expr := (Expr.lam e1 e6318)
private abbrev e6320 : Expr := (Expr.lam e5627 e6319)
private abbrev e6321 : Expr := (Expr.app e6320 e631)
private abbrev e6328 : Expr := (Expr.app e631 e339)
private abbrev e6329 : Expr := (Expr.app e6328 e5)
private abbrev e6330 : Expr := (Expr.pi e1 e6329)
private abbrev e6331 : Expr := (Expr.app e631 e445)
private abbrev e6332 : Expr := (Expr.app e6331 e339)
private abbrev e6333 : Expr := (Expr.pi e1 e6332)
private abbrev e6334 : Expr := (Expr.app e631 e40)
private abbrev e6335 : Expr := (Expr.app e6334 e445)
private abbrev e6336 : Expr := (Expr.pi e1 e6335)
private abbrev e6337 : Expr := (Expr.pi e1 e6336)
private abbrev e6338 : Expr := (Expr.app e631 e5)
private abbrev e6339 : Expr := (Expr.app e6338 e50)
private abbrev e6340 : Expr := (Expr.lam e1 e6339)
private abbrev e6341 : Expr := (Expr.app e1971 e6340)
private abbrev e6342 : Expr := (Expr.app e6341 e50)
private abbrev e6343 : Expr := (Expr.app e6342 e609)
private abbrev e6344 : Expr := (Expr.app e6334 e5)
private abbrev e6345 : Expr := (Expr.lam e1 e6344)
private abbrev e6346 : Expr := (Expr.app e1971 e6345)
private abbrev e6347 : Expr := (Expr.app e6346 e50)
private abbrev e6348 : Expr := (Expr.app e6347 e341)
private abbrev e6349 : Expr := (Expr.app e6348 e617)
private abbrev e6350 : Expr := (Expr.lam e1 e6349)
private abbrev e6351 : Expr := (Expr.app e6343 e6350)
private abbrev e6352 : Expr := (Expr.lam e6337 e6351)
private abbrev e6353 : Expr := (Expr.lam e6333 e6352)
private abbrev e6354 : Expr := (Expr.lam e6330 e6353)
private abbrev e6355 : Expr := (Expr.lam e1 e6354)
private abbrev e6356 : Expr := (Expr.lam e1 e6355)
private abbrev e6751 : Expr := (Expr.fvar 3 e1)
private abbrev e7638 : Expr := (Expr.fvar 6 e1)
private abbrev e7669 : Expr := (Expr.pi e9 e842)
private abbrev e7670 : Expr := (Expr.pi e5 e7669)
private abbrev e7671 : Expr := (Expr.pi e9 e7670)
private abbrev e846 : Expr := (Expr.const 173 [Level.zero])
private abbrev e8806 : Expr := (Expr.app e576 e7)
private abbrev e8807 : Expr := (Expr.app e8806 e5)
private abbrev e8808 : Expr := (Expr.app e8807 e5)
private abbrev e8809 : Expr := (Expr.pi e5 e8808)
private abbrev e8810 : Expr := (Expr.pi e0 e8809)
private abbrev e1249 : Expr := (Expr.const 171 [(Level.succ Level.zero)])
private abbrev e8812 : Expr := (Expr.app e846 e7)
private abbrev e8813 : Expr := (Expr.app e8812 e5)
private abbrev e8814 : Expr := (Expr.app e8813 e7)
private abbrev e8815 : Expr := (Expr.app e8814 e5)
private abbrev e8816 : Expr := (Expr.pi e5 e8815)
private abbrev e8817 : Expr := (Expr.pi e9 e8816)
private abbrev e1259 : Expr := (Expr.const 174 [Level.zero])
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e8865 : Expr := (Expr.pi e28 e461)
private abbrev e1284 : Expr := (Expr.const 11 [Level.zero])
private abbrev e8877 : Expr := (Expr.app e5530 e683)
private abbrev e8878 : Expr := (Expr.app e8877 e685)
private abbrev e8879 : Expr := (Expr.app e5534 e683)
private abbrev e8880 : Expr := (Expr.lam e6030 e533)
private abbrev e8881 : Expr := (Expr.app e8880 e685)
private abbrev e8882 : Expr := (Expr.proj 28 0 e685)
private abbrev e8883 : Expr := (Expr.app e554 e683)
private abbrev e8884 : Expr := (Expr.app e551 e683)
private abbrev e8885 : Expr := (Expr.app e8884 e683)
private abbrev e5987 : Expr := (Expr.pi e5948 e9)
private abbrev e5951 : Expr := (Expr.fvar 2 e5948)
private abbrev e5938 : Expr := (Expr.app e5937 e5)
private abbrev e5939 : Expr := (Expr.app e578 e5938)
private abbrev e5940 : Expr := (Expr.app e5939 e636)
private abbrev e5988 : Expr := (Expr.pi e5940 e9)
private abbrev e5989 : Expr := (Expr.pi e1 e5988)
private abbrev e661 : Expr := (Expr.app e660 e7)
private abbrev e662 : Expr := (Expr.app e661 e5)
private abbrev e663 : Expr := (Expr.app e578 e662)
private abbrev e664 : Expr := (Expr.app e663 e636)
private abbrev e680 : Expr := (Expr.pi e664 e9)
private abbrev e681 : Expr := (Expr.pi e1 e680)
private abbrev e682 : Expr := (Expr.pi e1 e681)
private abbrev e9163 : Expr := (Expr.app e660 e4972)
private abbrev e9174 : Expr := (Expr.app e9163 e5965)
private abbrev e9175 : Expr := (Expr.app e578 e9174)
private abbrev e9176 : Expr := (Expr.app e9175 e636)
private abbrev e9186 : Expr := (Expr.app e687 e4972)
private abbrev e9187 : Expr := (Expr.app e578 e9186)
private abbrev e9188 : Expr := (Expr.app e9187 e636)
private abbrev e9143 : Expr := (Expr.fvar 0 e682)
private abbrev e688 : Expr := (Expr.app e687 e5)
private abbrev e689 : Expr := (Expr.app e578 e688)
private abbrev e690 : Expr := (Expr.app e689 e636)
private abbrev e9194 : Expr := (Expr.pi e690 e9)
private abbrev e9195 : Expr := (Expr.pi e1 e9194)
private abbrev e9144 : Expr := (Expr.app e9143 e686)
private abbrev e9196 : Expr := (Expr.pi e9188 e9)
private abbrev e9189 : Expr := (Expr.app e9144 e4972)
private abbrev e9192 : Expr := (Expr.fvar 2 e9188)
private abbrev e9193 : Expr := (Expr.app e9189 e9192)
private abbrev e9190 : Expr := (Expr.app e9189 e5)
private abbrev e9191 : Expr := (Expr.pi e9188 e9190)
private abbrev e9145 : Expr := (Expr.app e9144 e7)
private abbrev e9146 : Expr := (Expr.app e9145 e5)
private abbrev e9147 : Expr := (Expr.pi e690 e9146)
private abbrev e9148 : Expr := (Expr.pi e1 e9147)
private abbrev e9198 : Expr := (Expr.app e660 e4974)
private abbrev e9207 : Expr := (Expr.app e37 e5965)
private abbrev e9208 : Expr := (Expr.app e9198 e9207)
private abbrev e9209 : Expr := (Expr.app e578 e9208)
private abbrev e9210 : Expr := (Expr.app e9209 e636)
private abbrev e9216 : Expr := (Expr.app e9198 e5)
private abbrev e9217 : Expr := (Expr.app e578 e9216)
private abbrev e9218 : Expr := (Expr.app e9217 e636)
private abbrev e9219 : Expr := (Expr.pi e9218 e9)
private abbrev e9220 : Expr := (Expr.pi e1 e9219)
private abbrev e9202 : Expr := (Expr.app e9143 e4974)
private abbrev e9221 : Expr := (Expr.pi e9210 e9)
private abbrev e9211 : Expr := (Expr.app e9202 e9207)
private abbrev e9214 : Expr := (Expr.fvar 3 e9210)
private abbrev e9215 : Expr := (Expr.app e9211 e9214)
private abbrev e9212 : Expr := (Expr.app e9211 e5)
private abbrev e9213 : Expr := (Expr.pi e9210 e9212)
private abbrev e9199 : Expr := (Expr.app e9198 e445)
private abbrev e9200 : Expr := (Expr.app e578 e9199)
private abbrev e9201 : Expr := (Expr.app e9200 e636)
private abbrev e9203 : Expr := (Expr.app e9202 e40)
private abbrev e9204 : Expr := (Expr.app e9203 e5)
private abbrev e9205 : Expr := (Expr.pi e9201 e9204)
private abbrev e9206 : Expr := (Expr.pi e1 e9205)
private abbrev e696 : Expr := (Expr.app e660 e40)
private abbrev e697 : Expr := (Expr.app e696 e445)
private abbrev e698 : Expr := (Expr.app e578 e697)
private abbrev e699 : Expr := (Expr.app e698 e636)
private abbrev e38 : Expr := (Expr.app e37 e8)
private abbrev e9149 : Expr := (Expr.app e9143 e38)
private abbrev e9150 : Expr := (Expr.app e9149 e40)
private abbrev e9151 : Expr := (Expr.app e9150 e5)
private abbrev e9152 : Expr := (Expr.pi e699 e9151)
private abbrev e9153 : Expr := (Expr.pi e1 e9152)
private abbrev e9154 : Expr := (Expr.pi e1 e9153)
private abbrev e9164 : Expr := (Expr.app e9163 e5)
private abbrev e9165 : Expr := (Expr.app e578 e9164)
private abbrev e9166 : Expr := (Expr.app e9165 e636)
private abbrev e9223 : Expr := (Expr.pi e9166 e9)
private abbrev e9224 : Expr := (Expr.pi e1 e9223)
private abbrev e9167 : Expr := (Expr.app e9143 e4972)
private abbrev e9225 : Expr := (Expr.pi e9176 e9)
private abbrev e9177 : Expr := (Expr.app e9167 e5965)
private abbrev e9182 : Expr := (Expr.fvar 3 e9176)
private abbrev e9183 : Expr := (Expr.app e9177 e9182)
private abbrev e9184 : Expr := (Expr.pi e9154 e9183)
private abbrev e9222 : Expr := (Expr.fvar 4 e9154)
private abbrev e9185 : Expr := (Expr.pi e9148 e9184)
private abbrev e9197 : Expr := (Expr.fvar 4 e9148)
private abbrev e9178 : Expr := (Expr.app e9177 e8)
private abbrev e9179 : Expr := (Expr.pi e9154 e9178)
private abbrev e9180 : Expr := (Expr.pi e9148 e9179)
private abbrev e9181 : Expr := (Expr.pi e9176 e9180)
private abbrev e9168 : Expr := (Expr.app e9167 e45)
private abbrev e9169 : Expr := (Expr.app e9168 e8)
private abbrev e9170 : Expr := (Expr.pi e9154 e9169)
private abbrev e9171 : Expr := (Expr.pi e9148 e9170)
private abbrev e9172 : Expr := (Expr.pi e9166 e9171)
private abbrev e9173 : Expr := (Expr.pi e1 e9172)
private abbrev e9155 : Expr := (Expr.app e9143 e50)
private abbrev e9156 : Expr := (Expr.app e9155 e45)
private abbrev e9157 : Expr := (Expr.app e9156 e8)
private abbrev e9158 : Expr := (Expr.pi e9154 e9157)
private abbrev e9159 : Expr := (Expr.pi e9148 e9158)
private abbrev e9160 : Expr := (Expr.pi e664 e9159)
private abbrev e9161 : Expr := (Expr.pi e1 e9160)
private abbrev e9162 : Expr := (Expr.pi e1 e9161)
private abbrev e691 : Expr := (Expr.app e69 e686)
private abbrev e692 : Expr := (Expr.app e691 e7)
private abbrev e693 : Expr := (Expr.app e692 e5)
private abbrev e694 : Expr := (Expr.pi e690 e693)
private abbrev e695 : Expr := (Expr.pi e1 e694)
private abbrev e700 : Expr := (Expr.app e147 e38)
private abbrev e701 : Expr := (Expr.app e700 e40)
private abbrev e702 : Expr := (Expr.app e701 e5)
private abbrev e703 : Expr := (Expr.pi e699 e702)
private abbrev e704 : Expr := (Expr.pi e1 e703)
private abbrev e705 : Expr := (Expr.pi e1 e704)
private abbrev e220 : Expr := (Expr.app e219 e8)
private abbrev e706 : Expr := (Expr.pi e705 e220)
private abbrev e707 : Expr := (Expr.pi e695 e706)
private abbrev e708 : Expr := (Expr.pi e664 e707)
private abbrev e709 : Expr := (Expr.pi e1 e708)
private abbrev e710 : Expr := (Expr.pi e1 e709)
private abbrev e711 : Expr := (Expr.pi e682 e710)
private abbrev e9318 : Expr := (Expr.app e660 e6751)
private abbrev e9319 : Expr := (Expr.app e9318 e5965)
private abbrev e9320 : Expr := (Expr.app e578 e9319)
private abbrev e9321 : Expr := (Expr.app e9320 e636)
private abbrev e9328 : Expr := (Expr.app e9318 e5)
private abbrev e9329 : Expr := (Expr.app e578 e9328)
private abbrev e9330 : Expr := (Expr.app e9329 e636)
private abbrev e9331 : Expr := (Expr.pi e9330 e9)
private abbrev e9332 : Expr := (Expr.pi e1 e9331)
private abbrev e9322 : Expr := (Expr.app e9143 e6751)
private abbrev e9333 : Expr := (Expr.pi e9321 e9)
private abbrev e9323 : Expr := (Expr.app e9322 e5965)
private abbrev e9326 : Expr := (Expr.fvar 4 e9321)
private abbrev e9327 : Expr := (Expr.app e9323 e9326)
private abbrev e9324 : Expr := (Expr.app e9323 e5)
private abbrev e9325 : Expr := (Expr.pi e9321 e9324)
private abbrev e1296 : Expr := (Expr.app e660 e5)
private abbrev e9266 : Expr := (Expr.app e1296 e5965)
private abbrev e9267 : Expr := (Expr.app e578 e9266)
private abbrev e9268 : Expr := (Expr.app e9267 e636)
private abbrev e9226 : Expr := (Expr.app e9143 e7)
private abbrev e9269 : Expr := (Expr.app e9226 e5965)
private abbrev e9270 : Expr := (Expr.app e9269 e5)
private abbrev e9271 : Expr := (Expr.pi e9268 e9270)
private abbrev e9272 : Expr := (Expr.lam e1 e9271)
private abbrev e9334 : Expr := (Expr.app e9272 e339)
private abbrev e9335 : Expr := (Expr.app e9272 e445)
private abbrev e9336 : Expr := (Expr.pi e1 e9335)
private abbrev e9337 : Expr := (Expr.app e9272 e8)
private abbrev e9338 : Expr := (Expr.pi e9336 e9337)
private abbrev e9339 : Expr := (Expr.pi e9334 e9338)
private abbrev e9340 : Expr := (Expr.pi e1 e9339)
private abbrev e9273 : Expr := (Expr.app e1284 e9272)
private abbrev e9341 : Expr := (Expr.app e9272 e4972)
private abbrev e9342 : Expr := (Expr.pi e9336 e9341)
private abbrev e9343 : Expr := (Expr.pi e9334 e9342)
private abbrev e9274 : Expr := (Expr.app e9273 e4972)
private abbrev e1342 : Expr := (Expr.app e660 e339)
private abbrev e9275 : Expr := (Expr.app e1342 e5965)
private abbrev e9276 : Expr := (Expr.app e578 e9275)
private abbrev e9277 : Expr := (Expr.app e9276 e636)
private abbrev e9346 : Expr := (Expr.app e687 e5965)
private abbrev e9347 : Expr := (Expr.app e578 e9346)
private abbrev e9348 : Expr := (Expr.app e9347 e636)
private abbrev e9349 : Expr := (Expr.app e9144 e5965)
private abbrev e9350 : Expr := (Expr.app e9349 e5)
private abbrev e9351 : Expr := (Expr.pi e9348 e9350)
private abbrev e9299 : Expr := (Expr.app e9197 e5965)
private abbrev e9344 : Expr := (Expr.fvar 5 e9277)
private abbrev e9352 : Expr := (Expr.app e9349 e9344)
private abbrev e9345 : Expr := (Expr.app e9299 e9344)
private abbrev e9353 : Expr := (Expr.pi e9277 e9350)
private abbrev e9300 : Expr := (Expr.app e9299 e5)
private abbrev e9301 : Expr := (Expr.lam e9277 e9300)
private abbrev e9354 : Expr := (Expr.app e9143 e339)
private abbrev e9355 : Expr := (Expr.app e9354 e5965)
private abbrev e9356 : Expr := (Expr.app e9355 e5)
private abbrev e9357 : Expr := (Expr.pi e9277 e9356)
private abbrev e9358 : Expr := (Expr.fvar 3 e9277)
private abbrev e9360 : Expr := (Expr.app e9349 e9358)
private abbrev e9359 : Expr := (Expr.app e9355 e9358)
private abbrev e9302 : Expr := (Expr.app e9274 e9301)
private abbrev e8690 : Expr := (Expr.app e37 e7638)
private abbrev e9361 : Expr := (Expr.app e660 e8690)
private abbrev e9362 : Expr := (Expr.app e9361 e5965)
private abbrev e9363 : Expr := (Expr.app e578 e9362)
private abbrev e9364 : Expr := (Expr.app e9363 e636)
private abbrev e9426 : Expr := (Expr.fvar 7 e1)
private abbrev e9427 : Expr := (Expr.app e9361 e9426)
private abbrev e9428 : Expr := (Expr.app e578 e9427)
private abbrev e9429 : Expr := (Expr.app e9428 e636)
private abbrev e9365 : Expr := (Expr.app e9361 e5)
private abbrev e9366 : Expr := (Expr.app e578 e9365)
private abbrev e9367 : Expr := (Expr.app e9366 e636)
private abbrev e9435 : Expr := (Expr.pi e9367 e9)
private abbrev e9436 : Expr := (Expr.pi e1 e9435)
private abbrev e9368 : Expr := (Expr.app e9143 e8690)
private abbrev e9437 : Expr := (Expr.pi e9429 e9)
private abbrev e9430 : Expr := (Expr.app e9368 e9426)
private abbrev e9433 : Expr := (Expr.fvar 8 e9429)
private abbrev e9434 : Expr := (Expr.app e9430 e9433)
private abbrev e9431 : Expr := (Expr.app e9430 e5)
private abbrev e9432 : Expr := (Expr.pi e9429 e9431)
private abbrev e9369 : Expr := (Expr.app e9368 e7)
private abbrev e9370 : Expr := (Expr.app e9369 e5)
private abbrev e9371 : Expr := (Expr.pi e9367 e9370)
private abbrev e9372 : Expr := (Expr.lam e1 e9371)
private abbrev e9438 : Expr := (Expr.app e9372 e339)
private abbrev e9439 : Expr := (Expr.app e9372 e445)
private abbrev e9440 : Expr := (Expr.pi e1 e9439)
private abbrev e9441 : Expr := (Expr.app e9372 e8)
private abbrev e9442 : Expr := (Expr.pi e9440 e9441)
private abbrev e9443 : Expr := (Expr.pi e9438 e9442)
private abbrev e9444 : Expr := (Expr.pi e1 e9443)
private abbrev e9373 : Expr := (Expr.app e1284 e9372)
private abbrev e9445 : Expr := (Expr.app e9372 e5965)
private abbrev e9446 : Expr := (Expr.pi e9440 e9445)
private abbrev e9447 : Expr := (Expr.pi e9438 e9446)
private abbrev e9374 : Expr := (Expr.app e9373 e5965)
private abbrev e9375 : Expr := (Expr.app e9361 e339)
private abbrev e9376 : Expr := (Expr.app e578 e9375)
private abbrev e9377 : Expr := (Expr.app e9376 e636)
private abbrev e9472 : Expr := (Expr.pi e9 e1368)
private abbrev e1370 : Expr := (Expr.const 156 [Level.zero])
private abbrev e9473 : Expr := (Expr.pi e9377 e9)
private abbrev e9378 : Expr := (Expr.app e9368 e339)
private abbrev e9448 : Expr := (Expr.fvar 7 e9377)
private abbrev e9449 : Expr := (Expr.app e9378 e9448)
private abbrev e9474 : Expr := (Expr.pi e761 e9449)
private abbrev e9450 : Expr := (Expr.app e1370 e9449)
private abbrev e8013 : Expr := (Expr.app e576 e8)
private abbrev e8014 : Expr := (Expr.app e8013 e7)
private abbrev e8015 : Expr := (Expr.app e8014 e5)
private abbrev e9475 : Expr := (Expr.pi e8015 e9)
private abbrev e9476 : Expr := (Expr.pi e7 e9475)
private abbrev e8016 : Expr := (Expr.app e576 e45)
private abbrev e9477 : Expr := (Expr.app e8016 e8)
private abbrev e9478 : Expr := (Expr.app e9477 e5)
private abbrev e9479 : Expr := (Expr.app e1249 e50)
private abbrev e9480 : Expr := (Expr.app e9479 e45)
private abbrev e9481 : Expr := (Expr.app e609 e9480)
private abbrev e9482 : Expr := (Expr.pi e9481 e80)
private abbrev e9483 : Expr := (Expr.pi e9478 e9482)
private abbrev e9484 : Expr := (Expr.pi e8 e9483)
private abbrev e9485 : Expr := (Expr.pi e9476 e9484)
private abbrev e9486 : Expr := (Expr.pi e5 e9485)
private abbrev e9487 : Expr := (Expr.pi e0 e9486)
private abbrev e1393 : Expr := (Expr.const 953 [Level.zero,(Level.succ Level.zero)])
private abbrev e1728 : Expr := (Expr.app e578 e7)
private abbrev e1729 : Expr := (Expr.app e1728 e5)
private abbrev e9488 : Expr := (Expr.pi e1729 e9)
private abbrev e9489 : Expr := (Expr.pi e577 e9488)
private abbrev e9490 : Expr := (Expr.app e578 e8)
private abbrev e9491 : Expr := (Expr.app e9490 e5)
private abbrev e1425 : Expr := (Expr.app e1249 e577)
private abbrev e9492 : Expr := (Expr.app e1425 e45)
private abbrev e9493 : Expr := (Expr.app e609 e9492)
private abbrev e9494 : Expr := (Expr.pi e9493 e80)
private abbrev e9495 : Expr := (Expr.pi e9491 e9494)
private abbrev e9496 : Expr := (Expr.pi e577 e9495)
private abbrev e9497 : Expr := (Expr.pi e9489 e9496)
private abbrev e9498 : Expr := (Expr.pi e577 e9497)
private abbrev e1394 : Expr := (Expr.app e1393 e577)
private abbrev e9382 : Expr := (Expr.app e9376 e5)
private abbrev e9499 : Expr := (Expr.pi e9382 e9)
private abbrev e9500 : Expr := (Expr.pi e577 e9499)
private abbrev e9501 : Expr := (Expr.app e8 e9375)
private abbrev e9399 : Expr := (Expr.app e1425 e9375)
private abbrev e9502 : Expr := (Expr.app e9501 e9399)
private abbrev e9503 : Expr := (Expr.pi e9502 e80)
private abbrev e9504 : Expr := (Expr.pi e9382 e9503)
private abbrev e9505 : Expr := (Expr.pi e577 e9504)
private abbrev e9506 : Expr := (Expr.pi e9500 e9505)
private abbrev e9381 : Expr := (Expr.app e1394 e9375)
private abbrev e9507 : Expr := (Expr.fvar 8 e577)
private abbrev e9508 : Expr := (Expr.app e9376 e9507)
private abbrev e1401 : Expr := (Expr.app e578 e636)
private abbrev e9509 : Expr := (Expr.app e1401 e9507)
private abbrev e9520 : Expr := (Expr.pi e9377 e7669)
private abbrev e9383 : Expr := (Expr.app e846 e9377)
private abbrev e9451 : Expr := (Expr.app e9383 e9448)
private abbrev e9521 : Expr := (Expr.pi e9508 e9)
private abbrev e9510 : Expr := (Expr.app e9451 e9508)
private abbrev e9515 : Expr := (Expr.fvar 9 e9508)
private abbrev e9516 : Expr := (Expr.app e9510 e9515)
private abbrev e9517 : Expr := (Expr.pi e9516 e761)
private abbrev e9522 : Expr := (Expr.fvar 10 e9516)
private abbrev e9518 : Expr := (Expr.pi e9509 e9517)
private abbrev e9519 : Expr := (Expr.fvar 10 e9509)
private abbrev e9511 : Expr := (Expr.app e9510 e7)
private abbrev e9512 : Expr := (Expr.pi e9511 e761)
private abbrev e9513 : Expr := (Expr.pi e9509 e9512)
private abbrev e9514 : Expr := (Expr.lam e9508 e9513)
private abbrev e1402 : Expr := (Expr.app e1401 e7)
private abbrev e9385 : Expr := (Expr.app e9376 e8)
private abbrev e9452 : Expr := (Expr.app e9451 e9385)
private abbrev e9453 : Expr := (Expr.app e9452 e7)
private abbrev e9454 : Expr := (Expr.pi e9453 e761)
private abbrev e9455 : Expr := (Expr.pi e1402 e9454)
private abbrev e9456 : Expr := (Expr.lam e9382 e9455)
private abbrev e9457 : Expr := (Expr.lam e577 e9456)
private abbrev e9523 : Expr := (Expr.app e9457 e9375)
private abbrev e9524 : Expr := (Expr.app e9523 e9399)
private abbrev e9525 : Expr := (Expr.app e9457 e8)
private abbrev e9526 : Expr := (Expr.app e9525 e7)
private abbrev e9527 : Expr := (Expr.pi e9524 e9526)
private abbrev e9528 : Expr := (Expr.pi e9382 e9527)
private abbrev e9529 : Expr := (Expr.pi e577 e9528)
private abbrev e9458 : Expr := (Expr.app e9381 e9457)
private abbrev e9530 : Expr := (Expr.app e9457 e636)
private abbrev e9531 : Expr := (Expr.app e9530 e7)
private abbrev e9532 : Expr := (Expr.pi e9524 e9531)
private abbrev e9533 : Expr := (Expr.pi e9377 e9532)
private abbrev e9459 : Expr := (Expr.app e9458 e636)
private abbrev e9534 : Expr := (Expr.app e9530 e9448)
private abbrev e9535 : Expr := (Expr.pi e9524 e9534)
private abbrev e9460 : Expr := (Expr.app e9459 e9448)
private abbrev e9395 : Expr := (Expr.app e1401 e9375)
private abbrev e9397 : Expr := (Expr.app e9376 e9375)
private abbrev e9539 : Expr := (Expr.pi e9397 e9)
private abbrev e9461 : Expr := (Expr.app e9451 e9397)
private abbrev e1809 : Expr := (Expr.app e578 e5)
private abbrev e8926 : Expr := (Expr.app e1809 e5)
private abbrev e8927 : Expr := (Expr.pi e577 e8926)
private abbrev e9462 : Expr := (Expr.app e9461 e9399)
private abbrev e9463 : Expr := (Expr.pi e9462 e761)
private abbrev e9540 : Expr := (Expr.fvar 8 e9462)
private abbrev e9541 : Expr := (Expr.pi e761 e9463)
private abbrev e9464 : Expr := (Expr.app e1370 e9463)
private abbrev e8017 : Expr := (Expr.app e8016 e7)
private abbrev e9542 : Expr := (Expr.app e8017 e5)
private abbrev e9543 : Expr := (Expr.pi e9542 e1519)
private abbrev e9544 : Expr := (Expr.pi e8 e9543)
private abbrev e9545 : Expr := (Expr.pi e7 e9544)
private abbrev e9546 : Expr := (Expr.pi e1430 e9545)
private abbrev e9547 : Expr := (Expr.pi e0 e9546)
private abbrev e1525 : Expr := (Expr.const 192 [(Level.succ Level.zero)])
private abbrev e9548 : Expr := (Expr.pi e1729 e1519)
private abbrev e9549 : Expr := (Expr.pi e577 e9548)
private abbrev e9550 : Expr := (Expr.pi e577 e9549)
private abbrev e9551 : Expr := (Expr.pi e1527 e9550)
private abbrev e1526 : Expr := (Expr.app e1525 e577)
private abbrev e1550 : Expr := (Expr.const 952 [])
private abbrev e9552 : Expr := (Expr.app e1550 e8)
private abbrev e9553 : Expr := (Expr.app e1516 e9552)
private abbrev e9554 : Expr := (Expr.app e1550 e7)
private abbrev e9555 : Expr := (Expr.app e9553 e9554)
private abbrev e9556 : Expr := (Expr.app e1444 e9555)
private abbrev e9557 : Expr := (Expr.pi e1729 e9556)
private abbrev e9558 : Expr := (Expr.pi e577 e9557)
private abbrev e9559 : Expr := (Expr.pi e577 e9558)
private abbrev e1551 : Expr := (Expr.app e1526 e1550)
private abbrev e9560 : Expr := (Expr.app e1401 e5)
private abbrev e9561 : Expr := (Expr.app e1550 e636)
private abbrev e9562 : Expr := (Expr.app e1516 e9561)
private abbrev e9563 : Expr := (Expr.app e9562 e9554)
private abbrev e9564 : Expr := (Expr.app e1444 e9563)
private abbrev e9565 : Expr := (Expr.pi e9560 e9564)
private abbrev e9566 : Expr := (Expr.pi e577 e9565)
private abbrev e1552 : Expr := (Expr.app e1551 e636)
private abbrev e9567 : Expr := (Expr.app e1401 e641)
private abbrev e9568 : Expr := (Expr.app e1550 e641)
private abbrev e9569 : Expr := (Expr.app e9562 e9568)
private abbrev e9570 : Expr := (Expr.app e1444 e9569)
private abbrev e9571 : Expr := (Expr.pi e9567 e9570)
private abbrev e1553 : Expr := (Expr.app e1552 e641)
private abbrev e9536 : Expr := (Expr.fvar 8 e9395)
private abbrev e9574 : Expr := (Expr.app e582 e8690)
private abbrev e9575 : Expr := (Expr.app e9574 e655)
private abbrev e9576 : Expr := (Expr.app e9575 e5)
private abbrev e9577 : Expr := (Expr.lam e1 e9576)
private abbrev e9572 : Expr := (Expr.app e659 e8690)
private abbrev e9578 : Expr := (Expr.app e9577 e339)
private abbrev e9573 : Expr := (Expr.app e9572 e339)
private abbrev e9579 : Expr := (Expr.app e9575 e339)
private abbrev e9580 : Expr := (Expr.app e6171 e8690)
private abbrev e9581 : Expr := (Expr.app e9580 e655)
private abbrev e9582 : Expr := (Expr.app e9581 e339)
private abbrev e9583 : Expr := (Expr.app e6183 e8690)
private abbrev e9584 : Expr := (Expr.app e6178 e8690)
private abbrev e9585 : Expr := (Expr.app e9584 e5)
private abbrev e9586 : Expr := (Expr.proj 7 0 e9585)
private abbrev e9587 : Expr := (Expr.lam e6177 e9586)
private abbrev e9588 : Expr := (Expr.app e9587 e655)
private abbrev e9589 : Expr := (Expr.app e9584 e655)
private abbrev e9590 : Expr := (Expr.proj 7 0 e9589)
private abbrev e9591 : Expr := (Expr.app e9590 e339)
private abbrev e9592 : Expr := (Expr.app e6193 e8690)
private abbrev e9593 : Expr := (Expr.app e9592 e655)
private abbrev e9594 : Expr := (Expr.app e6219 e8690)
private abbrev e9595 : Expr := (Expr.app e6216 e8690)
private abbrev e9596 : Expr := (Expr.lam e6177 e9595)
private abbrev e9597 : Expr := (Expr.app e9596 e655)
private abbrev e9598 : Expr := (Expr.app e6235 e8690)
private abbrev e9599 : Expr := (Expr.app e6239 e7638)
private abbrev e9600 : Expr := (Expr.app e6263 e7638)
private abbrev e9601 : Expr := (Expr.app e6234 e7638)
private abbrev e9602 : Expr := (Expr.app e6235 e7638)
private abbrev e9603 : Expr := (Expr.app e9601 e9602)
private abbrev e9604 : Expr := (Expr.app e581 e7638)
private abbrev e9605 : Expr := (Expr.app e5451 e9604)
private abbrev e9606 : Expr := (Expr.app e584 e7638)
private abbrev e9607 : Expr := (Expr.app e9605 e9606)
private abbrev e9608 : Expr := (Expr.app e581 e8690)
private abbrev e9609 : Expr := (Expr.app e5458 e9608)
private abbrev e9610 : Expr := (Expr.app e9609 e9607)
private abbrev e9611 : Expr := (Expr.app e655 e8690)
private abbrev e9612 : Expr := (Expr.app e9611 e5)
private abbrev e9613 : Expr := (Expr.app e9610 e9612)
private abbrev e9614 : Expr := (Expr.app e9613 e5)
private abbrev e9615 : Expr := (Expr.lam e9607 e9614)
private abbrev e9616 : Expr := (Expr.app e9615 e9602)
private abbrev e9617 : Expr := (Expr.app e9611 e9602)
private abbrev e9618 : Expr := (Expr.app e9610 e9617)
private abbrev e9619 : Expr := (Expr.app e9618 e9602)
private abbrev e9620 : Expr := (Expr.app e9617 e339)
private abbrev e9621 : Expr := (Expr.app e654 e8690)
private abbrev e9622 : Expr := (Expr.app e9621 e9602)
private abbrev e9623 : Expr := (Expr.app e9622 e339)
private abbrev e9624 : Expr := (Expr.app e584 e8690)
private abbrev e9625 : Expr := (Expr.app e632 e8690)
private abbrev e9626 : Expr := (Expr.app e9625 e5)
private abbrev e9627 : Expr := (Expr.app e9626 e638)
private abbrev e9628 : Expr := (Expr.app e9627 e643)
private abbrev e9629 : Expr := (Expr.app e9628 e649)
private abbrev e9630 : Expr := (Expr.app e9629 e7)
private abbrev e9631 : Expr := (Expr.lam e1 e9630)
private abbrev e9632 : Expr := (Expr.lam e9624 e9631)
private abbrev e9633 : Expr := (Expr.app e9632 e9602)
private abbrev e9634 : Expr := (Expr.app e9629 e9602)
private abbrev e9635 : Expr := (Expr.lam e1 e9634)
private abbrev e9636 : Expr := (Expr.app e9635 e339)
private abbrev e9637 : Expr := (Expr.app e9625 e339)
private abbrev e9638 : Expr := (Expr.app e9637 e638)
private abbrev e9639 : Expr := (Expr.app e9638 e643)
private abbrev e9640 : Expr := (Expr.app e9639 e649)
private abbrev e9641 : Expr := (Expr.app e9640 e9602)
private abbrev e9642 : Expr := (Expr.app e6321 e8690)
private abbrev e9643 : Expr := (Expr.app e9642 e339)
private abbrev e9644 : Expr := (Expr.app e9643 e638)
private abbrev e9645 : Expr := (Expr.app e9644 e643)
private abbrev e9646 : Expr := (Expr.app e9645 e649)
private abbrev e9647 : Expr := (Expr.app e9646 e9602)
private abbrev e9648 : Expr := (Expr.app e6356 e8690)
private abbrev e9649 : Expr := (Expr.app e6341 e8690)
private abbrev e9650 : Expr := (Expr.app e9649 e609)
private abbrev e9651 : Expr := (Expr.app e9650 e6350)
private abbrev e9652 : Expr := (Expr.lam e6337 e9651)
private abbrev e9653 : Expr := (Expr.lam e6333 e9652)
private abbrev e9654 : Expr := (Expr.lam e6330 e9653)
private abbrev e9655 : Expr := (Expr.lam e1 e9654)
private abbrev e9656 : Expr := (Expr.app e9655 e339)
private abbrev e9657 : Expr := (Expr.app e6338 e339)
private abbrev e9658 : Expr := (Expr.lam e1 e9657)
private abbrev e9659 : Expr := (Expr.app e1971 e9658)
private abbrev e9660 : Expr := (Expr.app e9659 e8690)
private abbrev e9661 : Expr := (Expr.app e9660 e398)
private abbrev e9662 : Expr := (Expr.app e6346 e339)
private abbrev e9663 : Expr := (Expr.app e9662 e341)
private abbrev e9664 : Expr := (Expr.app e9663 e617)
private abbrev e9665 : Expr := (Expr.lam e1 e9664)
private abbrev e9666 : Expr := (Expr.app e9661 e9665)
private abbrev e9667 : Expr := (Expr.lam e6337 e9666)
private abbrev e9668 : Expr := (Expr.lam e6333 e9667)
private abbrev e9669 : Expr := (Expr.lam e6330 e9668)
private abbrev e9670 : Expr := (Expr.app e9669 e638)
private abbrev e9671 : Expr := (Expr.app e638 e339)
private abbrev e9672 : Expr := (Expr.app e9660 e9671)
private abbrev e9673 : Expr := (Expr.app e9672 e9665)
private abbrev e9674 : Expr := (Expr.lam e6337 e9673)
private abbrev e9675 : Expr := (Expr.lam e6333 e9674)
private abbrev e9676 : Expr := (Expr.app e9675 e643)
private abbrev e6387 : Expr := (Expr.app e643 e5)
private abbrev e9677 : Expr := (Expr.app e9662 e6387)
private abbrev e9678 : Expr := (Expr.app e9677 e617)
private abbrev e9679 : Expr := (Expr.lam e1 e9678)
private abbrev e9680 : Expr := (Expr.app e9672 e9679)
private abbrev e9681 : Expr := (Expr.lam e6337 e9680)
private abbrev e9682 : Expr := (Expr.app e9681 e649)
private abbrev e6394 : Expr := (Expr.app e649 e7)
private abbrev e6395 : Expr := (Expr.app e6394 e5)
private abbrev e6396 : Expr := (Expr.lam e1 e6395)
private abbrev e9683 : Expr := (Expr.app e9677 e6396)
private abbrev e9684 : Expr := (Expr.lam e1 e9683)
private abbrev e9685 : Expr := (Expr.app e9672 e9684)
private abbrev e9686 : Expr := (Expr.app e9685 e9602)
private abbrev e9687 : Expr := (Expr.app e5698 e9658)
private abbrev e9688 : Expr := (Expr.app e9687 e8690)
private abbrev e9689 : Expr := (Expr.app e9688 e9671)
private abbrev e9690 : Expr := (Expr.app e9689 e9684)
private abbrev e9691 : Expr := (Expr.app e9690 e9602)
private abbrev e9692 : Expr := (Expr.app e9658 e339)
private abbrev e9693 : Expr := (Expr.app e9658 e445)
private abbrev e9694 : Expr := (Expr.pi e1 e9693)
private abbrev e9695 : Expr := (Expr.app e5450 e9658)
private abbrev e9696 : Expr := (Expr.app e9695 e7)
private abbrev e9697 : Expr := (Expr.app e9658 e5)
private abbrev e9698 : Expr := (Expr.lam e9697 e90)
private abbrev e9699 : Expr := (Expr.lam e1 e9698)
private abbrev e9700 : Expr := (Expr.app e9696 e9699)
private abbrev e9701 : Expr := (Expr.app e9700 e8)
private abbrev e9702 : Expr := (Expr.lam e9694 e9701)
private abbrev e9703 : Expr := (Expr.lam e9692 e9702)
private abbrev e9704 : Expr := (Expr.lam e1 e9703)
private abbrev e9705 : Expr := (Expr.app e9704 e8690)
private abbrev e9706 : Expr := (Expr.app e9700 e8690)
private abbrev e9707 : Expr := (Expr.lam e9694 e9706)
private abbrev e9708 : Expr := (Expr.lam e9692 e9707)
private abbrev e9709 : Expr := (Expr.app e9708 e9671)
private abbrev e9710 : Expr := (Expr.app e9695 e9671)
private abbrev e9711 : Expr := (Expr.app e9710 e9699)
private abbrev e9712 : Expr := (Expr.app e9711 e8690)
private abbrev e9713 : Expr := (Expr.lam e9694 e9712)
private abbrev e9714 : Expr := (Expr.app e9713 e9684)
private abbrev e9715 : Expr := (Expr.app e9684 e7)
private abbrev e9716 : Expr := (Expr.lam e9697 e9715)
private abbrev e9717 : Expr := (Expr.lam e1 e9716)
private abbrev e9718 : Expr := (Expr.app e9710 e9717)
private abbrev e9719 : Expr := (Expr.app e9718 e8690)
private abbrev e9720 : Expr := (Expr.app e5559 e9658)
private abbrev e9721 : Expr := (Expr.app e9720 e9671)
private abbrev e9722 : Expr := (Expr.app e9721 e9717)
private abbrev e9723 : Expr := (Expr.app e9722 e7638)
private abbrev e9724 : Expr := (Expr.app e9658 e40)
private abbrev e9725 : Expr := (Expr.pi e9697 e9724)
private abbrev e9726 : Expr := (Expr.pi e1 e9725)
private abbrev e9727 : Expr := (Expr.app e9695 e8)
private abbrev e9728 : Expr := (Expr.app e9727 e7)
private abbrev e9729 : Expr := (Expr.app e9728 e5)
private abbrev e9730 : Expr := (Expr.app e771 e9729)
private abbrev e9731 : Expr := (Expr.lam e1 e9730)
private abbrev e9732 : Expr := (Expr.lam e9726 e9731)
private abbrev e9733 : Expr := (Expr.lam e9692 e9732)
private abbrev e9734 : Expr := (Expr.app e9733 e9671)
private abbrev e9735 : Expr := (Expr.app e9710 e7)
private abbrev e9736 : Expr := (Expr.app e9735 e5)
private abbrev e9737 : Expr := (Expr.app e771 e9736)
private abbrev e9738 : Expr := (Expr.lam e1 e9737)
private abbrev e9739 : Expr := (Expr.lam e9726 e9738)
private abbrev e9740 : Expr := (Expr.app e9739 e9717)
private abbrev e9741 : Expr := (Expr.app e9717 e5)
private abbrev e9742 : Expr := (Expr.app e9718 e5)
private abbrev e9743 : Expr := (Expr.app e9741 e9742)
private abbrev e9744 : Expr := (Expr.lam e1 e9743)
private abbrev e9745 : Expr := (Expr.app e9744 e7638)
private abbrev e9746 : Expr := (Expr.app e9717 e7638)
private abbrev e9747 : Expr := (Expr.app e9718 e7638)
private abbrev e9748 : Expr := (Expr.app e9746 e9747)
private abbrev e9749 : Expr := (Expr.app e9658 e7638)
private abbrev e9750 : Expr := (Expr.app e9684 e7638)
private abbrev e9751 : Expr := (Expr.lam e9749 e9750)
private abbrev e9752 : Expr := (Expr.app e9751 e9747)
private abbrev e9753 : Expr := (Expr.app e631 e8690)
private abbrev e9754 : Expr := (Expr.app e9753 e5)
private abbrev e9755 : Expr := (Expr.lam e1 e9754)
private abbrev e9756 : Expr := (Expr.app e1971 e9755)
private abbrev e9757 : Expr := (Expr.app e9756 e339)
private abbrev e9758 : Expr := (Expr.app e643 e7638)
private abbrev e9759 : Expr := (Expr.app e9757 e9758)
private abbrev e9760 : Expr := (Expr.app e649 e7638)
private abbrev e9761 : Expr := (Expr.app e9760 e5)
private abbrev e9762 : Expr := (Expr.lam e1 e9761)
private abbrev e9763 : Expr := (Expr.app e9759 e9762)
private abbrev e9764 : Expr := (Expr.app e9763 e9602)
private abbrev e9765 : Expr := (Expr.app e5698 e9755)
private abbrev e9766 : Expr := (Expr.app e9765 e339)
private abbrev e9767 : Expr := (Expr.app e9766 e9758)
private abbrev e9768 : Expr := (Expr.app e9767 e9762)
private abbrev e9769 : Expr := (Expr.app e9768 e9602)
private abbrev e9770 : Expr := (Expr.app e9755 e339)
private abbrev e9771 : Expr := (Expr.app e9755 e445)
private abbrev e9772 : Expr := (Expr.pi e1 e9771)
private abbrev e9773 : Expr := (Expr.app e5450 e9755)
private abbrev e9774 : Expr := (Expr.app e9773 e7)
private abbrev e9775 : Expr := (Expr.app e9755 e5)
private abbrev e9776 : Expr := (Expr.lam e9775 e90)
private abbrev e9777 : Expr := (Expr.lam e1 e9776)
private abbrev e9778 : Expr := (Expr.app e9774 e9777)
private abbrev e9779 : Expr := (Expr.app e9778 e8)
private abbrev e9780 : Expr := (Expr.lam e9772 e9779)
private abbrev e9781 : Expr := (Expr.lam e9770 e9780)
private abbrev e9782 : Expr := (Expr.lam e1 e9781)
private abbrev e9783 : Expr := (Expr.app e9782 e339)
private abbrev e9784 : Expr := (Expr.app e9778 e339)
private abbrev e9785 : Expr := (Expr.lam e9772 e9784)
private abbrev e9786 : Expr := (Expr.lam e9770 e9785)
private abbrev e9787 : Expr := (Expr.app e9786 e9758)
private abbrev e9788 : Expr := (Expr.app e9773 e9758)
private abbrev e9789 : Expr := (Expr.app e9788 e9777)
private abbrev e9790 : Expr := (Expr.app e9789 e339)
private abbrev e9791 : Expr := (Expr.lam e9772 e9790)
private abbrev e9792 : Expr := (Expr.app e9791 e9762)
private abbrev e9793 : Expr := (Expr.app e9762 e7)
private abbrev e9794 : Expr := (Expr.lam e9775 e9793)
private abbrev e9795 : Expr := (Expr.lam e1 e9794)
private abbrev e9796 : Expr := (Expr.app e9788 e9795)
private abbrev e9797 : Expr := (Expr.app e9796 e339)
private abbrev e5776 : Expr := (Expr.lam e344 e7)
private abbrev e5777 : Expr := (Expr.lam e340 e5776)
private abbrev e5779 : Expr := (Expr.lam e5415 e5777)
private abbrev e9798 : Expr := (Expr.app e5779 e9755)
private abbrev e9799 : Expr := (Expr.app e9798 e9758)
private abbrev e9800 : Expr := (Expr.app e9799 e9795)
private abbrev e9801 : Expr := (Expr.app e9755 e40)
private abbrev e9802 : Expr := (Expr.pi e9775 e9801)
private abbrev e9803 : Expr := (Expr.pi e1 e9802)
private abbrev e9804 : Expr := (Expr.lam e9803 e7)
private abbrev e9805 : Expr := (Expr.lam e9770 e9804)
private abbrev e9806 : Expr := (Expr.app e9805 e9758)
private abbrev e9807 : Expr := (Expr.lam e9803 e9758)
private abbrev e9808 : Expr := (Expr.app e9807 e9795)
private abbrev e9809 : Expr := (Expr.lam e9624 e641)
private abbrev e9810 : Expr := (Expr.app e9809 e9602)
private abbrev e9537 : Expr := (Expr.app e1553 e9536)
private abbrev e9811 : Expr := (Expr.app e1549 e636)
private abbrev e9812 : Expr := (Expr.app e1545 e636)
private abbrev e9813 : Expr := (Expr.app e9812 e683)
private abbrev e9814 : Expr := (Expr.app e9813 e539)
private abbrev e9815 : Expr := (Expr.pi e577 e0)
private abbrev e9816 : Expr := (Expr.app e1439 e45)
private abbrev e9817 : Expr := (Expr.app e9816 e7)
private abbrev e9818 : Expr := (Expr.app e9817 e5)
private abbrev e9819 : Expr := (Expr.app e9818 e8)
private abbrev e9820 : Expr := (Expr.lam e1529 e9819)
private abbrev e9821 : Expr := (Expr.lam e1528 e9820)
private abbrev e9822 : Expr := (Expr.lam e577 e9821)
private abbrev e9823 : Expr := (Expr.lam e9815 e9822)
private abbrev e9824 : Expr := (Expr.app e9823 e1544)
private abbrev e9825 : Expr := (Expr.app e9824 e636)
private abbrev e9826 : Expr := (Expr.app e9825 e683)
private abbrev e9827 : Expr := (Expr.app e9826 e539)
private abbrev e9828 : Expr := (Expr.app e1544 e641)
private abbrev e9829 : Expr := (Expr.app e1544 e636)
private abbrev e9830 : Expr := (Expr.app e1439 e1544)
private abbrev e9831 : Expr := (Expr.app e9830 e7)
private abbrev e9832 : Expr := (Expr.app e9831 e5)
private abbrev e9833 : Expr := (Expr.app e9832 e8)
private abbrev e9834 : Expr := (Expr.lam e9829 e9833)
private abbrev e9835 : Expr := (Expr.lam e9828 e9834)
private abbrev e9836 : Expr := (Expr.lam e577 e9835)
private abbrev e9837 : Expr := (Expr.app e9836 e636)
private abbrev e9838 : Expr := (Expr.app e9832 e636)
private abbrev e9839 : Expr := (Expr.lam e9829 e9838)
private abbrev e9840 : Expr := (Expr.lam e9828 e9839)
private abbrev e9841 : Expr := (Expr.app e9840 e683)
private abbrev e9842 : Expr := (Expr.app e9830 e683)
private abbrev e9843 : Expr := (Expr.app e9842 e5)
private abbrev e9844 : Expr := (Expr.app e9843 e636)
private abbrev e9845 : Expr := (Expr.lam e9829 e9844)
private abbrev e9846 : Expr := (Expr.app e9845 e539)
private abbrev e9847 : Expr := (Expr.app e9842 e539)
private abbrev e9848 : Expr := (Expr.app e9847 e636)
private abbrev e1433 : Expr := (Expr.app e5 e641)
private abbrev e1434 : Expr := (Expr.app e7 e636)
private abbrev e9849 : Expr := (Expr.lam e1434 e5)
private abbrev e9850 : Expr := (Expr.lam e1433 e9849)
private abbrev e9852 : Expr := (Expr.lam e9815 e9850)
private abbrev e9853 : Expr := (Expr.app e9852 e1544)
private abbrev e9854 : Expr := (Expr.app e9853 e683)
private abbrev e9855 : Expr := (Expr.app e9854 e539)
private abbrev e9856 : Expr := (Expr.lam e9829 e5)
private abbrev e9857 : Expr := (Expr.lam e9828 e9856)
private abbrev e9858 : Expr := (Expr.app e9857 e683)
private abbrev e9859 : Expr := (Expr.app e9856 e539)
private abbrev e9860 : Expr := (Expr.app e1549 e641)
private abbrev e9861 : Expr := (Expr.app e1545 e641)
private abbrev e9862 : Expr := (Expr.app e9861 e683)
private abbrev e9863 : Expr := (Expr.app e9862 e539)
private abbrev e9864 : Expr := (Expr.app e9824 e641)
private abbrev e9865 : Expr := (Expr.app e9864 e683)
private abbrev e9866 : Expr := (Expr.app e9865 e539)
private abbrev e9867 : Expr := (Expr.app e9836 e641)
private abbrev e9868 : Expr := (Expr.app e9832 e641)
private abbrev e9869 : Expr := (Expr.lam e9829 e9868)
private abbrev e9870 : Expr := (Expr.lam e9828 e9869)
private abbrev e9871 : Expr := (Expr.app e9870 e683)
private abbrev e9872 : Expr := (Expr.app e9843 e641)
private abbrev e9873 : Expr := (Expr.lam e9829 e9872)
private abbrev e9874 : Expr := (Expr.app e9873 e539)
private abbrev e9875 : Expr := (Expr.app e9847 e641)
private abbrev e9876 : Expr := (Expr.lam e1434 e7)
private abbrev e9877 : Expr := (Expr.lam e1433 e9876)
private abbrev e9879 : Expr := (Expr.lam e9815 e9877)
private abbrev e9880 : Expr := (Expr.app e9879 e1544)
private abbrev e9881 : Expr := (Expr.app e9880 e683)
private abbrev e9882 : Expr := (Expr.app e9881 e539)
private abbrev e9883 : Expr := (Expr.lam e9829 e7)
private abbrev e9884 : Expr := (Expr.lam e9828 e9883)
private abbrev e9885 : Expr := (Expr.app e9884 e683)
private abbrev e9886 : Expr := (Expr.lam e9829 e683)
private abbrev e9887 : Expr := (Expr.app e9886 e539)
private abbrev e9888 : Expr := (Expr.app e9879 e1440)
private abbrev e9889 : Expr := (Expr.app e9888 e761)
private abbrev e9890 : Expr := (Expr.app e9889 e1443)
private abbrev e9891 : Expr := (Expr.app e1440 e641)
private abbrev e9892 : Expr := (Expr.app e1440 e636)
private abbrev e9893 : Expr := (Expr.lam e9892 e7)
private abbrev e9894 : Expr := (Expr.lam e9891 e9893)
private abbrev e9895 : Expr := (Expr.app e9894 e761)
private abbrev e9896 : Expr := (Expr.lam e9892 e761)
private abbrev e9897 : Expr := (Expr.app e9896 e1443)
private abbrev e9538 : Expr := (Expr.app e9464 e9537)
private abbrev e9898 : Expr := (Expr.pi e9395 e9463)
private abbrev e1554 : Expr := (Expr.app e1553 e5)
private abbrev e9465 : Expr := (Expr.app e9464 e1554)
private abbrev e9466 : Expr := (Expr.lam e9395 e9465)
private abbrev e9899 : Expr := (Expr.app e9461 e7)
private abbrev e9900 : Expr := (Expr.pi e9899 e761)
private abbrev e9901 : Expr := (Expr.pi e9395 e9900)
private abbrev e9902 : Expr := (Expr.lam e9397 e9901)
private abbrev e9903 : Expr := (Expr.app e9902 e9399)
private abbrev e9467 : Expr := (Expr.app e9460 e9466)
private abbrev e9904 : Expr := (Expr.app e1401 e636)
private abbrev e9905 : Expr := (Expr.app e9451 e9377)
private abbrev e9906 : Expr := (Expr.app e9905 e7)
private abbrev e9907 : Expr := (Expr.pi e9906 e761)
private abbrev e9908 : Expr := (Expr.pi e9904 e9907)
private abbrev e9909 : Expr := (Expr.lam e9377 e9908)
private abbrev e9910 : Expr := (Expr.app e9909 e9448)
private abbrev e9911 : Expr := (Expr.app e9905 e9448)
private abbrev e9912 : Expr := (Expr.pi e9911 e761)
private abbrev e9913 : Expr := (Expr.pi e9904 e9912)
private abbrev e1558 : Expr := (Expr.app e1425 e636)
private abbrev e9468 : Expr := (Expr.app e9467 e1558)
private abbrev e9914 : Expr := (Expr.app e9383 e5)
private abbrev e9915 : Expr := (Expr.app e9914 e9377)
private abbrev e9916 : Expr := (Expr.app e9915 e5)
private abbrev e9917 : Expr := (Expr.pi e9377 e9916)
private abbrev e9407 : Expr := (Expr.app e1259 e9377)
private abbrev e9469 : Expr := (Expr.app e9407 e9448)
private abbrev e9470 : Expr := (Expr.app e9468 e9469)
private abbrev e9471 : Expr := (Expr.app e9450 e9470)
private abbrev e9379 : Expr := (Expr.app e9378 e5)
private abbrev e9918 : Expr := (Expr.pi e9377 e9379)
private abbrev e9380 : Expr := (Expr.app e1370 e9379)
private abbrev e9384 : Expr := (Expr.app e9383 e45)
private abbrev e9386 : Expr := (Expr.app e9384 e9385)
private abbrev e9387 : Expr := (Expr.app e9386 e7)
private abbrev e9388 : Expr := (Expr.pi e9387 e761)
private abbrev e9389 : Expr := (Expr.pi e1402 e9388)
private abbrev e9390 : Expr := (Expr.lam e9382 e9389)
private abbrev e9391 : Expr := (Expr.lam e577 e9390)
private abbrev e9392 : Expr := (Expr.app e9381 e9391)
private abbrev e9393 : Expr := (Expr.app e9392 e636)
private abbrev e9394 : Expr := (Expr.app e9393 e5)
private abbrev e9396 : Expr := (Expr.app e9383 e7)
private abbrev e9398 : Expr := (Expr.app e9396 e9397)
private abbrev e9400 : Expr := (Expr.app e9398 e9399)
private abbrev e9401 : Expr := (Expr.pi e9400 e761)
private abbrev e9402 : Expr := (Expr.app e1370 e9401)
private abbrev e9403 : Expr := (Expr.app e9402 e1554)
private abbrev e9404 : Expr := (Expr.lam e9395 e9403)
private abbrev e9405 : Expr := (Expr.app e9394 e9404)
private abbrev e9406 : Expr := (Expr.app e9405 e1558)
private abbrev e9408 : Expr := (Expr.app e9407 e5)
private abbrev e9409 : Expr := (Expr.app e9406 e9408)
private abbrev e9410 : Expr := (Expr.app e9380 e9409)
private abbrev e9411 : Expr := (Expr.lam e9377 e9410)
private abbrev e9412 : Expr := (Expr.app e9374 e9411)
private abbrev e9919 : Expr := (Expr.app e37 e9426)
private abbrev e9920 : Expr := (Expr.app e9361 e9919)
private abbrev e9921 : Expr := (Expr.app e578 e9920)
private abbrev e9922 : Expr := (Expr.app e9921 e636)
private abbrev e9306 : Expr := (Expr.fvar 5 e9154)
private abbrev e9413 : Expr := (Expr.app e9361 e445)
private abbrev e9414 : Expr := (Expr.app e578 e9413)
private abbrev e9415 : Expr := (Expr.app e9414 e636)
private abbrev e9928 : Expr := (Expr.app e9368 e40)
private abbrev e9929 : Expr := (Expr.app e9928 e5)
private abbrev e9930 : Expr := (Expr.pi e9415 e9929)
private abbrev e9931 : Expr := (Expr.pi e1 e9930)
private abbrev e9416 : Expr := (Expr.app e9306 e7638)
private abbrev e9932 : Expr := (Expr.app e9368 e9919)
private abbrev e9933 : Expr := (Expr.app e9932 e5)
private abbrev e9934 : Expr := (Expr.pi e9922 e9933)
private abbrev e9923 : Expr := (Expr.app e9416 e9426)
private abbrev e9926 : Expr := (Expr.fvar 8 e9922)
private abbrev e9935 : Expr := (Expr.app e9932 e9926)
private abbrev e9927 : Expr := (Expr.app e9923 e9926)
private abbrev e9924 : Expr := (Expr.app e9923 e5)
private abbrev e9925 : Expr := (Expr.lam e9922 e9924)
private abbrev e9417 : Expr := (Expr.app e9416 e7)
private abbrev e9418 : Expr := (Expr.app e9417 e5)
private abbrev e9419 : Expr := (Expr.lam e9415 e9418)
private abbrev e9420 : Expr := (Expr.lam e1 e9419)
private abbrev e9936 : Expr := (Expr.app e9372 e9919)
private abbrev e9421 : Expr := (Expr.app e9412 e9420)
private abbrev e9937 : Expr := (Expr.app e9368 e5965)
private abbrev e9938 : Expr := (Expr.app e9937 e5)
private abbrev e9939 : Expr := (Expr.pi e9364 e9938)
private abbrev e9424 : Expr := (Expr.fvar 7 e9364)
private abbrev e9940 : Expr := (Expr.app e9937 e9424)
private abbrev e9425 : Expr := (Expr.app e9421 e9424)
private abbrev e9422 : Expr := (Expr.app e9421 e5)
private abbrev e9423 : Expr := (Expr.lam e9364 e9422)
private abbrev e1350 : Expr := (Expr.app e660 e445)
private abbrev e9282 : Expr := (Expr.app e1350 e5965)
private abbrev e9283 : Expr := (Expr.app e578 e9282)
private abbrev e9284 : Expr := (Expr.app e9283 e636)
private abbrev e9941 : Expr := (Expr.app e9143 e40)
private abbrev e9942 : Expr := (Expr.app e9941 e5965)
private abbrev e9943 : Expr := (Expr.app e9942 e5)
private abbrev e9944 : Expr := (Expr.pi e9284 e9943)
private abbrev e9945 : Expr := (Expr.pi e1 e9944)
private abbrev e1354 : Expr := (Expr.app e660 e38)
private abbrev e1355 : Expr := (Expr.app e1354 e5)
private abbrev e1356 : Expr := (Expr.app e578 e1355)
private abbrev e1357 : Expr := (Expr.app e1356 e636)
private abbrev e173 : Expr := (Expr.app e37 e45)
private abbrev e9234 : Expr := (Expr.app e9143 e173)
private abbrev e9235 : Expr := (Expr.app e9234 e7)
private abbrev e9236 : Expr := (Expr.app e9235 e5)
private abbrev e9237 : Expr := (Expr.pi e1357 e9236)
private abbrev e9238 : Expr := (Expr.lam e1 e9237)
private abbrev e9239 : Expr := (Expr.app e1284 e9238)
private abbrev e9285 : Expr := (Expr.app e9239 e5965)
private abbrev e1365 : Expr := (Expr.app e696 e339)
private abbrev e1366 : Expr := (Expr.app e578 e1365)
private abbrev e1367 : Expr := (Expr.app e1366 e636)
private abbrev e9241 : Expr := (Expr.app e9149 e339)
private abbrev e9242 : Expr := (Expr.app e9241 e5)
private abbrev e9243 : Expr := (Expr.app e1370 e9242)
private abbrev e1395 : Expr := (Expr.app e1354 e339)
private abbrev e1396 : Expr := (Expr.app e1394 e1395)
private abbrev e1397 : Expr := (Expr.app e660 e173)
private abbrev e1398 : Expr := (Expr.app e1397 e339)
private abbrev e1399 : Expr := (Expr.app e578 e1398)
private abbrev e1400 : Expr := (Expr.app e1399 e5)
private abbrev e1125 : Expr := (Expr.app e37 e69)
private abbrev e1403 : Expr := (Expr.app e660 e1125)
private abbrev e1404 : Expr := (Expr.app e1403 e339)
private abbrev e1405 : Expr := (Expr.app e578 e1404)
private abbrev e1406 : Expr := (Expr.app e1405 e636)
private abbrev e1407 : Expr := (Expr.app e846 e1406)
private abbrev e1408 : Expr := (Expr.app e1407 e45)
private abbrev e1409 : Expr := (Expr.app e1405 e8)
private abbrev e1410 : Expr := (Expr.app e1408 e1409)
private abbrev e1411 : Expr := (Expr.app e1410 e7)
private abbrev e1412 : Expr := (Expr.pi e1411 e761)
private abbrev e1413 : Expr := (Expr.pi e1402 e1412)
private abbrev e1414 : Expr := (Expr.lam e1400 e1413)
private abbrev e1415 : Expr := (Expr.lam e577 e1414)
private abbrev e1416 : Expr := (Expr.app e1396 e1415)
private abbrev e1417 : Expr := (Expr.app e1416 e636)
private abbrev e1418 : Expr := (Expr.app e1417 e5)
private abbrev e1419 : Expr := (Expr.app e1401 e1395)
private abbrev e1420 : Expr := (Expr.app e1399 e636)
private abbrev e1421 : Expr := (Expr.app e846 e1420)
private abbrev e1422 : Expr := (Expr.app e1421 e7)
private abbrev e1423 : Expr := (Expr.app e1399 e1398)
private abbrev e1424 : Expr := (Expr.app e1422 e1423)
private abbrev e1426 : Expr := (Expr.app e1425 e1398)
private abbrev e1427 : Expr := (Expr.app e1424 e1426)
private abbrev e1428 : Expr := (Expr.pi e1427 e761)
private abbrev e1429 : Expr := (Expr.app e1370 e1428)
private abbrev e1555 : Expr := (Expr.app e1429 e1554)
private abbrev e1556 : Expr := (Expr.lam e1419 e1555)
private abbrev e1557 : Expr := (Expr.app e1418 e1556)
private abbrev e1559 : Expr := (Expr.app e1557 e1558)
private abbrev e1560 : Expr := (Expr.app e578 e1395)
private abbrev e1561 : Expr := (Expr.app e1560 e636)
private abbrev e1562 : Expr := (Expr.app e1259 e1561)
private abbrev e1563 : Expr := (Expr.app e1562 e5)
private abbrev e1564 : Expr := (Expr.app e1559 e1563)
private abbrev e9244 : Expr := (Expr.app e9243 e1564)
private abbrev e9245 : Expr := (Expr.lam e1367 e9244)
private abbrev e9286 : Expr := (Expr.app e9285 e9245)
private abbrev e1568 : Expr := (Expr.app e1354 e445)
private abbrev e1569 : Expr := (Expr.app e578 e1568)
private abbrev e1570 : Expr := (Expr.app e1569 e636)
private abbrev e9307 : Expr := (Expr.app e9306 e45)
private abbrev e9308 : Expr := (Expr.app e9307 e7)
private abbrev e9309 : Expr := (Expr.app e9308 e5)
private abbrev e9310 : Expr := (Expr.lam e1570 e9309)
private abbrev e9311 : Expr := (Expr.lam e1 e9310)
private abbrev e9312 : Expr := (Expr.app e9286 e9311)
private abbrev e9313 : Expr := (Expr.app e9312 e5)
private abbrev e9314 : Expr := (Expr.lam e9284 e9313)
private abbrev e9315 : Expr := (Expr.lam e1 e9314)
private abbrev e6794 : Expr := (Expr.app e37 e6751)
private abbrev e9946 : Expr := (Expr.app e660 e6794)
private abbrev e9947 : Expr := (Expr.app e9946 e5965)
private abbrev e9948 : Expr := (Expr.app e578 e9947)
private abbrev e9949 : Expr := (Expr.app e9948 e636)
private abbrev e9950 : Expr := (Expr.app e9143 e6794)
private abbrev e9951 : Expr := (Expr.app e9950 e5965)
private abbrev e9952 : Expr := (Expr.app e9951 e5)
private abbrev e9953 : Expr := (Expr.pi e9949 e9952)
private abbrev e9954 : Expr := (Expr.app e9272 e6794)
private abbrev e9316 : Expr := (Expr.app e9302 e9315)
private abbrev e9955 : Expr := (Expr.app e9177 e5)
private abbrev e9956 : Expr := (Expr.pi e9176 e9955)
private abbrev e9317 : Expr := (Expr.app e9316 e9182)
private abbrev e449 : Expr := (Expr.app e50 e45)
private abbrev e1571 : Expr := (Expr.app e449 e7)
private abbrev e1572 : Expr := (Expr.app e1571 e5)
private abbrev e1573 : Expr := (Expr.lam e1570 e1572)
private abbrev e1574 : Expr := (Expr.lam e1 e1573)
private abbrev e9287 : Expr := (Expr.app e9286 e1574)
private abbrev e9288 : Expr := (Expr.app e9287 e5)
private abbrev e9289 : Expr := (Expr.lam e9284 e9288)
private abbrev e9290 : Expr := (Expr.lam e1 e9289)
private abbrev e9303 : Expr := (Expr.app e9302 e9290)
private abbrev e9304 : Expr := (Expr.app e9303 e9182)
private abbrev e9305 : Expr := (Expr.lam e9154 e9304)
private abbrev e9278 : Expr := (Expr.app e8 e5965)
private abbrev e9279 : Expr := (Expr.app e9278 e5)
private abbrev e9280 : Expr := (Expr.lam e9277 e9279)
private abbrev e9281 : Expr := (Expr.app e9274 e9280)
private abbrev e9291 : Expr := (Expr.app e9281 e9290)
private abbrev e9296 : Expr := (Expr.app e9291 e9182)
private abbrev e9297 : Expr := (Expr.lam e9154 e9296)
private abbrev e9298 : Expr := (Expr.lam e9148 e9297)
private abbrev e9292 : Expr := (Expr.app e9291 e8)
private abbrev e9293 : Expr := (Expr.lam e9154 e9292)
private abbrev e9294 : Expr := (Expr.lam e9148 e9293)
private abbrev e9295 : Expr := (Expr.lam e9176 e9294)
private abbrev e1333 : Expr := (Expr.app e1296 e50)
private abbrev e1334 : Expr := (Expr.app e578 e1333)
private abbrev e1335 : Expr := (Expr.app e1334 e636)
private abbrev e9227 : Expr := (Expr.app e9226 e69)
private abbrev e9228 : Expr := (Expr.app e9227 e5)
private abbrev e9229 : Expr := (Expr.pi e1335 e9228)
private abbrev e9230 : Expr := (Expr.lam e1 e9229)
private abbrev e9231 : Expr := (Expr.app e1284 e9230)
private abbrev e9258 : Expr := (Expr.app e9231 e4972)
private abbrev e1343 : Expr := (Expr.app e1342 e45)
private abbrev e1344 : Expr := (Expr.app e578 e1343)
private abbrev e1345 : Expr := (Expr.app e1344 e636)
private abbrev e1346 : Expr := (Expr.app e8 e50)
private abbrev e1347 : Expr := (Expr.app e1346 e5)
private abbrev e1348 : Expr := (Expr.lam e1345 e1347)
private abbrev e9259 : Expr := (Expr.app e9258 e1348)
private abbrev e1351 : Expr := (Expr.app e1350 e50)
private abbrev e1352 : Expr := (Expr.app e578 e1351)
private abbrev e1353 : Expr := (Expr.app e1352 e636)
private abbrev e9240 : Expr := (Expr.app e9239 e69)
private abbrev e9246 : Expr := (Expr.app e9240 e9245)
private abbrev e9247 : Expr := (Expr.app e9246 e1574)
private abbrev e9248 : Expr := (Expr.app e9247 e5)
private abbrev e9249 : Expr := (Expr.lam e1353 e9248)
private abbrev e9250 : Expr := (Expr.lam e1 e9249)
private abbrev e9260 : Expr := (Expr.app e9259 e9250)
private abbrev e9261 : Expr := (Expr.app e9260 e8)
private abbrev e9262 : Expr := (Expr.lam e9154 e9261)
private abbrev e9263 : Expr := (Expr.lam e9148 e9262)
private abbrev e9264 : Expr := (Expr.lam e9166 e9263)
private abbrev e9265 : Expr := (Expr.lam e1 e9264)
private abbrev e9232 : Expr := (Expr.app e9231 e50)
private abbrev e9233 : Expr := (Expr.app e9232 e1348)
private abbrev e9251 : Expr := (Expr.app e9233 e9250)
private abbrev e9252 : Expr := (Expr.app e9251 e8)
private abbrev e9253 : Expr := (Expr.lam e9154 e9252)
private abbrev e9254 : Expr := (Expr.lam e9148 e9253)
private abbrev e9255 : Expr := (Expr.lam e664 e9254)
private abbrev e9256 : Expr := (Expr.lam e1 e9255)
private abbrev e9257 : Expr := (Expr.lam e1 e9256)
private abbrev e150 : Expr := (Expr.app e147 e7)
private abbrev e1336 : Expr := (Expr.app e150 e69)
private abbrev e1337 : Expr := (Expr.app e1336 e5)
private abbrev e1338 : Expr := (Expr.pi e1335 e1337)
private abbrev e1339 : Expr := (Expr.lam e1 e1338)
private abbrev e1340 : Expr := (Expr.app e1284 e1339)
private abbrev e1341 : Expr := (Expr.app e1340 e50)
private abbrev e1349 : Expr := (Expr.app e1341 e1348)
private abbrev e161 : Expr := (Expr.bvar 9)
private abbrev e1358 : Expr := (Expr.app e161 e173)
private abbrev e1359 : Expr := (Expr.app e1358 e7)
private abbrev e1360 : Expr := (Expr.app e1359 e5)
private abbrev e1361 : Expr := (Expr.pi e1357 e1360)
private abbrev e1362 : Expr := (Expr.lam e1 e1361)
private abbrev e1363 : Expr := (Expr.app e1284 e1362)
private abbrev e1364 : Expr := (Expr.app e1363 e69)
private abbrev e159 : Expr := (Expr.bvar 8)
private abbrev e1371 : Expr := (Expr.app e159 e38)
private abbrev e1372 : Expr := (Expr.app e1371 e339)
private abbrev e1373 : Expr := (Expr.app e1372 e5)
private abbrev e1374 : Expr := (Expr.app e1370 e1373)
private abbrev e1565 : Expr := (Expr.app e1374 e1564)
private abbrev e1566 : Expr := (Expr.lam e1367 e1565)
private abbrev e1567 : Expr := (Expr.app e1364 e1566)
private abbrev e1575 : Expr := (Expr.app e1567 e1574)
private abbrev e1576 : Expr := (Expr.app e1575 e5)
private abbrev e1577 : Expr := (Expr.lam e1353 e1576)
private abbrev e1578 : Expr := (Expr.lam e1 e1577)
private abbrev e1579 : Expr := (Expr.app e1349 e1578)
private abbrev e1580 : Expr := (Expr.app e1579 e8)
private abbrev e1581 : Expr := (Expr.lam e705 e1580)
private abbrev e1582 : Expr := (Expr.lam e695 e1581)
private abbrev e1583 : Expr := (Expr.lam e664 e1582)
private abbrev e1584 : Expr := (Expr.lam e1 e1583)
private abbrev e1585 : Expr := (Expr.lam e1 e1584)
private abbrev e1586 : Expr := (Expr.lam e682 e1585)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c7 : G.1.constType 2 0 e36 0
  c26 : G.1.constType 14 1 e376 0
  c29 : G.1.constType 1 0 e1 0
  c32 : G.1.constType 13 1 e382 0
  c37 : G.1.constType 11 1 e462 0
  c38 : G.1.constType 31 1 e532 0
  c40 : G.1.constType 32 0 e544 0
  c43 : G.1.constType 170 1 e575 0
  c44 : G.1.constType 15 0 e0 0
  c45 : G.1.constType 21 0 e580 0
  c46 : G.1.constType 20 0 e587 0
  c47 : G.1.constType 19 1 e603 0
  c48 : G.1.constType 17 0 e577 0
  c49 : G.1.constType 16 0 e577 0
  c55 : G.1.constType 153 0 e9 0
  c59 : G.1.constType 173 1 e845 0
  c64 : G.1.constType 171 1 e1248 0
  c65 : G.1.constType 174 1 e1258 0
  c71 : G.1.constType 156 1 e1369 0
  c72 : G.1.constType 953 2 e1392 0
  c73 : G.1.constType 192 1 e1524 0
  c76 : G.1.constType 26 0 e580 0
  c79 : G.1.constType 952 0 e1527 0
  c80 : G.1.constType 157 1 e1533 0
  v26 : G.1.constValue 14 e432 0
  v32 : G.1.constValue 13 e424 0
  v37 : G.1.constValue 11 e474 0
  v38 : G.1.constValue 31 e536 0
  v40 : G.1.constValue 32 e554 0
  v45 : G.1.constValue 21 e659 0
  v46 : G.1.constValue 20 e654 0
  v47 : G.1.constValue 19 e626 0
  v79 : G.1.constValue 952 e1549 0
  v80 : G.1.constValue 157 e1542 0
  plain26 : G.1.natOpClass 14 = 0
  elim26 : G.1.eliminator 14 = false
  plain29 : G.1.natOpClass 1 = 0
  elim29 : G.1.eliminator 1 = false
  plain32 : G.1.natOpClass 13 = 0
  elim32 : G.1.eliminator 13 = false
  plain37 : G.1.natOpClass 11 = 0
  elim37 : G.1.eliminator 11 = false
  plain38 : G.1.natOpClass 31 = 0
  elim38 : G.1.eliminator 31 = false
  plain40 : G.1.natOpClass 32 = 0
  elim40 : G.1.eliminator 32 = false
  plain43 : G.1.natOpClass 170 = 0
  elim43 : G.1.eliminator 170 = false
  elim45 : G.1.eliminator 21 = false
  plain46 : G.1.natOpClass 20 = 0
  elim46 : G.1.eliminator 20 = false
  plain47 : G.1.natOpClass 19 = 0
  elim47 : G.1.eliminator 19 = false
  plain49 : G.1.natOpClass 16 = 0
  elim49 : G.1.eliminator 16 = false
  plain55 : G.1.natOpClass 153 = 0
  elim55 : G.1.eliminator 153 = false
  plain79 : G.1.natOpClass 952 = 0
  elim79 : G.1.eliminator 952 = false
  plain80 : G.1.natOpClass 157 = 0
  elim80 : G.1.eliminator 157 = false
  bool : NatReflectsReduction.BoolColumns G
  ofnat : NatWitnessOfNat.Slots G
  pprod : WitnessPProd.Slots G
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true
  literals : NaturalLiteral.NatColumns G.1
  recf : NatAddGo.RecFacts G
  zerof : NatAddGo.ZeroFacts G
  boolFalse : G.1.constType 16 0 BoolWitness.choice 0
  boolAddrFalse : G.1.boolCtorAddress 16 = some false
  class7 : G.1.natOpClass 2 = 15
  class43 : G.1.natOpClass 170 = 0
  class45 : G.1.natOpClass 21 = 9
  class49 : G.1.natOpClass 16 = 0
  class76 : G.1.natOpClass 26 = 8
  elimSucc : G.1.eliminator 2 = false

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h69 (s : Reads G) : Core.Check G.1 G.2 e4974 e1 :=
  baseFull (.check_app e37 e4972 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h222 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h977 (s : Reads G) : Core.Check G.1 G.2 e537 e5319 :=
  baseFull (.check_const 31 1 0 [Level.zero] e532 e5319 rfl s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h984 (s : Reads G) : Core.Check G.1 G.2 e538 e5321 :=
  baseFull (.check_app e537 e1 e5319 e0 e5318 e0 e5321 (h977 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5318 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h994 (s : Reads G) : Core.Check G.1 G.2 e555 e544 :=
  baseFull (.check_const 32 0 0 [] e544 e544 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h1203 (s : Reads G) : Core.Red G.1 G.2 e433 e5427 :=
  baseFull (.red_delta 14 1 0 [(Level.succ Level.zero)] e432 e376 e5427 rfl s.plain26 s.elim26 s.v26 s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h1294 (s : Reads G) : Core.Red G.1 G.2 e5420 e5481 :=
  baseFull (.red_delta 13 1 0 [(Level.succ Level.zero)] e424 e382 e5481 rfl s.plain32 s.elim32 s.v32 s.c32 (by lv) ⟨by decide, by decide⟩)

private theorem h1382 (s : Reads G) : Core.Red G.1 G.2 e537 e5529 :=
  baseFull (.red_delta 31 1 0 [Level.zero] e536 e532 e5529 rfl s.plain38 s.elim38 s.v38 s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h1383 (s : Reads G) : Core.Red G.1 G.2 e538 e5530 :=
  baseFull (.red_app e537 e5529 e1 (h1382 s) ⟨by decide, by decide⟩)

private theorem h1389 (s : Reads G) : Core.Red G.1 G.2 e5530 e5534 :=
  baseFull (.red_beta e0 e5528 e1 e5534 (by exact plugCorrect [e1] rfl e5528 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1401 (s : Reads G) : Core.Red G.1 G.2 e555 e554 :=
  baseFull (.red_delta 32 0 0 [] e554 e544 e554 rfl s.plain40 s.elim40 s.v40 s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h1765 (s : Reads G) : Core.Red G.1 G.2 e1971 e5698 :=
  baseFull (.red_delta 11 1 0 [(Level.succ Level.zero)] e474 e462 e5698 rfl s.plain37 s.elim37 s.v37 s.c37 (by lv) ⟨by decide, by decide⟩)

private theorem h1948 (s : Reads G) : Core.Red G.1 G.2 e683 e339 :=
  NaturalLiteral.zeroLaw s.literals

private theorem h2467 (s : Reads G) : Core.Check G.1 G.2 e576 e5950 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e575 e5950 rfl s.c43 (by lv) ⟨by decide, by decide⟩)

private theorem h2468 (s : Reads G) : Core.Check G.1 G.2 e577 e0 :=
  baseFull (.check_const 15 0 0 [] e0 e0 rfl s.c44 (by lv) ⟨by decide, by decide⟩)

private theorem h2475 (s : Reads G) : Core.Check G.1 G.2 e578 e4145 :=
  baseFull (.check_app e576 e577 e5950 e0 e22 e0 e4145 (h2467 s) (.inl rfl) (h2468 s) (fun h => (h rfl).elim) (by exact plugCorrect [e577] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2477 (s : Reads G) : Core.Check G.1 G.2 e660 e580 :=
  baseFull (.check_const 21 0 0 [] e580 e580 rfl s.c45 (by lv) ⟨by decide, by decide⟩)

private theorem h2479 (s : Reads G) : Core.Check G.1 G.2 e5937 e579 :=
  baseFull (.check_app e660 e4964 e580 e1 e579 e1 e579 (h2477 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2481 (s : Reads G) : Core.Check G.1 G.2 e5946 e577 :=
  baseFull (.check_app e5937 e4972 e579 e1 e577 e1 e577 (h2479 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2483 (s : Reads G) : Core.Check G.1 G.2 e5947 e1808 :=
  baseFull (.check_app e578 e5946 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h2481 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5946] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2485 (s : Reads G) : Core.Check G.1 G.2 e636 e577 :=
  baseFull (.check_const 17 0 0 [] e577 e577 rfl s.c48 (by lv) ⟨by decide, by decide⟩)

private theorem h2487 (s : Reads G) : Core.Check G.1 G.2 e5948 e9 :=
  baseFull (.check_app e5947 e636 e1808 e577 e9 e577 e9 (h2483 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2540 (s : Reads G) : Core.Check G.1 G.2 e5965 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h2677 (s : Reads G) : Core.Check G.1 G.2 e683 e1 :=
  baseFull (.check_nat 0 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h2682 (s : Reads G) : Core.Check G.1 G.2 e684 e6031 :=
  baseFull (.check_app e538 e683 e5321 e1 e5320 e1 e6031 (h984 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e5320 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2683 (s : Reads G) : Core.Check G.1 G.2 e685 e6030 :=
  baseFull (.check_app e555 e683 e544 e1 e543 e1 e6030 (h994 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e543 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2685 (s : Reads G) : Core.Check G.1 G.2 e686 e1 :=
  baseFull (.check_app e684 e685 e6031 e6030 e1 e6030 e1 (h2682 s) (.inl rfl) (h2683 s) (fun h => (h rfl).elim) (by exact plugCorrect [e685] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2687 (s : Reads G) : Core.Check G.1 G.2 e687 e579 :=
  baseFull (.check_app e660 e686 e580 e1 e579 e1 e579 (h2477 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3086 (s : Reads G) : Core.Red G.1 G.2 e582 e6171 :=
  baseFull (.red_app e433 e5427 e581 (h1203 s) ⟨by decide, by decide⟩)

private theorem h3111 (s : Reads G) : Core.Red G.1 G.2 e6171 e6183 :=
  baseFull (.red_beta e5415 e5426 e581 e6183 (by exact plugCorrect [e581] rfl e5426 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3130 (s : Reads G) : Core.Red G.1 G.2 e6178 e6193 :=
  baseFull (.red_app e5420 e5481 e581 (h1294 s) ⟨by decide, by decide⟩)

private theorem h3180 (s : Reads G) : Core.Red G.1 G.2 e6193 e6219 :=
  baseFull (.red_beta e5415 e5480 e581 e6219 (by exact plugCorrect [e581] rfl e5480 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3253 (s : Reads G) : Core.Red G.1 G.2 e6237 e6252 :=
  baseFull (.red_beta e5415 e5557 e6199 e6252 (by exact plugCorrect [e6199] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3254 (s : Reads G) : Core.Red G.1 G.2 e6238 e6253 :=
  baseFull (.red_app e6237 e6252 e6227 (h3253 s) ⟨by decide, by decide⟩)

private theorem h3269 (s : Reads G) : Core.Red G.1 G.2 e6253 e6258 :=
  baseFull (.red_beta e6241 e6251 e6227 e6258 (by exact plugCorrect [e6227] rfl e6251 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3270 (s : Reads G) : Core.Red G.1 G.2 e6238 e6258 :=
  baseFull (.red_trans e6238 e6253 e6258 (h3254 s) (h3269 s) ⟨by decide, by decide⟩)

private theorem h3271 (s : Reads G) : Core.Red G.1 G.2 e6239 e6259 :=
  baseFull (.red_app e6238 e6258 e6234 (h3270 s) ⟨by decide, by decide⟩)

private theorem h3282 (s : Reads G) : Core.Red G.1 G.2 e6259 e6263 :=
  baseFull (.red_beta e6245 e6257 e6234 e6263 (by exact plugCorrect [e6234] rfl e6257 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3283 (s : Reads G) : Core.Red G.1 G.2 e6239 e6263 :=
  baseFull (.red_trans e6239 e6259 e6263 (h3271 s) (h3282 s) ⟨by decide, by decide⟩)

private theorem h3341 (s : Reads G) : Core.Red G.1 G.2 e655 e654 :=
  baseFull (.red_delta 20 0 0 [] e654 e587 e654 rfl s.plain46 s.elim46 s.v46 s.c46 (by lv) ⟨by decide, by decide⟩)

private theorem h3407 (s : Reads G) : Core.Red G.1 G.2 e627 e6320 :=
  baseFull (.red_delta 19 1 0 [(Level.succ Level.zero)] e626 e603 e6320 rfl s.plain47 s.elim47 s.v47 s.c47 (by lv) ⟨by decide, by decide⟩)

private theorem h3408 (s : Reads G) : Core.Red G.1 G.2 e632 e6321 :=
  baseFull (.red_app e627 e6320 e631 (h3407 s) ⟨by decide, by decide⟩)

private theorem h3473 (s : Reads G) : Core.Red G.1 G.2 e6321 e6356 :=
  baseFull (.red_beta e5627 e6319 e631 e6356 (by exact plugCorrect [e631] rfl e6319 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4331 (s : Reads G) : Core.Check G.1 G.2 e761 e9 :=
  baseFull (.check_const 153 0 0 [] e9 e9 rfl s.c55 (by lv) ⟨by decide, by decide⟩)

private theorem h4636 (s : Reads G) : Core.Check G.1 G.2 e6751 e1 :=
  baseFull (.check_fvar 3 e1 ⟨by decide, by decide⟩)

private theorem h6492 (s : Reads G) : Core.Check G.1 G.2 e7638 e1 :=
  baseFull (.check_fvar 6 e1 ⟨by decide, by decide⟩)

private theorem h6543 (s : Reads G) : Core.Check G.1 G.2 e846 e7671 :=
  baseFull (.check_const 173 1 0 [Level.zero] e845 e7671 rfl s.c59 (by lv) ⟨by decide, by decide⟩)

private theorem h9461 (s : Reads G) : Core.Check G.1 G.2 e1249 e8810 :=
  baseFull (.check_const 171 1 0 [(Level.succ Level.zero)] e1248 e8810 rfl s.c64 (by lv) ⟨by decide, by decide⟩)

private theorem h9480 (s : Reads G) : Core.Check G.1 G.2 e1259 e8817 :=
  baseFull (.check_const 174 1 0 [Level.zero] e1258 e8817 rfl s.c65 (by lv) ⟨by decide, by decide⟩)

private theorem h9913 (s : Reads G) : Core.Check G.1 G.2 e1284 e8865 :=
  baseFull (.check_const 11 1 0 [Level.zero] e462 e8865 rfl s.c37 (by lv) ⟨by decide, by decide⟩)

private theorem h9946 (s : Reads G) : Core.Red G.1 G.2 e684 e8877 :=
  baseFull (.red_app e538 e5530 e683 (h1383 s) ⟨by decide, by decide⟩)

private theorem h9947 (s : Reads G) : Core.Red G.1 G.2 e686 e8878 :=
  baseFull (.red_app e684 e8877 e685 (h9946 s) ⟨by decide, by decide⟩)

private theorem h9948 (s : Reads G) : Core.Red G.1 G.2 e8877 e8879 :=
  baseFull (.red_app e5530 e5534 e683 (h1389 s) ⟨by decide, by decide⟩)

private theorem h9951 (s : Reads G) : Core.Red G.1 G.2 e8879 e8880 :=
  baseFull (.red_beta e1 e5533 e683 e8880 (by exact plugCorrect [e683] rfl e5533 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9952 (s : Reads G) : Core.Red G.1 G.2 e8877 e8880 :=
  baseFull (.red_trans e8877 e8879 e8880 (h9948 s) (h9951 s) ⟨by decide, by decide⟩)

private theorem h9953 (s : Reads G) : Core.Red G.1 G.2 e8878 e8881 :=
  baseFull (.red_app e8877 e8880 e685 (h9952 s) ⟨by decide, by decide⟩)

private theorem h9957 (s : Reads G) : Core.Red G.1 G.2 e8881 e8882 :=
  baseFull (.red_beta e6030 e533 e685 e8882 (by exact plugCorrect [e685] rfl e533 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9958 (s : Reads G) : Core.Red G.1 G.2 e8878 e8882 :=
  baseFull (.red_trans e8878 e8881 e8882 (h9953 s) (h9957 s) ⟨by decide, by decide⟩)

private theorem h9959 (s : Reads G) : Core.Red G.1 G.2 e685 e8883 :=
  baseFull (.red_app e555 e554 e683 (h1401 s) ⟨by decide, by decide⟩)

private theorem h9963 (s : Reads G) : Core.Red G.1 G.2 e8883 e8885 :=
  baseFull (.red_beta e1 e553 e683 e8885 (by exact plugCorrect [e683] rfl e553 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9964 (s : Reads G) : Core.Red G.1 G.2 e685 e8885 :=
  baseFull (.red_trans e685 e8883 e8885 (h9959 s) (h9963 s) ⟨by decide, by decide⟩)

private theorem h9968 (s : Reads G) : Core.Red G.1 G.2 e8882 e683 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 28 0 e685 e8885 e683 (.inr (h9964 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨29,2,1,0,0,[Level.zero],[e1,e683,e683],s.ofnat.fields,by decide,s.ofnat.parent,IotaWitness.spine 29 [Level.zero] [e1,e683,e683],getOfLookup rfl,⟨rfl,⟨0,s.ofnat.data⟩,rfl,s.ofnat.universes.symm⟩⟩

private theorem h9970 (s : Reads G) : Core.DefEq G.1 G.2 e683 e339 true :=
  baseFull (.defeq_red e683 e339 e339 true true false (h1948 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 1 [] []) s.elim29 s.plain29) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9971 (s : Reads G) : Core.DefEq G.1 G.2 e8882 e339 true :=
  baseFull (.defeq_red e8882 e683 e339 true true true (h9968 s) (fun _ => h9970 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9972 (s : Reads G) : Core.DefEq G.1 G.2 e8878 e339 true :=
  baseFull (.defeq_red e8878 e8882 e339 true true true (h9958 s) (fun _ => h9971 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9973 (s : Reads G) : Core.DefEq G.1 G.2 e686 e339 true :=
  baseFull (.defeq_red e686 e8878 e339 true true true (h9947 s) (fun _ => h9972 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9974 (s : Reads G) : Core.DefEq G.1 G.2 e339 e686 true :=
  baseFull (.defeq_symm e339 e686 true true (h9973 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10739 (s : Reads G) : Core.Check G.1 G.2 e5987 e0 :=
  baseFull (.check_pi e5948 e9 e9 e9 e0 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5951] rfl e9 0 (by decide)) (h2487 s) (.inl rfl) (h222 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10740 (s : Reads G) : Core.Check G.1 G.2 e5989 e0 :=
  baseFull (.check_pi e1 e5988 e5987 e0 e0 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e5988 0 (by decide)) (h1 s) (.inl rfl) (h10739 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10741 (s : Reads G) : Core.Check G.1 G.2 e682 e0 :=
  baseFull (.check_pi e1 e681 e5989 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e681 0 (by decide)) (h1 s) (.inl rfl) (h10740 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10811 (s : Reads G) : Core.Check G.1 G.2 e9163 e579 :=
  baseFull (.check_app e660 e4972 e580 e1 e579 e1 e579 (h2477 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10812 (s : Reads G) : Core.Check G.1 G.2 e9174 e577 :=
  baseFull (.check_app e9163 e5965 e579 e1 e577 e1 e577 (h10811 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10814 (s : Reads G) : Core.Check G.1 G.2 e9175 e1808 :=
  baseFull (.check_app e578 e9174 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h10812 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9174] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10815 (s : Reads G) : Core.Check G.1 G.2 e9176 e9 :=
  baseFull (.check_app e9175 e636 e1808 e577 e9 e577 e9 (h10814 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10832 (s : Reads G) : Core.Check G.1 G.2 e9186 e577 :=
  baseFull (.check_app e687 e4972 e579 e1 e577 e1 e577 (h2687 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10834 (s : Reads G) : Core.Check G.1 G.2 e9187 e1808 :=
  baseFull (.check_app e578 e9186 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h10832 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9186] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10835 (s : Reads G) : Core.Check G.1 G.2 e9188 e9 :=
  baseFull (.check_app e9187 e636 e1808 e577 e9 e577 e9 (h10834 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10840 (s : Reads G) : Core.Check G.1 G.2 e9143 e682 :=
  baseFull (.check_fvar 0 e682 ⟨by decide, by decide⟩)

private theorem h10844 (s : Reads G) : Core.Check G.1 G.2 e9144 e9195 :=
  baseFull (.check_app e9143 e686 e682 e1 e681 e1 e9195 (h10840 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e681 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10846 (s : Reads G) : Core.Check G.1 G.2 e9189 e9196 :=
  baseFull (.check_app e9144 e4972 e9195 e1 e9194 e1 e9196 (h10844 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9194 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10847 (s : Reads G) : Core.Check G.1 G.2 e9192 e9188 :=
  baseFull (.check_fvar 2 e9188 ⟨by decide, by decide⟩)

private theorem h10849 (s : Reads G) : Core.Check G.1 G.2 e9193 e9 :=
  baseFull (.check_app e9189 e9192 e9196 e9188 e9 e9188 e9 (h10846 s) (.inl rfl) (h10847 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9192] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10850 (s : Reads G) : Core.Check G.1 G.2 e9191 e9 :=
  baseFull (.check_pi e9188 e9190 e9193 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e9192] rfl e9190 0 (by decide)) (h10835 s) (.inl rfl) (h10849 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10851 (s : Reads G) : Core.Check G.1 G.2 e9148 e9 :=
  baseFull (.check_pi e1 e9147 e9191 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e9147 0 (by decide)) (h1 s) (.inl rfl) (h10850 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10878 (s : Reads G) : Core.Check G.1 G.2 e9198 e579 :=
  baseFull (.check_app e660 e4974 e580 e1 e579 e1 e579 (h2477 s) (.inl rfl) (h69 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4974] rfl e579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10880 (s : Reads G) : Core.Check G.1 G.2 e9207 e1 :=
  baseFull (.check_app e37 e5965 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10882 (s : Reads G) : Core.Check G.1 G.2 e9208 e577 :=
  baseFull (.check_app e9198 e9207 e579 e1 e577 e1 e577 (h10878 s) (.inl rfl) (h10880 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9207] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10884 (s : Reads G) : Core.Check G.1 G.2 e9209 e1808 :=
  baseFull (.check_app e578 e9208 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h10882 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9208] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10885 (s : Reads G) : Core.Check G.1 G.2 e9210 e9 :=
  baseFull (.check_app e9209 e636 e1808 e577 e9 e577 e9 (h10884 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10901 (s : Reads G) : Core.Check G.1 G.2 e9202 e9220 :=
  baseFull (.check_app e9143 e4974 e682 e1 e681 e1 e9220 (h10840 s) (.inl rfl) (h69 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4974] rfl e681 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10912 (s : Reads G) : Core.Check G.1 G.2 e9211 e9221 :=
  baseFull (.check_app e9202 e9207 e9220 e1 e9219 e1 e9221 (h10901 s) (.inl rfl) (h10880 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9207] rfl e9219 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10913 (s : Reads G) : Core.Check G.1 G.2 e9214 e9210 :=
  baseFull (.check_fvar 3 e9210 ⟨by decide, by decide⟩)

private theorem h10915 (s : Reads G) : Core.Check G.1 G.2 e9215 e9 :=
  baseFull (.check_app e9211 e9214 e9221 e9210 e9 e9210 e9 (h10912 s) (.inl rfl) (h10913 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9214] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10916 (s : Reads G) : Core.Check G.1 G.2 e9213 e9 :=
  baseFull (.check_pi e9210 e9212 e9215 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e9214] rfl e9212 0 (by decide)) (h10885 s) (.inl rfl) (h10915 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10917 (s : Reads G) : Core.Check G.1 G.2 e9206 e9 :=
  baseFull (.check_pi e1 e9205 e9213 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e5965] rfl e9205 0 (by decide)) (h1 s) (.inl rfl) (h10916 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10918 (s : Reads G) : Core.Check G.1 G.2 e9154 e9 :=
  baseFull (.check_pi e1 e9153 e9206 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e9153 0 (by decide)) (h1 s) (.inl rfl) (h10917 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10923 (s : Reads G) : Core.Check G.1 G.2 e9167 e9224 :=
  baseFull (.check_app e9143 e4972 e682 e1 e681 e1 e9224 (h10840 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e681 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10925 (s : Reads G) : Core.Check G.1 G.2 e9177 e9225 :=
  baseFull (.check_app e9167 e5965 e9224 e1 e9223 e1 e9225 (h10923 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e9223 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10926 (s : Reads G) : Core.Check G.1 G.2 e9182 e9176 :=
  baseFull (.check_fvar 3 e9176 ⟨by decide, by decide⟩)

private theorem h10928 (s : Reads G) : Core.Check G.1 G.2 e9183 e9 :=
  baseFull (.check_app e9177 e9182 e9225 e9176 e9 e9176 e9 (h10925 s) (.inl rfl) (h10926 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9182] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10929 (s : Reads G) : Core.Check G.1 G.2 e9184 e9 :=
  baseFull (.check_pi e9154 e9183 e9183 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e9222] rfl e9183 0 (by decide)) (h10918 s) (.inl rfl) (h10928 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10930 (s : Reads G) : Core.Check G.1 G.2 e9185 e9 :=
  baseFull (.check_pi e9148 e9184 e9184 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e9197] rfl e9184 0 (by decide)) (h10851 s) (.inl rfl) (h10929 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10931 (s : Reads G) : Core.Check G.1 G.2 e9181 e9 :=
  baseFull (.check_pi e9176 e9180 e9185 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e9182] rfl e9180 0 (by decide)) (h10815 s) (.inl rfl) (h10930 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10932 (s : Reads G) : Core.Check G.1 G.2 e9173 e9 :=
  baseFull (.check_pi e1 e9172 e9181 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e5965] rfl e9172 0 (by decide)) (h1 s) (.inl rfl) (h10931 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10933 (s : Reads G) : Core.Check G.1 G.2 e9162 e9 :=
  baseFull (.check_pi e1 e9161 e9173 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e9161 0 (by decide)) (h1 s) (.inl rfl) (h10932 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10934 (s : Reads G) : Core.Check G.1 G.2 e711 e9 :=
  baseFull (.check_pi e682 e710 e9162 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e9143] rfl e710 0 (by decide)) (h10741 s) (.inl rfl) (h10933 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h11108 (s : Reads G) : Core.Check G.1 G.2 e9318 e579 :=
  baseFull (.check_app e660 e6751 e580 e1 e579 e1 e579 (h2477 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11109 (s : Reads G) : Core.Check G.1 G.2 e9319 e577 :=
  baseFull (.check_app e9318 e5965 e579 e1 e577 e1 e577 (h11108 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11111 (s : Reads G) : Core.Check G.1 G.2 e9320 e1808 :=
  baseFull (.check_app e578 e9319 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h11109 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9319] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11112 (s : Reads G) : Core.Check G.1 G.2 e9321 e9 :=
  baseFull (.check_app e9320 e636 e1808 e577 e9 e577 e9 (h11111 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11126 (s : Reads G) : Core.Check G.1 G.2 e9322 e9332 :=
  baseFull (.check_app e9143 e6751 e682 e1 e681 e1 e9332 (h10840 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e681 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11132 (s : Reads G) : Core.Check G.1 G.2 e9323 e9333 :=
  baseFull (.check_app e9322 e5965 e9332 e1 e9331 e1 e9333 (h11126 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e9331 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11133 (s : Reads G) : Core.Check G.1 G.2 e9326 e9321 :=
  baseFull (.check_fvar 4 e9321 ⟨by decide, by decide⟩)

private theorem h11135 (s : Reads G) : Core.Check G.1 G.2 e9327 e9 :=
  baseFull (.check_app e9323 e9326 e9333 e9321 e9 e9321 e9 (h11132 s) (.inl rfl) (h11133 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9326] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11136 (s : Reads G) : Core.Check G.1 G.2 e9325 e9 :=
  baseFull (.check_pi e9321 e9324 e9327 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e9326] rfl e9324 0 (by decide)) (h11112 s) (.inl rfl) (h11135 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h11137 (s : Reads G) : Core.Check G.1 G.2 e9272 e28 :=
  baseFull (.check_lam e1 e9271 e9325 e9 e9 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6751] rfl e9271 0 (by decide)) (h1 s) (.inl rfl) (h11136 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11153 (s : Reads G) : Core.Check G.1 G.2 e9273 e9340 :=
  baseFull (.check_app e1284 e9272 e8865 e28 e461 e28 e9340 (h9913 s) (.inl rfl) (h11137 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9272] rfl e461 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11160 (s : Reads G) : Core.Check G.1 G.2 e9274 e9343 :=
  baseFull (.check_app e9273 e4972 e9340 e1 e9339 e1 e9343 (h11153 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9339 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11162 (s : Reads G) : Core.Check G.1 G.2 e339 e1 :=
  baseFull (.check_const 1 0 0 [] e1 e1 rfl s.c29 (by lv) ⟨by decide, by decide⟩)

private theorem h11164 (s : Reads G) : Core.Check G.1 G.2 e1342 e579 :=
  baseFull (.check_app e660 e339 e580 e1 e579 e1 e579 (h2477 s) (.inl rfl) (h11162 s) (fun h => (h rfl).elim) (by exact plugCorrect [e339] rfl e579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11165 (s : Reads G) : Core.Check G.1 G.2 e9275 e577 :=
  baseFull (.check_app e1342 e5965 e579 e1 e577 e1 e577 (h11164 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11167 (s : Reads G) : Core.Check G.1 G.2 e9276 e1808 :=
  baseFull (.check_app e578 e9275 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h11165 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9275] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11168 (s : Reads G) : Core.Check G.1 G.2 e9277 e9 :=
  baseFull (.check_app e9276 e636 e1808 e577 e9 e577 e9 (h11167 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11173 (s : Reads G) : Core.Check G.1 G.2 e9197 e9148 :=
  baseFull (.check_fvar 4 e9148 ⟨by decide, by decide⟩)

private theorem h11182 (s : Reads G) : Core.Check G.1 G.2 e9299 e9351 :=
  baseFull (.check_app e9197 e5965 e9148 e1 e9147 e1 e9351 (h11173 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e9147 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11183 (s : Reads G) : Core.Check G.1 G.2 e9344 e9277 :=
  baseFull (.check_fvar 5 e9277 ⟨by decide, by decide⟩)

private theorem h11189 (s : Reads G) : Core.DefEq G.1 G.2 e1342 e687 true :=
  baseFull (.defeq_app e660 e339 e660 e686 true true (fun h => (h rfl).elim) (fun _ => h9974 s) (.shape_const e1342 21 [] [e339] (Spine.spine_app _ e339 _ [] (Spine.spine_head e660 (fun _ _ h => nomatch h))) s.elim45 (by rw [s.class45]; decide) (by rw [s.class45]; decide)) (.shape_const e687 21 [] [e686] (Spine.spine_app _ e686 _ [] (Spine.spine_head e660 (fun _ _ h => nomatch h))) s.elim45 (by rw [s.class45]; decide) (by rw [s.class45]; decide)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h11190 (s : Reads G) : Core.DefEq G.1 G.2 e9275 e9346 false :=
  baseFull (.defeq_app_ev e1342 e5965 e687 e5965 e9275 e9346 false false (fun _ => relax (h11189 s) (by decide) (by decide)) (fun h => (h rfl).elim) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class49, s.class45, s.class43, s.class76, s.class7,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class49, s.class45, s.class43, s.class76, s.class7,Expr.fvb]⟩, (by simp [primitiveClass,s.class49, s.class45, s.class43, s.class76, s.class7]), (by simp [primitiveClass,s.class49, s.class45, s.class43, s.class76, s.class7])⟩ ⟨by decide,by decide,.inl rfl⟩)

private theorem h11195 (s : Reads G) : Core.DefEq G.1 G.2 e9276 e9347 false :=
  baseFull (.defeq_app e578 e9275 e578 e9346 false false (fun h => (h rfl).elim) (fun _ => h11190 s) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e9275]) s.elim43 s.plain43) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e9346]) s.elim43 s.plain43) ⟨by decide,by decide,.inl rfl⟩)

private theorem h11200 (s : Reads G) : Core.DefEq G.1 G.2 e9277 e9348 false :=
  baseFull (.defeq_app e9276 e636 e9347 e636 false false (fun _ => h11195 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e9275,e636]) s.elim43 s.plain43) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e9346,e636]) s.elim43 s.plain43) ⟨by decide,by decide,.inl rfl⟩)

private theorem h11203 (s : Reads G) : Core.Check G.1 G.2 e9345 e9352 :=
  baseFull (.check_app_open e9299 e9344 e9351 e9348 e9350 e9277 e9352 (h11182 s) (.inl rfl) (h11183 s) (fun _ => h11200 s) trivial (by exact plugCorrect [e9344] rfl e9350 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11207 (s : Reads G) : Core.Check G.1 G.2 e9301 e9353 :=
  baseFull (.check_lam e9277 e9300 e9345 e9352 e9350 e9 5 Level.zero (by decide) (by exact plugCorrect [e9344] rfl e9300 0 (by decide)) (h11168 s) (.inl rfl) (h11203 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11224 (s : Reads G) : Core.Red G.1 G.2 e9334 e9357 :=
  baseFull (.red_beta e1 e9271 e339 e9357 (by exact plugCorrect [e339] rfl e9271 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11236 (s : Reads G) : Core.DefEq G.1 G.2 e9354 e9144 true :=
  baseFull (.defeq_app e9143 e339 e9143 e686 true true (fun h => (h rfl).elim) (fun _ => h9974 s) (.shape_other _ e9143 [e339] (Spine.spine_app _ e339 _ [] (Spine.spine_head e9143 (fun _ _ h => nomatch h))) (by trivial)) (.shape_other _ e9143 [e686] (Spine.spine_app _ e686 _ [] (Spine.spine_head e9143 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h11241 (s : Reads G) : Core.DefEq G.1 G.2 e9355 e9349 true :=
  baseFull (.defeq_app e9354 e5965 e9144 e5965 true true (fun _ => h11236 s) (fun h => (h rfl).elim) (.shape_other _ e9143 [e339,e5965] (Spine.spine_app _ e5965 _ [e339] (Spine.spine_app _ e339 _ [] (Spine.spine_head e9143 (fun _ _ h => nomatch h)))) (by trivial)) (.shape_other _ e9143 [e686,e5965] (Spine.spine_app _ e5965 _ [e686] (Spine.spine_app _ e686 _ [] (Spine.spine_head e9143 (fun _ _ h => nomatch h)))) (by trivial)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h11246 (s : Reads G) : Core.DefEq G.1 G.2 e9359 e9360 true :=
  baseFull (.defeq_app e9355 e9358 e9349 e9358 true true (fun _ => h11241 s) (fun h => (h rfl).elim) (.shape_other _ e9143 [e339,e5965,e9358] (Spine.spine_app _ e9358 _ [e339,e5965] (Spine.spine_app _ e5965 _ [e339] (Spine.spine_app _ e339 _ [] (Spine.spine_head e9143 (fun _ _ h => nomatch h))))) (by trivial)) (.shape_other _ e9143 [e686,e5965,e9358] (Spine.spine_app _ e9358 _ [e686,e5965] (Spine.spine_app _ e5965 _ [e686] (Spine.spine_app _ e686 _ [] (Spine.spine_head e9143 (fun _ _ h => nomatch h))))) (by trivial)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h11247 (s : Reads G) : Core.DefEq G.1 G.2 e9357 e9353 true :=
  baseFull (.defeq_pi e9277 e9277 e9356 e9350 e9359 e9360 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e9358] rfl e9356 0 (by decide)) (by exact plugCorrect [e9358] rfl e9350 0 (by decide)) (fun _ => h11246 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h11248 (s : Reads G) : Core.DefEq G.1 G.2 e9334 e9353 true :=
  baseFull (.defeq_red e9334 e9357 e9353 true true true (h11224 s) (fun _ => h11247 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11249 (s : Reads G) : Core.DefEq G.1 G.2 e9353 e9334 true :=
  baseFull (.defeq_symm e9353 e9334 true true (h11248 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11251 (s : Reads G) : Core.Check G.1 G.2 e9302 e9342 :=
  baseFull (.check_app e9274 e9301 e9343 e9334 e9342 e9353 e9342 (h11160 s) (.inl rfl) (h11207 s) (fun _ => h11249 s) (by exact plugCorrect [e9301] rfl e9342 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11380 (s : Reads G) : Core.Check G.1 G.2 e8690 e1 :=
  baseFull (.check_app e37 e7638 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h6492 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7638] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11382 (s : Reads G) : Core.Check G.1 G.2 e9361 e579 :=
  baseFull (.check_app e660 e8690 e580 e1 e579 e1 e579 (h2477 s) (.inl rfl) (h11380 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8690] rfl e579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11383 (s : Reads G) : Core.Check G.1 G.2 e9362 e577 :=
  baseFull (.check_app e9361 e5965 e579 e1 e577 e1 e577 (h11382 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11385 (s : Reads G) : Core.Check G.1 G.2 e9363 e1808 :=
  baseFull (.check_app e578 e9362 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h11383 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9362] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11386 (s : Reads G) : Core.Check G.1 G.2 e9364 e9 :=
  baseFull (.check_app e9363 e636 e1808 e577 e9 e577 e9 (h11385 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11405 (s : Reads G) : Core.Check G.1 G.2 e9426 e1 :=
  baseFull (.check_fvar 7 e1 ⟨by decide, by decide⟩)

private theorem h11407 (s : Reads G) : Core.Check G.1 G.2 e9427 e577 :=
  baseFull (.check_app e9361 e9426 e579 e1 e577 e1 e577 (h11382 s) (.inl rfl) (h11405 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9426] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11409 (s : Reads G) : Core.Check G.1 G.2 e9428 e1808 :=
  baseFull (.check_app e578 e9427 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h11407 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9427] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11410 (s : Reads G) : Core.Check G.1 G.2 e9429 e9 :=
  baseFull (.check_app e9428 e636 e1808 e577 e9 e577 e9 (h11409 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11426 (s : Reads G) : Core.Check G.1 G.2 e9368 e9436 :=
  baseFull (.check_app e9143 e8690 e682 e1 e681 e1 e9436 (h10840 s) (.inl rfl) (h11380 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8690] rfl e681 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11429 (s : Reads G) : Core.Check G.1 G.2 e9430 e9437 :=
  baseFull (.check_app e9368 e9426 e9436 e1 e9435 e1 e9437 (h11426 s) (.inl rfl) (h11405 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9426] rfl e9435 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11430 (s : Reads G) : Core.Check G.1 G.2 e9433 e9429 :=
  baseFull (.check_fvar 8 e9429 ⟨by decide, by decide⟩)

private theorem h11432 (s : Reads G) : Core.Check G.1 G.2 e9434 e9 :=
  baseFull (.check_app e9430 e9433 e9437 e9429 e9 e9429 e9 (h11429 s) (.inl rfl) (h11430 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9433] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11433 (s : Reads G) : Core.Check G.1 G.2 e9432 e9 :=
  baseFull (.check_pi e9429 e9431 e9434 e9 e9 8 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e9433] rfl e9431 0 (by decide)) (h11410 s) (.inl rfl) (h11432 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h11435 (s : Reads G) : Core.Check G.1 G.2 e9372 e28 :=
  baseFull (.check_lam e1 e9371 e9432 e9 e9 e0 7 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e9426] rfl e9371 0 (by decide)) (h1 s) (.inl rfl) (h11433 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11451 (s : Reads G) : Core.Check G.1 G.2 e9373 e9444 :=
  baseFull (.check_app e1284 e9372 e8865 e28 e461 e28 e9444 (h9913 s) (.inl rfl) (h11435 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9372] rfl e461 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11458 (s : Reads G) : Core.Check G.1 G.2 e9374 e9447 :=
  baseFull (.check_app e9373 e5965 e9444 e1 e9443 e1 e9447 (h11451 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e9443 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11460 (s : Reads G) : Core.Check G.1 G.2 e9375 e577 :=
  baseFull (.check_app e9361 e339 e579 e1 e577 e1 e577 (h11382 s) (.inl rfl) (h11162 s) (fun h => (h rfl).elim) (by exact plugCorrect [e339] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11462 (s : Reads G) : Core.Check G.1 G.2 e9376 e1808 :=
  baseFull (.check_app e578 e9375 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h11460 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9375] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11463 (s : Reads G) : Core.Check G.1 G.2 e9377 e9 :=
  baseFull (.check_app e9376 e636 e1808 e577 e9 e577 e9 (h11462 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11514 (s : Reads G) : Core.Check G.1 G.2 e1370 e9472 :=
  baseFull (.check_const 156 1 0 [Level.zero] e1369 e9472 rfl s.c71 (by lv) ⟨by decide, by decide⟩)

private theorem h11521 (s : Reads G) : Core.Check G.1 G.2 e9378 e9473 :=
  baseFull (.check_app e9368 e339 e9436 e1 e9435 e1 e9473 (h11426 s) (.inl rfl) (h11162 s) (fun h => (h rfl).elim) (by exact plugCorrect [e339] rfl e9435 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11522 (s : Reads G) : Core.Check G.1 G.2 e9448 e9377 :=
  baseFull (.check_fvar 7 e9377 ⟨by decide, by decide⟩)

private theorem h11524 (s : Reads G) : Core.Check G.1 G.2 e9449 e9 :=
  baseFull (.check_app e9378 e9448 e9473 e9377 e9 e9377 e9 (h11521 s) (.inl rfl) (h11522 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9448] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11529 (s : Reads G) : Core.Check G.1 G.2 e9450 e9474 :=
  baseFull (.check_app e1370 e9449 e9472 e9 e1368 e9 e9474 (h11514 s) (.inl rfl) (h11524 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9449] rfl e1368 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11550 (s : Reads G) : Core.Check G.1 G.2 e1393 e9487 :=
  baseFull (.check_const 953 2 0 [Level.zero,(Level.succ Level.zero)] e1392 e9487 rfl s.c72 (by lv) ⟨by decide, by decide⟩)

private theorem h11581 (s : Reads G) : Core.Check G.1 G.2 e1394 e9498 :=
  baseFull (.check_app e1393 e577 e9487 e0 e9486 e0 e9498 (h11550 s) (.inl rfl) (h2468 s) (fun h => (h rfl).elim) (by exact plugCorrect [e577] rfl e9486 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11609 (s : Reads G) : Core.Check G.1 G.2 e9381 e9506 :=
  baseFull (.check_app e1394 e9375 e9498 e577 e9497 e577 e9506 (h11581 s) (.inl rfl) (h11460 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9375] rfl e9497 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11628 (s : Reads G) : Core.Check G.1 G.2 e9507 e577 :=
  baseFull (.check_fvar 8 e577 ⟨by decide, by decide⟩)

private theorem h11630 (s : Reads G) : Core.Check G.1 G.2 e9508 e9 :=
  baseFull (.check_app e9376 e9507 e1808 e577 e9 e577 e9 (h11462 s) (.inl rfl) (h11628 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9507] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11640 (s : Reads G) : Core.Check G.1 G.2 e1401 e1808 :=
  baseFull (.check_app e578 e636 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11641 (s : Reads G) : Core.Check G.1 G.2 e9509 e9 :=
  baseFull (.check_app e1401 e9507 e1808 e577 e9 e577 e9 (h11640 s) (.inl rfl) (h11628 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9507] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11647 (s : Reads G) : Core.Check G.1 G.2 e9383 e9520 :=
  baseFull (.check_app e846 e9377 e7671 e9 e7670 e9 e9520 (h6543 s) (.inl rfl) (h11463 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9377] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11649 (s : Reads G) : Core.Check G.1 G.2 e9451 e7669 :=
  baseFull (.check_app e9383 e9448 e9520 e9377 e7669 e9377 e7669 (h11647 s) (.inl rfl) (h11522 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9448] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11654 (s : Reads G) : Core.Check G.1 G.2 e9510 e9521 :=
  baseFull (.check_app e9451 e9508 e7669 e9 e842 e9 e9521 (h11649 s) (.inl rfl) (h11630 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9508] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11655 (s : Reads G) : Core.Check G.1 G.2 e9515 e9508 :=
  baseFull (.check_fvar 9 e9508 ⟨by decide, by decide⟩)

private theorem h11657 (s : Reads G) : Core.Check G.1 G.2 e9516 e9 :=
  baseFull (.check_app e9510 e9515 e9521 e9508 e9 e9508 e9 (h11654 s) (.inl rfl) (h11655 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9515] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11659 (s : Reads G) : Core.Check G.1 G.2 e9517 e9 :=
  baseFull (.check_pi e9516 e761 e761 e9 e9 10 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e9522] rfl e761 0 (by decide)) (h11657 s) (.inl rfl) (h4331 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h11660 (s : Reads G) : Core.Check G.1 G.2 e9518 e9 :=
  baseFull (.check_pi e9509 e9517 e9517 e9 e9 10 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e9519] rfl e9517 0 (by decide)) (h11641 s) (.inl rfl) (h11659 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h11662 (s : Reads G) : Core.Check G.1 G.2 e9514 e9521 :=
  baseFull (.check_lam e9508 e9513 e9518 e9 e9 e9 9 Level.zero (by decide) (by exact plugCorrect [e9515] rfl e9513 0 (by decide)) (h11630 s) (.inl rfl) (h11660 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11668 (s : Reads G) : Core.Check G.1 G.2 e9457 e9500 :=
  baseFull (.check_lam e577 e9456 e9514 e9521 e9499 e0 8 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e9507] rfl e9456 0 (by decide)) (h2468 s) (.inl rfl) (h11662 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11685 (s : Reads G) : Core.Check G.1 G.2 e9458 e9529 :=
  baseFull (.check_app e9381 e9457 e9506 e9500 e9505 e9500 e9529 (h11609 s) (.inl rfl) (h11668 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9457] rfl e9505 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11698 (s : Reads G) : Core.Check G.1 G.2 e9459 e9533 :=
  baseFull (.check_app e9458 e636 e9529 e577 e9528 e577 e9533 (h11685 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9528 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11703 (s : Reads G) : Core.Check G.1 G.2 e9460 e9535 :=
  baseFull (.check_app e9459 e9448 e9533 e9377 e9532 e9377 e9535 (h11698 s) (.inl rfl) (h11522 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9448] rfl e9532 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11705 (s : Reads G) : Core.Check G.1 G.2 e9395 e9 :=
  baseFull (.check_app e1401 e9375 e1808 e577 e9 e577 e9 (h11640 s) (.inl rfl) (h11460 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9375] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11712 (s : Reads G) : Core.Check G.1 G.2 e9397 e9 :=
  baseFull (.check_app e9376 e9375 e1808 e577 e9 e577 e9 (h11462 s) (.inl rfl) (h11460 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9375] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11717 (s : Reads G) : Core.Check G.1 G.2 e9461 e9539 :=
  baseFull (.check_app e9451 e9397 e7669 e9 e842 e9 e9539 (h11649 s) (.inl rfl) (h11712 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9397] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11718 (s : Reads G) : Core.Check G.1 G.2 e1425 e8927 :=
  baseFull (.check_app e1249 e577 e8810 e0 e8809 e0 e8927 (h9461 s) (.inl rfl) (h2468 s) (fun h => (h rfl).elim) (by exact plugCorrect [e577] rfl e8809 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11723 (s : Reads G) : Core.Check G.1 G.2 e9399 e9397 :=
  baseFull (.check_app e1425 e9375 e8927 e577 e8926 e577 e9397 (h11718 s) (.inl rfl) (h11460 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9375] rfl e8926 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11725 (s : Reads G) : Core.Check G.1 G.2 e9462 e9 :=
  baseFull (.check_app e9461 e9399 e9539 e9397 e9 e9397 e9 (h11717 s) (.inl rfl) (h11723 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9399] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11727 (s : Reads G) : Core.Check G.1 G.2 e9463 e9 :=
  baseFull (.check_pi e9462 e761 e761 e9 e9 8 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e9540] rfl e761 0 (by decide)) (h11725 s) (.inl rfl) (h4331 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h11732 (s : Reads G) : Core.Check G.1 G.2 e9464 e9541 :=
  baseFull (.check_app e1370 e9463 e9472 e9 e1368 e9 e9541 (h11514 s) (.inl rfl) (h11727 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9463] rfl e1368 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11741 (s : Reads G) : Core.Check G.1 G.2 e1525 e9547 :=
  baseFull (.check_const 192 1 0 [(Level.succ Level.zero)] e1524 e9547 rfl s.c73 (by lv) ⟨by decide, by decide⟩)

private theorem h11752 (s : Reads G) : Core.Check G.1 G.2 e1526 e9551 :=
  baseFull (.check_app e1525 e577 e9547 e0 e9546 e0 e9551 (h11741 s) (.inl rfl) (h2468 s) (fun h => (h rfl).elim) (by exact plugCorrect [e577] rfl e9546 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11754 (s : Reads G) : Core.Check G.1 G.2 e1550 e1527 :=
  baseFull (.check_const 952 0 0 [] e1527 e1527 rfl s.c79 (by lv) ⟨by decide, by decide⟩)

private theorem h11772 (s : Reads G) : Core.Check G.1 G.2 e1551 e9559 :=
  baseFull (.check_app e1526 e1550 e9551 e1527 e9550 e1527 e9559 (h11752 s) (.inl rfl) (h11754 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1550] rfl e9550 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11789 (s : Reads G) : Core.Check G.1 G.2 e1552 e9566 :=
  baseFull (.check_app e1551 e636 e9559 e577 e9558 e577 e9566 (h11772 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9558 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11790 (s : Reads G) : Core.Check G.1 G.2 e641 e577 :=
  baseFull (.check_const 16 0 0 [] e577 e577 rfl s.c49 (by lv) ⟨by decide, by decide⟩)

private theorem h11803 (s : Reads G) : Core.Check G.1 G.2 e1553 e9571 :=
  baseFull (.check_app e1552 e641 e9566 e577 e9565 e577 e9571 (h11789 s) (.inl rfl) (h11790 s) (fun h => (h rfl).elim) (by exact plugCorrect [e641] rfl e9565 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11804 (s : Reads G) : Core.Check G.1 G.2 e9536 e9395 :=
  baseFull (.check_fvar 8 e9395 ⟨by decide, by decide⟩)

private theorem h11815 (s : Reads G) : Core.Red G.1 G.2 e9572 e9577 :=
  baseFull (.red_beta e1 e658 e8690 e9577 (by exact plugCorrect [e8690] rfl e658 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11816 (s : Reads G) : Core.Red G.1 G.2 e9573 e9578 :=
  baseFull (.red_app e9572 e9577 e339 (h11815 s) ⟨by decide, by decide⟩)

private theorem h11819 (s : Reads G) : Core.Red G.1 G.2 e9578 e9579 :=
  baseFull (.red_beta e1 e9576 e339 e9579 (by exact plugCorrect [e339] rfl e9576 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11820 (s : Reads G) : Core.Red G.1 G.2 e9573 e9579 :=
  baseFull (.red_trans e9573 e9578 e9579 (h11816 s) (h11819 s) ⟨by decide, by decide⟩)

private theorem h11821 (s : Reads G) : Core.Red G.1 G.2 e9574 e9580 :=
  baseFull (.red_app e582 e6171 e8690 (h3086 s) ⟨by decide, by decide⟩)

private theorem h11822 (s : Reads G) : Core.Red G.1 G.2 e9575 e9581 :=
  baseFull (.red_app e9574 e9580 e655 (h11821 s) ⟨by decide, by decide⟩)

private theorem h11823 (s : Reads G) : Core.Red G.1 G.2 e9579 e9582 :=
  baseFull (.red_app e9575 e9581 e339 (h11822 s) ⟨by decide, by decide⟩)

private theorem h11824 (s : Reads G) : Core.Red G.1 G.2 e9580 e9583 :=
  baseFull (.red_app e6171 e6183 e8690 (h3111 s) ⟨by decide, by decide⟩)

private theorem h11831 (s : Reads G) : Core.Red G.1 G.2 e9583 e9587 :=
  baseFull (.red_beta e1 e6182 e8690 e9587 (by exact plugCorrect [e8690] rfl e6182 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11832 (s : Reads G) : Core.Red G.1 G.2 e9580 e9587 :=
  baseFull (.red_trans e9580 e9583 e9587 (h11824 s) (h11831 s) ⟨by decide, by decide⟩)

private theorem h11833 (s : Reads G) : Core.Red G.1 G.2 e9581 e9588 :=
  baseFull (.red_app e9580 e9587 e655 (h11832 s) ⟨by decide, by decide⟩)

private theorem h11837 (s : Reads G) : Core.Red G.1 G.2 e9588 e9590 :=
  baseFull (.red_beta e6177 e9586 e655 e9590 (by exact plugCorrect [e655] rfl e9586 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11838 (s : Reads G) : Core.Red G.1 G.2 e9581 e9590 :=
  baseFull (.red_trans e9581 e9588 e9590 (h11833 s) (h11837 s) ⟨by decide, by decide⟩)

private theorem h11839 (s : Reads G) : Core.Red G.1 G.2 e9582 e9591 :=
  baseFull (.red_app e9581 e9590 e339 (h11838 s) ⟨by decide, by decide⟩)

private theorem h11840 (s : Reads G) : Core.Red G.1 G.2 e9584 e9592 :=
  baseFull (.red_app e6178 e6193 e8690 (h3130 s) ⟨by decide, by decide⟩)

private theorem h11841 (s : Reads G) : Core.Red G.1 G.2 e9589 e9593 :=
  baseFull (.red_app e9584 e9592 e655 (h11840 s) ⟨by decide, by decide⟩)

private theorem h11842 (s : Reads G) : Core.Red G.1 G.2 e9592 e9594 :=
  baseFull (.red_app e6193 e6219 e8690 (h3180 s) ⟨by decide, by decide⟩)

private theorem h11846 (s : Reads G) : Core.Red G.1 G.2 e9594 e9596 :=
  baseFull (.red_beta e1 e6218 e8690 e9596 (by exact plugCorrect [e8690] rfl e6218 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11847 (s : Reads G) : Core.Red G.1 G.2 e9592 e9596 :=
  baseFull (.red_trans e9592 e9594 e9596 (h11842 s) (h11846 s) ⟨by decide, by decide⟩)

private theorem h11848 (s : Reads G) : Core.Red G.1 G.2 e9593 e9597 :=
  baseFull (.red_app e9592 e9596 e655 (h11847 s) ⟨by decide, by decide⟩)

private theorem h11851 (s : Reads G) : Core.Red G.1 G.2 e9597 e9598 :=
  baseFull (.red_beta e6177 e9595 e655 e9598 (by exact plugCorrect [e655] rfl e9595 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11859 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e7638 true :=
  baseFull (.stuck_fvar e7638 e1 6 [] (by decide) (Spine.spine_head e7638 (fun _ _ h => nomatch h)))

private theorem h11860 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e8690 false :=
  baseFull (.stuck_succ 2 e7638 e7638 true (by decide) s.class7 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h11859 s))

private theorem h11861 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e8690 e7638 :=
  baseFull (.nat_safe_stuck e37 e7638 (h11860 s) ⟨by decide, by decide⟩)

private theorem h11862 (s : Reads G) : Core.Red G.1 G.2 e9598 e9599 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e6199) (z := e6227) (s := e6234) (mj := e8690) (ts := []) (x := e7638) (safe := e7638) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h11861 s)

private theorem h11863 (s : Reads G) : Core.Red G.1 G.2 e9599 e9600 :=
  baseFull (.red_app e6239 e6263 e7638 (h3283 s) ⟨by decide, by decide⟩)

private theorem h11869 (s : Reads G) : Core.Red G.1 G.2 e9600 e9603 :=
  baseFull (.red_beta e1 e6262 e7638 e9603 (by exact plugCorrect [e7638] rfl e6262 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11894 (s : Reads G) : Core.Red G.1 G.2 e9601 e9615 :=
  baseFull (.red_beta e1 e6233 e7638 e9615 (by exact plugCorrect [e7638] rfl e6233 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11895 (s : Reads G) : Core.Red G.1 G.2 e9603 e9616 :=
  baseFull (.red_app e9601 e9615 e9602 (h11894 s) ⟨by decide, by decide⟩)

private theorem h11903 (s : Reads G) : Core.Red G.1 G.2 e9616 e9619 :=
  baseFull (.red_beta e9607 e9614 e9602 e9619 (by exact plugCorrect [e9602] rfl e9614 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11904 (s : Reads G) : Core.Red G.1 G.2 e9603 e9619 :=
  baseFull (.red_trans e9603 e9616 e9619 (h11895 s) (h11903 s) ⟨by decide, by decide⟩)

private theorem h11905 (s : Reads G) : Core.Red G.1 G.2 e9600 e9619 :=
  baseFull (.red_trans e9600 e9603 e9619 (h11869 s) (h11904 s) ⟨by decide, by decide⟩)

private theorem h11906 (s : Reads G) : Core.Red G.1 G.2 e9599 e9619 :=
  baseFull (.red_trans e9599 e9600 e9619 (h11863 s) (h11905 s) ⟨by decide, by decide⟩)

private theorem h11907 (s : Reads G) : Core.Red G.1 G.2 e9598 e9619 :=
  baseFull (.red_trans e9598 e9599 e9619 (h11862 s) (h11906 s) ⟨by decide, by decide⟩)

private theorem h11908 (s : Reads G) : Core.Red G.1 G.2 e9597 e9619 :=
  baseFull (.red_trans e9597 e9598 e9619 (h11851 s) (h11907 s) ⟨by decide, by decide⟩)

private theorem h11909 (s : Reads G) : Core.Red G.1 G.2 e9593 e9619 :=
  baseFull (.red_trans e9593 e9597 e9619 (h11848 s) (h11908 s) ⟨by decide, by decide⟩)

private theorem h11910 (s : Reads G) : Core.Red G.1 G.2 e9589 e9619 :=
  baseFull (.red_trans e9589 e9593 e9619 (h11841 s) (h11909 s) ⟨by decide, by decide⟩)

private theorem h11917 (s : Reads G) : Core.Red G.1 G.2 e9590 e9617 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e9589 e9619 e9617 (.inr (h11910 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e9608,e9607,e9617,e9602],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e9608,e9607,e9617,e9602],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h11918 (s : Reads G) : Core.Red G.1 G.2 e9591 e9620 :=
  baseFull (.red_app e9590 e9617 e339 (h11917 s) ⟨by decide, by decide⟩)

private theorem h11919 (s : Reads G) : Core.Red G.1 G.2 e9611 e9621 :=
  baseFull (.red_app e655 e654 e8690 (h3341 s) ⟨by decide, by decide⟩)

private theorem h11920 (s : Reads G) : Core.Red G.1 G.2 e9617 e9622 :=
  baseFull (.red_app e9611 e9621 e9602 (h11919 s) ⟨by decide, by decide⟩)

private theorem h11921 (s : Reads G) : Core.Red G.1 G.2 e9620 e9623 :=
  baseFull (.red_app e9617 e9622 e339 (h11920 s) ⟨by decide, by decide⟩)

private theorem h11939 (s : Reads G) : Core.Red G.1 G.2 e9621 e9632 :=
  baseFull (.red_beta e1 e653 e8690 e9632 (by exact plugCorrect [e8690] rfl e653 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11940 (s : Reads G) : Core.Red G.1 G.2 e9622 e9633 :=
  baseFull (.red_app e9621 e9632 e9602 (h11939 s) ⟨by decide, by decide⟩)

private theorem h11946 (s : Reads G) : Core.Red G.1 G.2 e9633 e9635 :=
  baseFull (.red_beta e9624 e9631 e9602 e9635 (by exact plugCorrect [e9602] rfl e9631 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11947 (s : Reads G) : Core.Red G.1 G.2 e9622 e9635 :=
  baseFull (.red_trans e9622 e9633 e9635 (h11940 s) (h11946 s) ⟨by decide, by decide⟩)

private theorem h11948 (s : Reads G) : Core.Red G.1 G.2 e9623 e9636 :=
  baseFull (.red_app e9622 e9635 e339 (h11947 s) ⟨by decide, by decide⟩)

private theorem h11959 (s : Reads G) : Core.Red G.1 G.2 e9636 e9641 :=
  baseFull (.red_beta e1 e9634 e339 e9641 (by exact plugCorrect [e339] rfl e9634 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11960 (s : Reads G) : Core.Red G.1 G.2 e9623 e9641 :=
  baseFull (.red_trans e9623 e9636 e9641 (h11948 s) (h11959 s) ⟨by decide, by decide⟩)

private theorem h11961 (s : Reads G) : Core.Red G.1 G.2 e9625 e9642 :=
  baseFull (.red_app e632 e6321 e8690 (h3408 s) ⟨by decide, by decide⟩)

private theorem h11962 (s : Reads G) : Core.Red G.1 G.2 e9637 e9643 :=
  baseFull (.red_app e9625 e9642 e339 (h11961 s) ⟨by decide, by decide⟩)

private theorem h11963 (s : Reads G) : Core.Red G.1 G.2 e9638 e9644 :=
  baseFull (.red_app e9637 e9643 e638 (h11962 s) ⟨by decide, by decide⟩)

private theorem h11964 (s : Reads G) : Core.Red G.1 G.2 e9639 e9645 :=
  baseFull (.red_app e9638 e9644 e643 (h11963 s) ⟨by decide, by decide⟩)

private theorem h11965 (s : Reads G) : Core.Red G.1 G.2 e9640 e9646 :=
  baseFull (.red_app e9639 e9645 e649 (h11964 s) ⟨by decide, by decide⟩)

private theorem h11966 (s : Reads G) : Core.Red G.1 G.2 e9641 e9647 :=
  baseFull (.red_app e9640 e9646 e9602 (h11965 s) ⟨by decide, by decide⟩)

private theorem h11967 (s : Reads G) : Core.Red G.1 G.2 e9642 e9648 :=
  baseFull (.red_app e6321 e6356 e8690 (h3473 s) ⟨by decide, by decide⟩)

private theorem h11981 (s : Reads G) : Core.Red G.1 G.2 e9648 e9655 :=
  baseFull (.red_beta e1 e6355 e8690 e9655 (by exact plugCorrect [e8690] rfl e6355 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11982 (s : Reads G) : Core.Red G.1 G.2 e9642 e9655 :=
  baseFull (.red_trans e9642 e9648 e9655 (h11967 s) (h11981 s) ⟨by decide, by decide⟩)

private theorem h11983 (s : Reads G) : Core.Red G.1 G.2 e9643 e9656 :=
  baseFull (.red_app e9642 e9655 e339 (h11982 s) ⟨by decide, by decide⟩)

private theorem h12011 (s : Reads G) : Core.Red G.1 G.2 e9656 e9669 :=
  baseFull (.red_beta e1 e9654 e339 e9669 (by exact plugCorrect [e339] rfl e9654 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12012 (s : Reads G) : Core.Red G.1 G.2 e9643 e9669 :=
  baseFull (.red_trans e9643 e9656 e9669 (h11983 s) (h12011 s) ⟨by decide, by decide⟩)

private theorem h12013 (s : Reads G) : Core.Red G.1 G.2 e9644 e9670 :=
  baseFull (.red_app e9643 e9669 e638 (h12012 s) ⟨by decide, by decide⟩)

private theorem h12022 (s : Reads G) : Core.Red G.1 G.2 e9670 e9675 :=
  baseFull (.red_beta e6330 e9668 e638 e9675 (by exact plugCorrect [e638] rfl e9668 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12023 (s : Reads G) : Core.Red G.1 G.2 e9644 e9675 :=
  baseFull (.red_trans e9644 e9670 e9675 (h12013 s) (h12022 s) ⟨by decide, by decide⟩)

private theorem h12024 (s : Reads G) : Core.Red G.1 G.2 e9645 e9676 :=
  baseFull (.red_app e9644 e9675 e643 (h12023 s) ⟨by decide, by decide⟩)

private theorem h12032 (s : Reads G) : Core.Red G.1 G.2 e9676 e9681 :=
  baseFull (.red_beta e6333 e9674 e643 e9681 (by exact plugCorrect [e643] rfl e9674 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12033 (s : Reads G) : Core.Red G.1 G.2 e9645 e9681 :=
  baseFull (.red_trans e9645 e9676 e9681 (h12024 s) (h12032 s) ⟨by decide, by decide⟩)

private theorem h12034 (s : Reads G) : Core.Red G.1 G.2 e9646 e9682 :=
  baseFull (.red_app e9645 e9681 e649 (h12033 s) ⟨by decide, by decide⟩)

private theorem h12040 (s : Reads G) : Core.Red G.1 G.2 e9682 e9685 :=
  baseFull (.red_beta e6337 e9680 e649 e9685 (by exact plugCorrect [e649] rfl e9680 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12041 (s : Reads G) : Core.Red G.1 G.2 e9646 e9685 :=
  baseFull (.red_trans e9646 e9682 e9685 (h12034 s) (h12040 s) ⟨by decide, by decide⟩)

private theorem h12042 (s : Reads G) : Core.Red G.1 G.2 e9647 e9686 :=
  baseFull (.red_app e9646 e9685 e9602 (h12041 s) ⟨by decide, by decide⟩)

private theorem h12043 (s : Reads G) : Core.Red G.1 G.2 e9659 e9687 :=
  baseFull (.red_app e1971 e5698 e9658 (h1765 s) ⟨by decide, by decide⟩)

private theorem h12044 (s : Reads G) : Core.Red G.1 G.2 e9660 e9688 :=
  baseFull (.red_app e9659 e9687 e8690 (h12043 s) ⟨by decide, by decide⟩)

private theorem h12045 (s : Reads G) : Core.Red G.1 G.2 e9672 e9689 :=
  baseFull (.red_app e9660 e9688 e9671 (h12044 s) ⟨by decide, by decide⟩)

private theorem h12046 (s : Reads G) : Core.Red G.1 G.2 e9685 e9690 :=
  baseFull (.red_app e9672 e9689 e9684 (h12045 s) ⟨by decide, by decide⟩)

private theorem h12047 (s : Reads G) : Core.Red G.1 G.2 e9686 e9691 :=
  baseFull (.red_app e9685 e9690 e9602 (h12046 s) ⟨by decide, by decide⟩)

private theorem h12075 (s : Reads G) : Core.Red G.1 G.2 e9687 e9704 :=
  baseFull (.red_beta e5415 e5697 e9658 e9704 (by exact plugCorrect [e9658] rfl e5697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12076 (s : Reads G) : Core.Red G.1 G.2 e9688 e9705 :=
  baseFull (.red_app e9687 e9704 e8690 (h12075 s) ⟨by decide, by decide⟩)

private theorem h12083 (s : Reads G) : Core.Red G.1 G.2 e9705 e9708 :=
  baseFull (.red_beta e1 e9703 e8690 e9708 (by exact plugCorrect [e8690] rfl e9703 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12084 (s : Reads G) : Core.Red G.1 G.2 e9688 e9708 :=
  baseFull (.red_trans e9688 e9705 e9708 (h12076 s) (h12083 s) ⟨by decide, by decide⟩)

private theorem h12085 (s : Reads G) : Core.Red G.1 G.2 e9689 e9709 :=
  baseFull (.red_app e9688 e9708 e9671 (h12084 s) ⟨by decide, by decide⟩)

private theorem h12096 (s : Reads G) : Core.Red G.1 G.2 e9709 e9713 :=
  baseFull (.red_beta e9692 e9707 e9671 e9713 (by exact plugCorrect [e9671] rfl e9707 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12097 (s : Reads G) : Core.Red G.1 G.2 e9689 e9713 :=
  baseFull (.red_trans e9689 e9709 e9713 (h12085 s) (h12096 s) ⟨by decide, by decide⟩)

private theorem h12098 (s : Reads G) : Core.Red G.1 G.2 e9690 e9714 :=
  baseFull (.red_app e9689 e9713 e9684 (h12097 s) ⟨by decide, by decide⟩)

private theorem h12111 (s : Reads G) : Core.Red G.1 G.2 e9714 e9719 :=
  baseFull (.red_beta e9694 e9712 e9684 e9719 (by exact plugCorrect [e9684] rfl e9712 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12124 (s : Reads G) : Core.Red G.1 G.2 e9719 e9723 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e9658) (z := e9671) (s := e9717) (mj := e8690) (ts := []) (x := e7638) (safe := e7638) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h11861 s)

private theorem h12145 (s : Reads G) : Core.Red G.1 G.2 e9720 e9733 :=
  baseFull (.red_beta e5415 e5557 e9658 e9733 (by exact plugCorrect [e9658] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12146 (s : Reads G) : Core.Red G.1 G.2 e9721 e9734 :=
  baseFull (.red_app e9720 e9733 e9671 (h12145 s) ⟨by decide, by decide⟩)

private theorem h12160 (s : Reads G) : Core.Red G.1 G.2 e9734 e9739 :=
  baseFull (.red_beta e9692 e9732 e9671 e9739 (by exact plugCorrect [e9671] rfl e9732 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12161 (s : Reads G) : Core.Red G.1 G.2 e9721 e9739 :=
  baseFull (.red_trans e9721 e9734 e9739 (h12146 s) (h12160 s) ⟨by decide, by decide⟩)

private theorem h12162 (s : Reads G) : Core.Red G.1 G.2 e9722 e9740 :=
  baseFull (.red_app e9721 e9739 e9717 (h12161 s) ⟨by decide, by decide⟩)

private theorem h12173 (s : Reads G) : Core.Red G.1 G.2 e9740 e9744 :=
  baseFull (.red_beta e9726 e9738 e9717 e9744 (by exact plugCorrect [e9717] rfl e9738 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12174 (s : Reads G) : Core.Red G.1 G.2 e9722 e9744 :=
  baseFull (.red_trans e9722 e9740 e9744 (h12162 s) (h12173 s) ⟨by decide, by decide⟩)

private theorem h12175 (s : Reads G) : Core.Red G.1 G.2 e9723 e9745 :=
  baseFull (.red_app e9722 e9744 e7638 (h12174 s) ⟨by decide, by decide⟩)

private theorem h12181 (s : Reads G) : Core.Red G.1 G.2 e9745 e9748 :=
  baseFull (.red_beta e1 e9743 e7638 e9748 (by exact plugCorrect [e7638] rfl e9743 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12187 (s : Reads G) : Core.Red G.1 G.2 e9746 e9751 :=
  baseFull (.red_beta e1 e9716 e7638 e9751 (by exact plugCorrect [e7638] rfl e9716 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12188 (s : Reads G) : Core.Red G.1 G.2 e9748 e9752 :=
  baseFull (.red_app e9746 e9751 e9747 (h12187 s) ⟨by decide, by decide⟩)

private theorem h12190 (s : Reads G) : Core.Red G.1 G.2 e9752 e9750 :=
  baseFull (.red_beta e9749 e9750 e9747 e9750 (by exact plugCorrect [e9747] rfl e9750 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12207 (s : Reads G) : Core.Red G.1 G.2 e9750 e9763 :=
  baseFull (.red_beta e1 e9683 e7638 e9763 (by exact plugCorrect [e7638] rfl e9683 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12208 (s : Reads G) : Core.Red G.1 G.2 e9752 e9763 :=
  baseFull (.red_trans e9752 e9750 e9763 (h12190 s) (h12207 s) ⟨by decide, by decide⟩)

private theorem h12209 (s : Reads G) : Core.Red G.1 G.2 e9748 e9763 :=
  baseFull (.red_trans e9748 e9752 e9763 (h12188 s) (h12208 s) ⟨by decide, by decide⟩)

private theorem h12210 (s : Reads G) : Core.Red G.1 G.2 e9745 e9763 :=
  baseFull (.red_trans e9745 e9748 e9763 (h12181 s) (h12209 s) ⟨by decide, by decide⟩)

private theorem h12211 (s : Reads G) : Core.Red G.1 G.2 e9723 e9763 :=
  baseFull (.red_trans e9723 e9745 e9763 (h12175 s) (h12210 s) ⟨by decide, by decide⟩)

private theorem h12212 (s : Reads G) : Core.Red G.1 G.2 e9719 e9763 :=
  baseFull (.red_trans e9719 e9723 e9763 (h12124 s) (h12211 s) ⟨by decide, by decide⟩)

private theorem h12213 (s : Reads G) : Core.Red G.1 G.2 e9714 e9763 :=
  baseFull (.red_trans e9714 e9719 e9763 (h12111 s) (h12212 s) ⟨by decide, by decide⟩)

private theorem h12214 (s : Reads G) : Core.Red G.1 G.2 e9690 e9763 :=
  baseFull (.red_trans e9690 e9714 e9763 (h12098 s) (h12213 s) ⟨by decide, by decide⟩)

private theorem h12215 (s : Reads G) : Core.Red G.1 G.2 e9691 e9764 :=
  baseFull (.red_app e9690 e9763 e9602 (h12214 s) ⟨by decide, by decide⟩)

private theorem h12216 (s : Reads G) : Core.Red G.1 G.2 e9756 e9765 :=
  baseFull (.red_app e1971 e5698 e9755 (h1765 s) ⟨by decide, by decide⟩)

private theorem h12217 (s : Reads G) : Core.Red G.1 G.2 e9757 e9766 :=
  baseFull (.red_app e9756 e9765 e339 (h12216 s) ⟨by decide, by decide⟩)

private theorem h12218 (s : Reads G) : Core.Red G.1 G.2 e9759 e9767 :=
  baseFull (.red_app e9757 e9766 e9758 (h12217 s) ⟨by decide, by decide⟩)

private theorem h12219 (s : Reads G) : Core.Red G.1 G.2 e9763 e9768 :=
  baseFull (.red_app e9759 e9767 e9762 (h12218 s) ⟨by decide, by decide⟩)

private theorem h12220 (s : Reads G) : Core.Red G.1 G.2 e9764 e9769 :=
  baseFull (.red_app e9763 e9768 e9602 (h12219 s) ⟨by decide, by decide⟩)

private theorem h12248 (s : Reads G) : Core.Red G.1 G.2 e9765 e9782 :=
  baseFull (.red_beta e5415 e5697 e9755 e9782 (by exact plugCorrect [e9755] rfl e5697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12249 (s : Reads G) : Core.Red G.1 G.2 e9766 e9783 :=
  baseFull (.red_app e9765 e9782 e339 (h12248 s) ⟨by decide, by decide⟩)

private theorem h12256 (s : Reads G) : Core.Red G.1 G.2 e9783 e9786 :=
  baseFull (.red_beta e1 e9781 e339 e9786 (by exact plugCorrect [e339] rfl e9781 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12257 (s : Reads G) : Core.Red G.1 G.2 e9766 e9786 :=
  baseFull (.red_trans e9766 e9783 e9786 (h12249 s) (h12256 s) ⟨by decide, by decide⟩)

private theorem h12258 (s : Reads G) : Core.Red G.1 G.2 e9767 e9787 :=
  baseFull (.red_app e9766 e9786 e9758 (h12257 s) ⟨by decide, by decide⟩)

private theorem h12269 (s : Reads G) : Core.Red G.1 G.2 e9787 e9791 :=
  baseFull (.red_beta e9770 e9785 e9758 e9791 (by exact plugCorrect [e9758] rfl e9785 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12270 (s : Reads G) : Core.Red G.1 G.2 e9767 e9791 :=
  baseFull (.red_trans e9767 e9787 e9791 (h12258 s) (h12269 s) ⟨by decide, by decide⟩)

private theorem h12271 (s : Reads G) : Core.Red G.1 G.2 e9768 e9792 :=
  baseFull (.red_app e9767 e9791 e9762 (h12270 s) ⟨by decide, by decide⟩)

private theorem h12284 (s : Reads G) : Core.Red G.1 G.2 e9792 e9797 :=
  baseFull (.red_beta e9772 e9790 e9762 e9797 (by exact plugCorrect [e9762] rfl e9790 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12295 (s : Reads G) : Core.Red G.1 G.2 e9797 e9800 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e9755) (z := e9758) (s := e9795) (mj := e339) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h12310 (s : Reads G) : Core.Red G.1 G.2 e9798 e9805 :=
  baseFull (.red_beta e5415 e5777 e9755 e9805 (by exact plugCorrect [e9755] rfl e5777 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12311 (s : Reads G) : Core.Red G.1 G.2 e9799 e9806 :=
  baseFull (.red_app e9798 e9805 e9758 (h12310 s) ⟨by decide, by decide⟩)

private theorem h12314 (s : Reads G) : Core.Red G.1 G.2 e9806 e9807 :=
  baseFull (.red_beta e9770 e9804 e9758 e9807 (by exact plugCorrect [e9758] rfl e9804 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12315 (s : Reads G) : Core.Red G.1 G.2 e9799 e9807 :=
  baseFull (.red_trans e9799 e9806 e9807 (h12311 s) (h12314 s) ⟨by decide, by decide⟩)

private theorem h12316 (s : Reads G) : Core.Red G.1 G.2 e9800 e9808 :=
  baseFull (.red_app e9799 e9807 e9795 (h12315 s) ⟨by decide, by decide⟩)

private theorem h12318 (s : Reads G) : Core.Red G.1 G.2 e9808 e9758 :=
  baseFull (.red_beta e9803 e9758 e9795 e9758 (by exact plugCorrect [e9795] rfl e9758 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12322 (s : Reads G) : Core.Red G.1 G.2 e9758 e9809 :=
  baseFull (.red_beta e1 e642 e7638 e9809 (by exact plugCorrect [e7638] rfl e642 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12323 (s : Reads G) : Core.Red G.1 G.2 e9808 e9809 :=
  baseFull (.red_trans e9808 e9758 e9809 (h12318 s) (h12322 s) ⟨by decide, by decide⟩)

private theorem h12324 (s : Reads G) : Core.Red G.1 G.2 e9800 e9809 :=
  baseFull (.red_trans e9800 e9808 e9809 (h12316 s) (h12323 s) ⟨by decide, by decide⟩)

private theorem h12325 (s : Reads G) : Core.Red G.1 G.2 e9797 e9809 :=
  baseFull (.red_trans e9797 e9800 e9809 (h12295 s) (h12324 s) ⟨by decide, by decide⟩)

private theorem h12326 (s : Reads G) : Core.Red G.1 G.2 e9792 e9809 :=
  baseFull (.red_trans e9792 e9797 e9809 (h12284 s) (h12325 s) ⟨by decide, by decide⟩)

private theorem h12327 (s : Reads G) : Core.Red G.1 G.2 e9768 e9809 :=
  baseFull (.red_trans e9768 e9792 e9809 (h12271 s) (h12326 s) ⟨by decide, by decide⟩)

private theorem h12328 (s : Reads G) : Core.Red G.1 G.2 e9769 e9810 :=
  baseFull (.red_app e9768 e9809 e9602 (h12327 s) ⟨by decide, by decide⟩)

private theorem h12330 (s : Reads G) : Core.Red G.1 G.2 e9810 e641 :=
  baseFull (.red_beta e9624 e641 e9602 e641 (by exact plugCorrect [e9602] rfl e641 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12331 (s : Reads G) : Core.Red G.1 G.2 e9769 e641 :=
  baseFull (.red_trans e9769 e9810 e641 (h12328 s) (h12330 s) ⟨by decide, by decide⟩)

private theorem h12334 (s : Reads G) : Core.DefEq G.1 G.2 e9769 e641 true :=
  baseFull (.defeq_red e9769 e641 e641 true true false (h12331 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 16 [] []) s.elim49 s.plain49) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12335 (s : Reads G) : Core.DefEq G.1 G.2 e9764 e641 true :=
  baseFull (.defeq_red e9764 e9769 e641 true true true (h12220 s) (fun _ => h12334 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12336 (s : Reads G) : Core.DefEq G.1 G.2 e9691 e641 true :=
  baseFull (.defeq_red e9691 e9764 e641 true true true (h12215 s) (fun _ => h12335 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12337 (s : Reads G) : Core.DefEq G.1 G.2 e9686 e641 true :=
  baseFull (.defeq_red e9686 e9691 e641 true true true (h12047 s) (fun _ => h12336 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12338 (s : Reads G) : Core.DefEq G.1 G.2 e9647 e641 true :=
  baseFull (.defeq_red e9647 e9686 e641 true true true (h12042 s) (fun _ => h12337 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12339 (s : Reads G) : Core.DefEq G.1 G.2 e9641 e641 true :=
  baseFull (.defeq_red e9641 e9647 e641 true true true (h11966 s) (fun _ => h12338 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12340 (s : Reads G) : Core.DefEq G.1 G.2 e9623 e641 true :=
  baseFull (.defeq_red e9623 e9641 e641 true true true (h11960 s) (fun _ => h12339 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12341 (s : Reads G) : Core.DefEq G.1 G.2 e9620 e641 true :=
  baseFull (.defeq_red e9620 e9623 e641 true true true (h11921 s) (fun _ => h12340 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12342 (s : Reads G) : Core.DefEq G.1 G.2 e9591 e641 true :=
  baseFull (.defeq_red e9591 e9620 e641 true true true (h11918 s) (fun _ => h12341 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12343 (s : Reads G) : Core.DefEq G.1 G.2 e9582 e641 true :=
  baseFull (.defeq_red e9582 e9591 e641 true true true (h11839 s) (fun _ => h12342 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12344 (s : Reads G) : Core.DefEq G.1 G.2 e9579 e641 true :=
  baseFull (.defeq_red e9579 e9582 e641 true true true (h11823 s) (fun _ => h12343 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12345 (s : Reads G) : Core.DefEq G.1 G.2 e9573 e641 true :=
  baseFull (.defeq_red e9573 e9579 e641 true true true (h11820 s) (fun _ => h12344 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12346 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e641 2 :=
  baseFull (.normal_shape e641 2 (.inr rfl) (NatAddGo.shapeConst (IotaWitness.spine 16 [] []) s.elim49 s.plain49))

private theorem h12347 (s : Reads G) : Core.DefEq G.1 G.2 e9375 e641 false :=
  baseFull (.defeq_delta_nat 21 0 e659 e580 e9375 e641 e641 e641 [e8690,e339] false false (by rw [s.class45]; decide) (by rw [s.class45]; decide) s.v45 s.c45 (by lv) rfl (by decide) (fun _ => relax (h12345 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class49, s.class45, s.class43, s.class76, s.class7,Expr.fvb]) (fun _ => h12346 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h12353 (s : Reads G) : Core.DefEq G.1 G.2 e9395 e9567 false :=
  baseFull (.defeq_app e1401 e9375 e1401 e641 false false (fun h => (h rfl).elim) (fun _ => h12347 s) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e636,e9375]) s.elim43 s.plain43) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e636,e641]) s.elim43 s.plain43) ⟨by decide,by decide,.inl rfl⟩)

private theorem h12355 (s : Reads G) : Core.Check G.1 G.2 e9537 e9570 :=
  baseFull (.check_app_open e1553 e9536 e9571 e9567 e9570 e9395 e9570 (h11803 s) (.inl rfl) (h11804 s) (fun _ => h12353 s) trivial (by exact plugCorrect [e9536] rfl e9570 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12357 (s : Reads G) : Core.Red G.1 G.2 e1550 e1549 :=
  baseFull (.red_delta 952 0 0 [] e1549 e1527 e1549 rfl s.plain79 s.elim79 s.v79 s.c79 (by lv) ⟨by decide, by decide⟩)

private theorem h12358 (s : Reads G) : Core.Red G.1 G.2 e9561 e9811 :=
  baseFull (.red_app e1550 e1549 e636 (h12357 s) ⟨by decide, by decide⟩)

private theorem h12365 (s : Reads G) : Core.Red G.1 G.2 e9811 e9814 :=
  baseFull (.red_beta e577 e1548 e636 e9814 (by exact plugCorrect [e636] rfl e1548 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12379 (s : Reads G) : Core.Red G.1 G.2 e1543 e9823 :=
  baseFull (.red_delta 157 1 0 [(Level.succ Level.zero)] e1542 e1533 e9823 rfl s.plain80 s.elim80 s.v80 s.c80 (by lv) ⟨by decide, by decide⟩)

private theorem h12380 (s : Reads G) : Core.Red G.1 G.2 e1545 e9824 :=
  baseFull (.red_app e1543 e9823 e1544 (h12379 s) ⟨by decide, by decide⟩)

private theorem h12381 (s : Reads G) : Core.Red G.1 G.2 e9812 e9825 :=
  baseFull (.red_app e1545 e9824 e636 (h12380 s) ⟨by decide, by decide⟩)

private theorem h12382 (s : Reads G) : Core.Red G.1 G.2 e9813 e9826 :=
  baseFull (.red_app e9812 e9825 e683 (h12381 s) ⟨by decide, by decide⟩)

private theorem h12383 (s : Reads G) : Core.Red G.1 G.2 e9814 e9827 :=
  baseFull (.red_app e9813 e9826 e539 (h12382 s) ⟨by decide, by decide⟩)

private theorem h12404 (s : Reads G) : Core.Red G.1 G.2 e9824 e9836 :=
  baseFull (.red_beta e9815 e9822 e1544 e9836 (by exact plugCorrect [e1544] rfl e9822 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12405 (s : Reads G) : Core.Red G.1 G.2 e9825 e9837 :=
  baseFull (.red_app e9824 e9836 e636 (h12404 s) ⟨by decide, by decide⟩)

private theorem h12412 (s : Reads G) : Core.Red G.1 G.2 e9837 e9840 :=
  baseFull (.red_beta e577 e9835 e636 e9840 (by exact plugCorrect [e636] rfl e9835 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12413 (s : Reads G) : Core.Red G.1 G.2 e9825 e9840 :=
  baseFull (.red_trans e9825 e9837 e9840 (h12405 s) (h12412 s) ⟨by decide, by decide⟩)

private theorem h12414 (s : Reads G) : Core.Red G.1 G.2 e9826 e9841 :=
  baseFull (.red_app e9825 e9840 e683 (h12413 s) ⟨by decide, by decide⟩)

private theorem h12422 (s : Reads G) : Core.Red G.1 G.2 e9841 e9845 :=
  baseFull (.red_beta e9828 e9839 e683 e9845 (by exact plugCorrect [e683] rfl e9839 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12423 (s : Reads G) : Core.Red G.1 G.2 e9826 e9845 :=
  baseFull (.red_trans e9826 e9841 e9845 (h12414 s) (h12422 s) ⟨by decide, by decide⟩)

private theorem h12424 (s : Reads G) : Core.Red G.1 G.2 e9827 e9846 :=
  baseFull (.red_app e9826 e9845 e539 (h12423 s) ⟨by decide, by decide⟩)

private theorem h12429 (s : Reads G) : Core.Red G.1 G.2 e9846 e9848 :=
  baseFull (.red_beta e9829 e9844 e539 e9848 (by exact plugCorrect [e539] rfl e9844 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12450 (s : Reads G) : Core.Red G.1 G.2 e9848 e9855 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) true (f := e1544) (l := e683) (r := e539) (major := e636) (.inl rfl) rfl rfl rfl rfl

private theorem h12459 (s : Reads G) : Core.Red G.1 G.2 e9853 e9857 :=
  baseFull (.red_beta e9815 e9850 e1544 e9857 (by exact plugCorrect [e1544] rfl e9850 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12460 (s : Reads G) : Core.Red G.1 G.2 e9854 e9858 :=
  baseFull (.red_app e9853 e9857 e683 (h12459 s) ⟨by decide, by decide⟩)

private theorem h12462 (s : Reads G) : Core.Red G.1 G.2 e9858 e9856 :=
  baseFull (.red_beta e9828 e9856 e683 e9856 (by exact plugCorrect [e683] rfl e9856 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12463 (s : Reads G) : Core.Red G.1 G.2 e9854 e9856 :=
  baseFull (.red_trans e9854 e9858 e9856 (h12460 s) (h12462 s) ⟨by decide, by decide⟩)

private theorem h12464 (s : Reads G) : Core.Red G.1 G.2 e9855 e9859 :=
  baseFull (.red_app e9854 e9856 e539 (h12463 s) ⟨by decide, by decide⟩)

private theorem h12465 (s : Reads G) : Core.Red G.1 G.2 e9859 e539 :=
  baseFull (.red_beta e9829 e5 e539 e539 (by exact plugCorrect [e539] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12466 (s : Reads G) : Core.Red G.1 G.2 e9855 e539 :=
  baseFull (.red_trans e9855 e9859 e539 (h12464 s) (h12465 s) ⟨by decide, by decide⟩)

private theorem h12467 (s : Reads G) : Core.Red G.1 G.2 e9848 e539 :=
  baseFull (.red_trans e9848 e9855 e539 (h12450 s) (h12466 s) ⟨by decide, by decide⟩)

private theorem h12468 (s : Reads G) : Core.Red G.1 G.2 e9846 e539 :=
  baseFull (.red_trans e9846 e9848 e539 (h12429 s) (h12467 s) ⟨by decide, by decide⟩)

private theorem h12469 (s : Reads G) : Core.Red G.1 G.2 e9827 e539 :=
  baseFull (.red_trans e9827 e9846 e539 (h12424 s) (h12468 s) ⟨by decide, by decide⟩)

private theorem h12470 (s : Reads G) : Core.Red G.1 G.2 e9814 e539 :=
  baseFull (.red_trans e9814 e9827 e539 (h12383 s) (h12469 s) ⟨by decide, by decide⟩)

private theorem h12471 (s : Reads G) : Core.Red G.1 G.2 e9811 e539 :=
  baseFull (.red_trans e9811 e9814 e539 (h12365 s) (h12470 s) ⟨by decide, by decide⟩)

private theorem h12472 (s : Reads G) : Core.Red G.1 G.2 e9561 e539 :=
  baseFull (.red_trans e9561 e9811 e539 (h12358 s) (h12471 s) ⟨by decide, by decide⟩)

private theorem h12473 (s : Reads G) : Core.Red G.1 G.2 e9568 e9860 :=
  baseFull (.red_app e1550 e1549 e641 (h12357 s) ⟨by decide, by decide⟩)

private theorem h12480 (s : Reads G) : Core.Red G.1 G.2 e9860 e9863 :=
  baseFull (.red_beta e577 e1548 e641 e9863 (by exact plugCorrect [e641] rfl e1548 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12481 (s : Reads G) : Core.Red G.1 G.2 e9861 e9864 :=
  baseFull (.red_app e1545 e9824 e641 (h12380 s) ⟨by decide, by decide⟩)

private theorem h12482 (s : Reads G) : Core.Red G.1 G.2 e9862 e9865 :=
  baseFull (.red_app e9861 e9864 e683 (h12481 s) ⟨by decide, by decide⟩)

private theorem h12483 (s : Reads G) : Core.Red G.1 G.2 e9863 e9866 :=
  baseFull (.red_app e9862 e9865 e539 (h12482 s) ⟨by decide, by decide⟩)

private theorem h12484 (s : Reads G) : Core.Red G.1 G.2 e9864 e9867 :=
  baseFull (.red_app e9824 e9836 e641 (h12404 s) ⟨by decide, by decide⟩)

private theorem h12492 (s : Reads G) : Core.Red G.1 G.2 e9867 e9870 :=
  baseFull (.red_beta e577 e9835 e641 e9870 (by exact plugCorrect [e641] rfl e9835 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12493 (s : Reads G) : Core.Red G.1 G.2 e9864 e9870 :=
  baseFull (.red_trans e9864 e9867 e9870 (h12484 s) (h12492 s) ⟨by decide, by decide⟩)

private theorem h12494 (s : Reads G) : Core.Red G.1 G.2 e9865 e9871 :=
  baseFull (.red_app e9864 e9870 e683 (h12493 s) ⟨by decide, by decide⟩)

private theorem h12498 (s : Reads G) : Core.Red G.1 G.2 e9871 e9873 :=
  baseFull (.red_beta e9828 e9869 e683 e9873 (by exact plugCorrect [e683] rfl e9869 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12499 (s : Reads G) : Core.Red G.1 G.2 e9865 e9873 :=
  baseFull (.red_trans e9865 e9871 e9873 (h12494 s) (h12498 s) ⟨by decide, by decide⟩)

private theorem h12500 (s : Reads G) : Core.Red G.1 G.2 e9866 e9874 :=
  baseFull (.red_app e9865 e9873 e539 (h12499 s) ⟨by decide, by decide⟩)

private theorem h12503 (s : Reads G) : Core.Red G.1 G.2 e9874 e9875 :=
  baseFull (.red_beta e9829 e9872 e539 e9875 (by exact plugCorrect [e539] rfl e9872 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12514 (s : Reads G) : Core.Red G.1 G.2 e9875 e9882 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) false (f := e1544) (l := e683) (r := e539) (major := e641) (.inl rfl) rfl rfl rfl rfl

private theorem h12518 (s : Reads G) : Core.Red G.1 G.2 e9880 e9884 :=
  baseFull (.red_beta e9815 e9877 e1544 e9884 (by exact plugCorrect [e1544] rfl e9877 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12519 (s : Reads G) : Core.Red G.1 G.2 e9881 e9885 :=
  baseFull (.red_app e9880 e9884 e683 (h12518 s) ⟨by decide, by decide⟩)

private theorem h12521 (s : Reads G) : Core.Red G.1 G.2 e9885 e9886 :=
  baseFull (.red_beta e9828 e9883 e683 e9886 (by exact plugCorrect [e683] rfl e9883 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12522 (s : Reads G) : Core.Red G.1 G.2 e9881 e9886 :=
  baseFull (.red_trans e9881 e9885 e9886 (h12519 s) (h12521 s) ⟨by decide, by decide⟩)

private theorem h12523 (s : Reads G) : Core.Red G.1 G.2 e9882 e9887 :=
  baseFull (.red_app e9881 e9886 e539 (h12522 s) ⟨by decide, by decide⟩)

private theorem h12525 (s : Reads G) : Core.Red G.1 G.2 e9887 e683 :=
  baseFull (.red_beta e9829 e683 e539 e683 (by exact plugCorrect [e539] rfl e683 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12526 (s : Reads G) : Core.Red G.1 G.2 e9882 e683 :=
  baseFull (.red_trans e9882 e9887 e683 (h12523 s) (h12525 s) ⟨by decide, by decide⟩)

private theorem h12527 (s : Reads G) : Core.Red G.1 G.2 e9875 e683 :=
  baseFull (.red_trans e9875 e9882 e683 (h12514 s) (h12526 s) ⟨by decide, by decide⟩)

private theorem h12528 (s : Reads G) : Core.Red G.1 G.2 e9874 e683 :=
  baseFull (.red_trans e9874 e9875 e683 (h12503 s) (h12527 s) ⟨by decide, by decide⟩)

private theorem h12529 (s : Reads G) : Core.Red G.1 G.2 e9866 e683 :=
  baseFull (.red_trans e9866 e9874 e683 (h12500 s) (h12528 s) ⟨by decide, by decide⟩)

private theorem h12530 (s : Reads G) : Core.Red G.1 G.2 e9863 e683 :=
  baseFull (.red_trans e9863 e9866 e683 (h12483 s) (h12529 s) ⟨by decide, by decide⟩)

private theorem h12531 (s : Reads G) : Core.Red G.1 G.2 e9860 e683 :=
  baseFull (.red_trans e9860 e9863 e683 (h12480 s) (h12530 s) ⟨by decide, by decide⟩)

private theorem h12532 (s : Reads G) : Core.Red G.1 G.2 e9568 e683 :=
  baseFull (.red_trans e9568 e9860 e683 (h12473 s) (h12531 s) ⟨by decide, by decide⟩)

private theorem h12533 (s : Reads G) : Core.Red G.1 G.2 e9569 e641 :=
  baseFull (.red_nat_beq_greater 26 0 e580 e9561 e9568 e539 e683 (⟨[1],by decide⟩ : Core.Primitive.Literal) (⟨[],by decide⟩ : Core.Primitive.Literal) s.class76 s.c76 ⟨true,false⟩ ⟨true,false⟩ (by intro fromLit h; cases fromLit <;> first | exact h12472 s | cases h) (by intro fromLit h; cases fromLit <;> first | rfl | cases h) (by intro fromLit h; cases fromLit <;> first | exact h12532 s | cases h) (by intro fromLit h; cases fromLit <;> first | rfl | cases h) 16 0 BoolWitness.choice s.boolAddrFalse s.boolFalse (⟨[1],by decide⟩ : Core.Primitive.Literal) (by decide) (by unfold Core.Primitive.Sum; first | exact .nat_add_nil | exact .nat_add_snoc 0 false false .nat_add_nil (by decide)) ⟨by decide, by decide⟩)

private theorem h12544 (s : Reads G) : Core.Red G.1 G.2 e9570 e9890 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) false (f := e1440) (l := e761) (r := e1443) (major := e9569) (.inr (h12533 s)) rfl rfl rfl rfl

private theorem h12555 (s : Reads G) : Core.Red G.1 G.2 e9888 e9894 :=
  baseFull (.red_beta e9815 e9877 e1440 e9894 (by exact plugCorrect [e1440] rfl e9877 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12556 (s : Reads G) : Core.Red G.1 G.2 e9889 e9895 :=
  baseFull (.red_app e9888 e9894 e761 (h12555 s) ⟨by decide, by decide⟩)

private theorem h12561 (s : Reads G) : Core.Red G.1 G.2 e9895 e9896 :=
  baseFull (.red_beta e9891 e9893 e761 e9896 (by exact plugCorrect [e761] rfl e9893 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12562 (s : Reads G) : Core.Red G.1 G.2 e9889 e9896 :=
  baseFull (.red_trans e9889 e9895 e9896 (h12556 s) (h12561 s) ⟨by decide, by decide⟩)

private theorem h12563 (s : Reads G) : Core.Red G.1 G.2 e9890 e9897 :=
  baseFull (.red_app e9889 e9896 e1443 (h12562 s) ⟨by decide, by decide⟩)

private theorem h12565 (s : Reads G) : Core.Red G.1 G.2 e9897 e761 :=
  baseFull (.red_beta e9892 e761 e1443 e761 (by exact plugCorrect [e1443] rfl e761 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12566 (s : Reads G) : Core.Red G.1 G.2 e9890 e761 :=
  baseFull (.red_trans e9890 e9897 e761 (h12563 s) (h12565 s) ⟨by decide, by decide⟩)

private theorem h12567 (s : Reads G) : Core.Red G.1 G.2 e9570 e761 :=
  baseFull (.red_trans e9570 e9890 e761 (h12544 s) (h12566 s) ⟨by decide, by decide⟩)

private theorem h12570 (s : Reads G) : Core.DefEq G.1 G.2 e9570 e761 true :=
  baseFull (.defeq_red e9570 e761 e761 true true false (h12567 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 153 [] []) s.elim55 s.plain55) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12572 (s : Reads G) : Core.Check G.1 G.2 e9538 e9463 :=
  baseFull (.check_app e9464 e9537 e9541 e761 e9463 e9570 e9463 (h11732 s) (.inl rfl) (h12355 s) (fun _ => h12570 s) (by exact plugCorrect [e9537] rfl e9463 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12574 (s : Reads G) : Core.Check G.1 G.2 e9466 e9898 :=
  baseFull (.check_lam e9395 e9465 e9538 e9463 e9463 e9 8 Level.zero (by decide) (by exact plugCorrect [e9536] rfl e9465 0 (by decide)) (h11705 s) (.inl rfl) (h12572 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12589 (s : Reads G) : Core.Red G.1 G.2 e9523 e9902 :=
  baseFull (.red_beta e577 e9456 e9375 e9902 (by exact plugCorrect [e9375] rfl e9456 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12590 (s : Reads G) : Core.Red G.1 G.2 e9524 e9903 :=
  baseFull (.red_app e9523 e9902 e9399 (h12589 s) ⟨by decide, by decide⟩)

private theorem h12599 (s : Reads G) : Core.Red G.1 G.2 e9903 e9898 :=
  baseFull (.red_beta e9397 e9901 e9399 e9898 (by exact plugCorrect [e9399] rfl e9901 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12600 (s : Reads G) : Core.Red G.1 G.2 e9524 e9898 :=
  baseFull (.red_trans e9524 e9903 e9898 (h12590 s) (h12599 s) ⟨by decide, by decide⟩)

private theorem h12603 (s : Reads G) : Core.DefEq G.1 G.2 e9524 e9898 true :=
  baseFull (.defeq_red e9524 e9898 e9898 true true false (h12600 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e9898 [] (Spine.spine_head e9898 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12604 (s : Reads G) : Core.DefEq G.1 G.2 e9898 e9524 true :=
  baseFull (.defeq_symm e9898 e9524 true true (h12603 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12606 (s : Reads G) : Core.Check G.1 G.2 e9467 e9534 :=
  baseFull (.check_app e9460 e9466 e9535 e9524 e9534 e9898 e9534 (h11703 s) (.inl rfl) (h12574 s) (fun _ => h12604 s) (by exact plugCorrect [e9466] rfl e9534 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12618 (s : Reads G) : Core.Red G.1 G.2 e9530 e9909 :=
  baseFull (.red_beta e577 e9456 e636 e9909 (by exact plugCorrect [e636] rfl e9456 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12619 (s : Reads G) : Core.Red G.1 G.2 e9534 e9910 :=
  baseFull (.red_app e9530 e9909 e9448 (h12618 s) ⟨by decide, by decide⟩)

private theorem h12625 (s : Reads G) : Core.Red G.1 G.2 e9910 e9913 :=
  baseFull (.red_beta e9377 e9908 e9448 e9913 (by exact plugCorrect [e9448] rfl e9908 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12626 (s : Reads G) : Core.Red G.1 G.2 e9534 e9913 :=
  baseFull (.red_trans e9534 e9910 e9913 (h12619 s) (h12625 s) ⟨by decide, by decide⟩)

private theorem h12630 (s : Reads G) : Core.Check G.1 G.2 e1558 e9904 :=
  baseFull (.check_app e1425 e636 e8927 e577 e8926 e577 e9904 (h11718 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e8926 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12632 (s : Reads G) : Core.Check G.1 G.2 e9468 e9912 :=
  baseFull (.check_app e9467 e1558 e9534 e9904 e9912 e9904 e9912 (h12606 s) (.inr (h12626 s)) (h12630 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1558] rfl e9912 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12641 (s : Reads G) : Core.Check G.1 G.2 e9407 e9917 :=
  baseFull (.check_app e1259 e9377 e8817 e9 e8816 e9 e9917 (h9480 s) (.inl rfl) (h11463 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9377] rfl e8816 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12647 (s : Reads G) : Core.Check G.1 G.2 e9469 e9911 :=
  baseFull (.check_app e9407 e9448 e9917 e9377 e9916 e9377 e9911 (h12641 s) (.inl rfl) (h11522 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9448] rfl e9916 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12649 (s : Reads G) : Core.Check G.1 G.2 e9470 e761 :=
  baseFull (.check_app e9468 e9469 e9912 e9911 e761 e9911 e761 (h12632 s) (.inl rfl) (h12647 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9469] rfl e761 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12651 (s : Reads G) : Core.Check G.1 G.2 e9471 e9449 :=
  baseFull (.check_app e9450 e9470 e9474 e761 e9449 e761 e9449 (h11529 s) (.inl rfl) (h12649 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9470] rfl e9449 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12655 (s : Reads G) : Core.Check G.1 G.2 e9411 e9918 :=
  baseFull (.check_lam e9377 e9410 e9471 e9449 e9379 e9 7 Level.zero (by decide) (by exact plugCorrect [e9448] rfl e9410 0 (by decide)) (h11463 s) (.inl rfl) (h12651 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12660 (s : Reads G) : Core.Red G.1 G.2 e9438 e9918 :=
  baseFull (.red_beta e1 e9371 e339 e9918 (by exact plugCorrect [e339] rfl e9371 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12663 (s : Reads G) : Core.DefEq G.1 G.2 e9438 e9918 true :=
  baseFull (.defeq_red e9438 e9918 e9918 true true false (h12660 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e9918 [] (Spine.spine_head e9918 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12664 (s : Reads G) : Core.DefEq G.1 G.2 e9918 e9438 true :=
  baseFull (.defeq_symm e9918 e9438 true true (h12663 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12666 (s : Reads G) : Core.Check G.1 G.2 e9412 e9446 :=
  baseFull (.check_app e9374 e9411 e9447 e9438 e9446 e9918 e9446 (h11458 s) (.inl rfl) (h12655 s) (fun _ => h12664 s) (by exact plugCorrect [e9411] rfl e9446 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12677 (s : Reads G) : Core.Check G.1 G.2 e9919 e1 :=
  baseFull (.check_app e37 e9426 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h11405 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9426] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12679 (s : Reads G) : Core.Check G.1 G.2 e9920 e577 :=
  baseFull (.check_app e9361 e9919 e579 e1 e577 e1 e577 (h11382 s) (.inl rfl) (h12677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9919] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12681 (s : Reads G) : Core.Check G.1 G.2 e9921 e1808 :=
  baseFull (.check_app e578 e9920 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h12679 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9920] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12682 (s : Reads G) : Core.Check G.1 G.2 e9922 e9 :=
  baseFull (.check_app e9921 e636 e1808 e577 e9 e577 e9 (h12681 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12687 (s : Reads G) : Core.Check G.1 G.2 e9306 e9154 :=
  baseFull (.check_fvar 5 e9154 ⟨by decide, by decide⟩)

private theorem h12697 (s : Reads G) : Core.Check G.1 G.2 e9416 e9931 :=
  baseFull (.check_app e9306 e7638 e9154 e1 e9153 e1 e9931 (h12687 s) (.inl rfl) (h6492 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7638] rfl e9153 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12703 (s : Reads G) : Core.Check G.1 G.2 e9923 e9934 :=
  baseFull (.check_app e9416 e9426 e9931 e1 e9930 e1 e9934 (h12697 s) (.inl rfl) (h11405 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9426] rfl e9930 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12704 (s : Reads G) : Core.Check G.1 G.2 e9926 e9922 :=
  baseFull (.check_fvar 8 e9922 ⟨by decide, by decide⟩)

private theorem h12707 (s : Reads G) : Core.Check G.1 G.2 e9927 e9935 :=
  baseFull (.check_app e9923 e9926 e9934 e9922 e9933 e9922 e9935 (h12703 s) (.inl rfl) (h12704 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9926] rfl e9933 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12711 (s : Reads G) : Core.Check G.1 G.2 e9925 e9934 :=
  baseFull (.check_lam e9922 e9924 e9927 e9935 e9933 e9 8 Level.zero (by decide) (by exact plugCorrect [e9926] rfl e9924 0 (by decide)) (h12682 s) (.inl rfl) (h12707 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12729 (s : Reads G) : Core.Check G.1 G.2 e9420 e9931 :=
  baseFull (.check_lam e1 e9419 e9925 e9934 e9930 e0 7 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e9426] rfl e9419 0 (by decide)) (h1 s) (.inl rfl) (h12711 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12746 (s : Reads G) : Core.Red G.1 G.2 e9936 e9934 :=
  baseFull (.red_beta e1 e9371 e9919 e9934 (by exact plugCorrect [e9919] rfl e9371 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12749 (s : Reads G) : Core.DefEq G.1 G.2 e9936 e9934 true :=
  baseFull (.defeq_red e9936 e9934 e9934 true true false (h12746 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e9934 [] (Spine.spine_head e9934 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12750 (s : Reads G) : Core.DefEq G.1 G.2 e9934 e9936 true :=
  baseFull (.defeq_symm e9934 e9936 true true (h12749 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12751 (s : Reads G) : Core.DefEq G.1 G.2 e9931 e9440 true :=
  baseFull (.defeq_pi e1 e1 e9930 e9439 e9934 e9936 7 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e9426] rfl e9930 0 (by decide)) (by exact plugCorrect [e9426] rfl e9439 0 (by decide)) (fun _ => h12750 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h12753 (s : Reads G) : Core.Check G.1 G.2 e9421 e9445 :=
  baseFull (.check_app e9412 e9420 e9446 e9440 e9445 e9931 e9445 (h12666 s) (.inl rfl) (h12729 s) (fun _ => h12751 s) (by exact plugCorrect [e9420] rfl e9445 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12762 (s : Reads G) : Core.Red G.1 G.2 e9445 e9939 :=
  baseFull (.red_beta e1 e9371 e5965 e9939 (by exact plugCorrect [e5965] rfl e9371 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12763 (s : Reads G) : Core.Check G.1 G.2 e9424 e9364 :=
  baseFull (.check_fvar 7 e9364 ⟨by decide, by decide⟩)

private theorem h12766 (s : Reads G) : Core.Check G.1 G.2 e9425 e9940 :=
  baseFull (.check_app e9421 e9424 e9445 e9364 e9938 e9364 e9940 (h12753 s) (.inr (h12762 s)) (h12763 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9424] rfl e9938 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12770 (s : Reads G) : Core.Check G.1 G.2 e9423 e9939 :=
  baseFull (.check_lam e9364 e9422 e9425 e9940 e9938 e9 7 Level.zero (by decide) (by exact plugCorrect [e9424] rfl e9422 0 (by decide)) (h11386 s) (.inl rfl) (h12766 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12789 (s : Reads G) : Core.Check G.1 G.2 e9315 e9945 :=
  baseFull (.check_lam e1 e9314 e9423 e9939 e9944 e0 6 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e7638] rfl e9314 0 (by decide)) (h1 s) (.inl rfl) (h12770 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12816 (s : Reads G) : Core.Red G.1 G.2 e9954 e9953 :=
  baseFull (.red_beta e1 e9271 e6794 e9953 (by exact plugCorrect [e6794] rfl e9271 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12819 (s : Reads G) : Core.DefEq G.1 G.2 e9954 e9953 true :=
  baseFull (.defeq_red e9954 e9953 e9953 true true false (h12816 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e9953 [] (Spine.spine_head e9953 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12820 (s : Reads G) : Core.DefEq G.1 G.2 e9953 e9954 true :=
  baseFull (.defeq_symm e9953 e9954 true true (h12819 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12821 (s : Reads G) : Core.DefEq G.1 G.2 e9945 e9336 true :=
  baseFull (.defeq_pi e1 e1 e9944 e9335 e9953 e9954 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6751] rfl e9944 0 (by decide)) (by exact plugCorrect [e6751] rfl e9335 0 (by decide)) (fun _ => h12820 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h12823 (s : Reads G) : Core.Check G.1 G.2 e9316 e9341 :=
  baseFull (.check_app e9302 e9315 e9342 e9336 e9341 e9945 e9341 (h11251 s) (.inl rfl) (h12789 s) (fun _ => h12821 s) (by exact plugCorrect [e9315] rfl e9341 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12836 (s : Reads G) : Core.Red G.1 G.2 e9341 e9956 :=
  baseFull (.red_beta e1 e9271 e4972 e9956 (by exact plugCorrect [e4972] rfl e9271 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12840 (s : Reads G) : Core.Check G.1 G.2 e9317 e9183 :=
  baseFull (.check_app e9316 e9182 e9341 e9176 e9955 e9176 e9183 (h12823 s) (.inr (h12836 s)) (h10926 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9182] rfl e9955 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12842 (s : Reads G) : Core.Check G.1 G.2 e9305 e9184 :=
  baseFull (.check_lam e9154 e9304 e9317 e9183 e9183 e9 5 Level.zero (by decide) (by exact plugCorrect [e9306] rfl e9304 0 (by decide)) (h10918 s) (.inl rfl) (h12840 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12844 (s : Reads G) : Core.Check G.1 G.2 e9298 e9185 :=
  baseFull (.check_lam e9148 e9297 e9305 e9184 e9184 e9 4 Level.zero (by decide) (by exact plugCorrect [e9197] rfl e9297 0 (by decide)) (h10851 s) (.inl rfl) (h12842 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12852 (s : Reads G) : Core.Check G.1 G.2 e9295 e9181 :=
  baseFull (.check_lam e9176 e9294 e9298 e9185 e9180 e9 3 Level.zero (by decide) (by exact plugCorrect [e9182] rfl e9294 0 (by decide)) (h10815 s) (.inl rfl) (h12844 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12867 (s : Reads G) : Core.Check G.1 G.2 e9265 e9173 :=
  baseFull (.check_lam e1 e9264 e9295 e9181 e9172 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e9264 0 (by decide)) (h1 s) (.inl rfl) (h12852 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12889 (s : Reads G) : Core.Check G.1 G.2 e9257 e9162 :=
  baseFull (.check_lam e1 e9256 e9265 e9173 e9161 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e9256 0 (by decide)) (h1 s) (.inl rfl) (h12867 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12928 (s : Reads G) : Core.Check G.1 G.2 e1586 e711 :=
  baseFull (.check_lam e682 e1585 e9257 e9162 e710 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e9143] rfl e1585 0 (by decide)) (h10741 s) (.inl rfl) (h12889 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e711
def declValue : Expr := e1586
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "ble_succ_eq_true") "match_1_1"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h10934 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h12928 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 15 => (ConLeche.Name.str .anonymous "Bool")
  | 952 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "ctorIdx")
  | 16 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "false")
  | 17 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "true")
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 953 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "casesOn")
  | 171 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "refl")
  | 153 => (ConLeche.Name.str .anonymous "False")
  | 156 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "False") "elim")
  | 173 => (ConLeche.Name.str .anonymous "HEq")
  | 174 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HEq") "refl")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 21 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble")
  | 11 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "casesOn")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 1 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | 192 => (ConLeche.Name.str .anonymous "noConfusion_of_Nat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 976).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 976)) := by decide

end VLean.TermAdmission.NatProofNatBleSuccMatch
