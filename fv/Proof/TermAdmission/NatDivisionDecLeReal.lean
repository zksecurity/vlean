/- The exported Nat.decLe._proof_1, replayed from the recorded typing and
   reduction rows. Only the reads of declarations and their admission columns
   are parameters. Each row proof below is checked by Lean. -/
import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatReflectsReduction
import Spec.ArithmeticCertificate.Data

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatRealDecLe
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
  | exact .lmax_same _
  | exact .lmax_zero_r _
  | exact .linstls_skip _ _ rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_max <;> first | rfl | decide | skip
  | apply LInstS.linsts_const <;> try rfl
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | exact .linstas_nil _
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_)

local macro "exactAbs" : tactic => `(tactic|
  exact bindCorrect _ _ _ _ (by simp [agrees, Expr.fvb]))


private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e4 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e6 : Expr := (Expr.app e4 e5)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e12 : Expr := (Expr.pi e6 e11)
private abbrev e13 : Expr := (Expr.pi e2 e12)
private abbrev e19 : Expr := (Expr.const 71 [Level.zero])
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e20 : Expr := (Expr.app e19 e1)
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e575 : Expr := (Expr.pi e256 e22)
private abbrev e577 : Expr := (Expr.const 15 [])
private abbrev e579 : Expr := (Expr.pi e1 e577)
private abbrev e580 : Expr := (Expr.pi e1 e579)
private abbrev e576 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e578 : Expr := (Expr.app e576 e577)
private abbrev e660 : Expr := (Expr.const 21 [])
private abbrev e661 : Expr := (Expr.app e660 e7)
private abbrev e662 : Expr := (Expr.app e661 e5)
private abbrev e663 : Expr := (Expr.app e578 e662)
private abbrev e636 : Expr := (Expr.const 17 [])
private abbrev e664 : Expr := (Expr.app e663 e636)
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e109 : Expr := (Expr.app e33 e8)
private abbrev e665 : Expr := (Expr.app e109 e7)
private abbrev e666 : Expr := (Expr.pi e664 e665)
private abbrev e667 : Expr := (Expr.pi e1 e666)
private abbrev e749 : Expr := (Expr.pi e1 e667)
private abbrev e760 : Expr := (Expr.pi e9 e9)
private abbrev e1432 : Expr := (Expr.pi e577 e256)
private abbrev e641 : Expr := (Expr.const 16 [])
private abbrev e1528 : Expr := (Expr.app e7 e641)
private abbrev e1529 : Expr := (Expr.app e8 e636)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e79 : Expr := (Expr.app e45 e8)
private abbrev e1530 : Expr := (Expr.pi e1529 e79)
private abbrev e1531 : Expr := (Expr.pi e1528 e1530)
private abbrev e1532 : Expr := (Expr.pi e577 e1531)
private abbrev e1533 : Expr := (Expr.pi e1432 e1532)
private abbrev e764 : Expr := (Expr.const 155 [])
private abbrev e1691 : Expr := (Expr.app e764 e664)
private abbrev e1692 : Expr := (Expr.app e764 e665)
private abbrev e1693 : Expr := (Expr.pi e1691 e1692)
private abbrev e1694 : Expr := (Expr.pi e1 e1693)
private abbrev e1695 : Expr := (Expr.pi e1 e1694)
private abbrev e1712 : Expr := (Expr.pi e577 e1432)
private abbrev e1713 : Expr := (Expr.pi e256 e1712)
private abbrev e1728 : Expr := (Expr.app e578 e7)
private abbrev e1729 : Expr := (Expr.app e1728 e5)
private abbrev e1730 : Expr := (Expr.const 951 [(Level.param 0)])
private abbrev e1731 : Expr := (Expr.app e1730 e45)
private abbrev e1732 : Expr := (Expr.app e1731 e8)
private abbrev e1733 : Expr := (Expr.app e1732 e7)
private abbrev e1734 : Expr := (Expr.pi e1729 e1733)
private abbrev e1735 : Expr := (Expr.pi e577 e1734)
private abbrev e1736 : Expr := (Expr.pi e577 e1735)
private abbrev e1737 : Expr := (Expr.pi e256 e1736)
private abbrev e1762 : Expr := (Expr.pi e577 e760)
private abbrev e1763 : Expr := (Expr.pi e9 e256)
private abbrev e1764 : Expr := (Expr.pi e577 e1763)
private abbrev e1765 : Expr := (Expr.app e45 e641)
private abbrev e1766 : Expr := (Expr.app e1765 e5)
private abbrev e1767 : Expr := (Expr.pi e9 e1766)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e1768 : Expr := (Expr.app e50 e636)
private abbrev e1769 : Expr := (Expr.app e1768 e5)
private abbrev e1770 : Expr := (Expr.pi e9 e1769)
private abbrev e449 : Expr := (Expr.app e50 e45)
private abbrev e450 : Expr := (Expr.app e449 e8)
private abbrev e1771 : Expr := (Expr.pi e1770 e450)
private abbrev e1772 : Expr := (Expr.pi e1767 e1771)
private abbrev e1773 : Expr := (Expr.pi e9 e1772)
private abbrev e1774 : Expr := (Expr.pi e577 e1773)
private abbrev e1775 : Expr := (Expr.pi e1764 e1774)
private abbrev e1808 : Expr := (Expr.pi e577 e9)
private abbrev e1809 : Expr := (Expr.app e578 e5)
private abbrev e1810 : Expr := (Expr.app e1809 e636)
private abbrev e1811 : Expr := (Expr.pi e1810 e1529)
private abbrev e1812 : Expr := (Expr.app e1728 e641)
private abbrev e1813 : Expr := (Expr.pi e1812 e1765)
private abbrev e1814 : Expr := (Expr.pi e1813 e79)
private abbrev e1815 : Expr := (Expr.pi e1811 e1814)
private abbrev e1816 : Expr := (Expr.pi e577 e1815)
private abbrev e1817 : Expr := (Expr.pi e1808 e1816)
private abbrev e355 : Expr := (Expr.sort (Level.param 1))
private abbrev e888 : Expr := (Expr.const 170 [(Level.param 1)])
private abbrev e1375 : Expr := (Expr.app e888 e8)
private abbrev e1376 : Expr := (Expr.app e1375 e7)
private abbrev e1377 : Expr := (Expr.app e1376 e5)
private abbrev e1378 : Expr := (Expr.pi e1377 e256)
private abbrev e1379 : Expr := (Expr.pi e7 e1378)
private abbrev e777 : Expr := (Expr.app e5 e7)
private abbrev e1383 : Expr := (Expr.const 171 [(Level.param 1)])
private abbrev e1838 : Expr := (Expr.app e1383 e8)
private abbrev e1839 : Expr := (Expr.app e1838 e7)
private abbrev e1840 : Expr := (Expr.app e777 e1839)
private abbrev e889 : Expr := (Expr.app e888 e50)
private abbrev e890 : Expr := (Expr.app e889 e45)
private abbrev e891 : Expr := (Expr.app e890 e5)
private abbrev e360 : Expr := (Expr.app e45 e7)
private abbrev e1841 : Expr := (Expr.app e360 e5)
private abbrev e1842 : Expr := (Expr.pi e891 e1841)
private abbrev e1843 : Expr := (Expr.pi e45 e1842)
private abbrev e1844 : Expr := (Expr.pi e1840 e1843)
private abbrev e1845 : Expr := (Expr.pi e1379 e1844)
private abbrev e1846 : Expr := (Expr.pi e5 e1845)
private abbrev e1847 : Expr := (Expr.pi e355 e1846)
private abbrev e14 : Expr := (Expr.proj 71 0 e5)
private abbrev e15 : Expr := (Expr.lam e6 e14)
private abbrev e16 : Expr := (Expr.lam e2 e15)
private abbrev e26 : Expr := (Expr.const 72 [Level.zero])
private abbrev e27 : Expr := (Expr.app e26 e1)
private abbrev e30 : Expr := (Expr.const 65 [])
private abbrev e31 : Expr := (Expr.app e27 e30)
private abbrev e761 : Expr := (Expr.const 153 [])
private abbrev e762 : Expr := (Expr.pi e5 e761)
private abbrev e763 : Expr := (Expr.lam e9 e762)
private abbrev e1534 : Expr := (Expr.const 18 [(Level.param 0)])
private abbrev e1535 : Expr := (Expr.app e1534 e45)
private abbrev e1536 : Expr := (Expr.app e1535 e7)
private abbrev e1537 : Expr := (Expr.app e1536 e5)
private abbrev e1538 : Expr := (Expr.app e1537 e8)
private abbrev e1539 : Expr := (Expr.lam e1529 e1538)
private abbrev e1540 : Expr := (Expr.lam e1528 e1539)
private abbrev e1541 : Expr := (Expr.lam e577 e1540)
private abbrev e1542 : Expr := (Expr.lam e1432 e1541)
private abbrev e1714 : Expr := (Expr.const 157 [(Level.succ (Level.param 0))])
private abbrev e1715 : Expr := (Expr.lam e577 e256)
private abbrev e1716 : Expr := (Expr.app e1714 e1715)
private abbrev e1717 : Expr := (Expr.app e1716 e7)
private abbrev e1718 : Expr := (Expr.app e1716 e5)
private abbrev e306 : Expr := (Expr.pi e8 e45)
private abbrev e1719 : Expr := (Expr.app e1718 e306)
private abbrev e1720 : Expr := (Expr.app e1719 e8)
private abbrev e1721 : Expr := (Expr.app e1717 e1720)
private abbrev e1722 : Expr := (Expr.app e1718 e8)
private abbrev e1723 : Expr := (Expr.app e1722 e306)
private abbrev e1724 : Expr := (Expr.app e1721 e1723)
private abbrev e1725 : Expr := (Expr.lam e577 e1724)
private abbrev e1726 : Expr := (Expr.lam e577 e1725)
private abbrev e1727 : Expr := (Expr.lam e256 e1726)
private abbrev e1790 : Expr := (Expr.const 158 [(Level.succ Level.zero)])
private abbrev e1791 : Expr := (Expr.lam e9 e9)
private abbrev e1792 : Expr := (Expr.lam e577 e1791)
private abbrev e1793 : Expr := (Expr.app e1790 e1792)
private abbrev e1794 : Expr := (Expr.app e1793 e7)
private abbrev e1795 : Expr := (Expr.app e1794 e5)
private abbrev e1796 : Expr := (Expr.app e764 e5)
private abbrev e1797 : Expr := (Expr.lam e9 e1796)
private abbrev e1798 : Expr := (Expr.app e1795 e1797)
private abbrev e1799 : Expr := (Expr.lam e9 e5)
private abbrev e1800 : Expr := (Expr.app e1798 e1799)
private abbrev e1801 : Expr := (Expr.lam e9 e1800)
private abbrev e1802 : Expr := (Expr.lam e577 e1801)
private abbrev e1746 : Expr := (Expr.const 157 [(Level.param 0)])
private abbrev e69 : Expr := (Expr.bvar 5)
private abbrev e1776 : Expr := (Expr.app e69 e5)
private abbrev e1777 : Expr := (Expr.app e1776 e45)
private abbrev e1778 : Expr := (Expr.lam e577 e1777)
private abbrev e1779 : Expr := (Expr.app e1746 e1778)
private abbrev e1780 : Expr := (Expr.app e1779 e45)
private abbrev e1781 : Expr := (Expr.app e7 e8)
private abbrev e1782 : Expr := (Expr.app e1780 e1781)
private abbrev e1783 : Expr := (Expr.app e5 e8)
private abbrev e1784 : Expr := (Expr.app e1782 e1783)
private abbrev e1785 : Expr := (Expr.lam e1770 e1784)
private abbrev e1786 : Expr := (Expr.lam e1767 e1785)
private abbrev e1787 : Expr := (Expr.lam e9 e1786)
private abbrev e1788 : Expr := (Expr.lam e577 e1787)
private abbrev e1789 : Expr := (Expr.lam e1764 e1788)
private abbrev e4977 : Expr := (Expr.app e19 e5)
private abbrev e4978 : Expr := (Expr.pi e4977 e11)
private abbrev e4979 : Expr := (Expr.pi e0 e4978)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4980 : Expr := (Expr.pi e20 e29)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4965 : Expr := (Expr.app e33 e4964)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4973 : Expr := (Expr.app e4965 e4972)
private abbrev e5091 : Expr := (Expr.lam e4977 e14)
private abbrev e5092 : Expr := (Expr.lam e0 e5091)
private abbrev e5093 : Expr := (Expr.app e5092 e1)
private abbrev e5094 : Expr := (Expr.app e5093 e32)
private abbrev e5095 : Expr := (Expr.app e5094 e4964)
private abbrev e5096 : Expr := (Expr.app e5095 e4972)
private abbrev e5097 : Expr := (Expr.lam e20 e14)
private abbrev e5098 : Expr := (Expr.app e5097 e32)
private abbrev e5099 : Expr := (Expr.proj 71 0 e32)
private abbrev e5100 : Expr := (Expr.app e5099 e4964)
private abbrev e5101 : Expr := (Expr.app e5100 e4972)
private abbrev e5016 : Expr := (Expr.app e30 e4964)
private abbrev e5089 : Expr := (Expr.app e5016 e4972)
private abbrev e5950 : Expr := (Expr.pi e0 e22)
private abbrev e4145 : Expr := (Expr.pi e577 e1808)
private abbrev e5937 : Expr := (Expr.app e660 e4964)
private abbrev e5946 : Expr := (Expr.app e5937 e4972)
private abbrev e5947 : Expr := (Expr.app e578 e5946)
private abbrev e5948 : Expr := (Expr.app e5947 e636)
private abbrev e5951 : Expr := (Expr.fvar 2 e5948)
private abbrev e1543 : Expr := (Expr.const 157 [(Level.succ Level.zero)])
private abbrev e9815 : Expr := (Expr.pi e577 e0)
private abbrev e1439 : Expr := (Expr.const 18 [(Level.succ Level.zero)])
private abbrev e9816 : Expr := (Expr.app e1439 e45)
private abbrev e9817 : Expr := (Expr.app e9816 e7)
private abbrev e9818 : Expr := (Expr.app e9817 e5)
private abbrev e9819 : Expr := (Expr.app e9818 e8)
private abbrev e9820 : Expr := (Expr.lam e1529 e9819)
private abbrev e9821 : Expr := (Expr.lam e1528 e9820)
private abbrev e9822 : Expr := (Expr.lam e577 e9821)
private abbrev e9823 : Expr := (Expr.lam e9815 e9822)
private abbrev e1433 : Expr := (Expr.app e5 e641)
private abbrev e1434 : Expr := (Expr.app e7 e636)
private abbrev e9876 : Expr := (Expr.lam e1434 e7)
private abbrev e9877 : Expr := (Expr.lam e1433 e9876)
private abbrev e9879 : Expr := (Expr.lam e9815 e9877)
private abbrev e1440 : Expr := (Expr.lam e577 e9)
private abbrev e9888 : Expr := (Expr.app e9879 e1440)
private abbrev e9891 : Expr := (Expr.app e1440 e641)
private abbrev e9892 : Expr := (Expr.app e1440 e636)
private abbrev e9893 : Expr := (Expr.lam e9892 e7)
private abbrev e9894 : Expr := (Expr.lam e9891 e9893)
private abbrev e9889 : Expr := (Expr.app e9888 e761)
private abbrev e9895 : Expr := (Expr.app e9894 e761)
private abbrev e9896 : Expr := (Expr.lam e9892 e761)
private abbrev e10770 : Expr := (Expr.fvar 2 e577)
private abbrev e1803 : Expr := (Expr.const 159 [])
private abbrev e11020 : Expr := (Expr.app e1803 e5946)
private abbrev e11021 : Expr := (Expr.app e11020 e4973)
private abbrev e5938 : Expr := (Expr.app e5937 e5)
private abbrev e11017 : Expr := (Expr.app e1803 e5938)
private abbrev e4966 : Expr := (Expr.app e4965 e5)
private abbrev e11018 : Expr := (Expr.app e11017 e4966)
private abbrev e11019 : Expr := (Expr.pi e1 e11018)
private abbrev e1804 : Expr := (Expr.app e1803 e662)
private abbrev e34 : Expr := (Expr.app e33 e7)
private abbrev e35 : Expr := (Expr.app e34 e5)
private abbrev e1805 : Expr := (Expr.app e1804 e35)
private abbrev e1806 : Expr := (Expr.pi e1 e1805)
private abbrev e1807 : Expr := (Expr.pi e1 e1806)
private abbrev e1818 : Expr := (Expr.const 949 [])
private abbrev e11073 : Expr := (Expr.app e1803 e10770)
private abbrev e11074 : Expr := (Expr.app e11073 e4973)
private abbrev e1819 : Expr := (Expr.app e1803 e5)
private abbrev e11050 : Expr := (Expr.app e1819 e4973)
private abbrev e11051 : Expr := (Expr.lam e577 e11050)
private abbrev e11052 : Expr := (Expr.app e1818 e11051)
private abbrev e11075 : Expr := (Expr.app e11051 e636)
private abbrev e11076 : Expr := (Expr.pi e1810 e11075)
private abbrev e11077 : Expr := (Expr.app e11051 e641)
private abbrev e11078 : Expr := (Expr.pi e1812 e11077)
private abbrev e11079 : Expr := (Expr.app e11051 e8)
private abbrev e11080 : Expr := (Expr.pi e11078 e11079)
private abbrev e11081 : Expr := (Expr.pi e11076 e11080)
private abbrev e11082 : Expr := (Expr.pi e577 e11081)
private abbrev e11053 : Expr := (Expr.app e11052 e5946)
private abbrev e11083 : Expr := (Expr.pi e5948 e11075)
private abbrev e11058 : Expr := (Expr.app e5947 e641)
private abbrev e11084 : Expr := (Expr.pi e11058 e11077)
private abbrev e11085 : Expr := (Expr.app e11051 e5946)
private abbrev e11086 : Expr := (Expr.pi e11084 e11085)
private abbrev e11087 : Expr := (Expr.pi e11083 e11086)
private abbrev e1824 : Expr := (Expr.const 947 [])
private abbrev e11026 : Expr := (Expr.app e1824 e4964)
private abbrev e5939 : Expr := (Expr.app e578 e5938)
private abbrev e5940 : Expr := (Expr.app e5939 e636)
private abbrev e5941 : Expr := (Expr.app e4965 e7)
private abbrev e5942 : Expr := (Expr.pi e5940 e5941)
private abbrev e5943 : Expr := (Expr.pi e1 e5942)
private abbrev e11054 : Expr := (Expr.app e11026 e4972)
private abbrev e5949 : Expr := (Expr.pi e5948 e4973)
private abbrev e11088 : Expr := (Expr.app e11054 e5951)
private abbrev e11055 : Expr := (Expr.app e11054 e5)
private abbrev e11056 : Expr := (Expr.lam e5948 e11055)
private abbrev e11089 : Expr := (Expr.app e1803 e636)
private abbrev e11090 : Expr := (Expr.app e11089 e4973)
private abbrev e11091 : Expr := (Expr.app e1802 e636)
private abbrev e11092 : Expr := (Expr.app e11091 e4973)
private abbrev e11093 : Expr := (Expr.app e1793 e636)
private abbrev e11094 : Expr := (Expr.app e11093 e5)
private abbrev e11095 : Expr := (Expr.app e11094 e1797)
private abbrev e11096 : Expr := (Expr.app e11095 e1799)
private abbrev e11097 : Expr := (Expr.lam e9 e11096)
private abbrev e11098 : Expr := (Expr.app e11097 e4973)
private abbrev e11099 : Expr := (Expr.app e11093 e4973)
private abbrev e11100 : Expr := (Expr.app e11099 e1797)
private abbrev e11101 : Expr := (Expr.app e11100 e1799)
private abbrev e1867 : Expr := (Expr.pi e9 e0)
private abbrev e11102 : Expr := (Expr.pi e577 e1867)
private abbrev e11103 : Expr := (Expr.app e1543 e1778)
private abbrev e11104 : Expr := (Expr.app e11103 e45)
private abbrev e11105 : Expr := (Expr.app e11104 e1781)
private abbrev e11106 : Expr := (Expr.app e11105 e1783)
private abbrev e11107 : Expr := (Expr.lam e1770 e11106)
private abbrev e11108 : Expr := (Expr.lam e1767 e11107)
private abbrev e11109 : Expr := (Expr.lam e9 e11108)
private abbrev e11110 : Expr := (Expr.lam e577 e11109)
private abbrev e11111 : Expr := (Expr.lam e11102 e11110)
private abbrev e11112 : Expr := (Expr.app e11111 e1792)
private abbrev e11113 : Expr := (Expr.app e11112 e636)
private abbrev e11114 : Expr := (Expr.app e11113 e4973)
private abbrev e11115 : Expr := (Expr.app e11114 e1797)
private abbrev e11116 : Expr := (Expr.app e11115 e1799)
private abbrev e11117 : Expr := (Expr.app e1792 e641)
private abbrev e11118 : Expr := (Expr.app e11117 e5)
private abbrev e11119 : Expr := (Expr.pi e9 e11118)
private abbrev e11120 : Expr := (Expr.app e1792 e636)
private abbrev e11121 : Expr := (Expr.app e11120 e5)
private abbrev e11122 : Expr := (Expr.pi e9 e11121)
private abbrev e11123 : Expr := (Expr.app e1792 e5)
private abbrev e11124 : Expr := (Expr.app e11123 e45)
private abbrev e11125 : Expr := (Expr.lam e577 e11124)
private abbrev e11126 : Expr := (Expr.app e1543 e11125)
private abbrev e11127 : Expr := (Expr.app e11126 e45)
private abbrev e11128 : Expr := (Expr.app e11127 e1781)
private abbrev e11129 : Expr := (Expr.app e11128 e1783)
private abbrev e11130 : Expr := (Expr.lam e11122 e11129)
private abbrev e11131 : Expr := (Expr.lam e11119 e11130)
private abbrev e11132 : Expr := (Expr.lam e9 e11131)
private abbrev e11133 : Expr := (Expr.lam e577 e11132)
private abbrev e11134 : Expr := (Expr.app e11133 e636)
private abbrev e11135 : Expr := (Expr.app e11126 e636)
private abbrev e11136 : Expr := (Expr.app e11135 e1781)
private abbrev e11137 : Expr := (Expr.app e11136 e1783)
private abbrev e11138 : Expr := (Expr.lam e11122 e11137)
private abbrev e11139 : Expr := (Expr.lam e11119 e11138)
private abbrev e11140 : Expr := (Expr.lam e9 e11139)
private abbrev e11141 : Expr := (Expr.app e11140 e4973)
private abbrev e11142 : Expr := (Expr.app e11123 e4973)
private abbrev e11143 : Expr := (Expr.lam e577 e11142)
private abbrev e11144 : Expr := (Expr.app e1543 e11143)
private abbrev e11145 : Expr := (Expr.app e11144 e636)
private abbrev e11146 : Expr := (Expr.app e7 e4973)
private abbrev e11147 : Expr := (Expr.app e11145 e11146)
private abbrev e11148 : Expr := (Expr.app e5 e4973)
private abbrev e11149 : Expr := (Expr.app e11147 e11148)
private abbrev e11150 : Expr := (Expr.lam e11122 e11149)
private abbrev e11151 : Expr := (Expr.lam e11119 e11150)
private abbrev e11152 : Expr := (Expr.app e11151 e1797)
private abbrev e11153 : Expr := (Expr.app e1797 e4973)
private abbrev e11154 : Expr := (Expr.app e11145 e11153)
private abbrev e11155 : Expr := (Expr.app e11154 e11148)
private abbrev e11156 : Expr := (Expr.lam e11122 e11155)
private abbrev e11157 : Expr := (Expr.app e11156 e1799)
private abbrev e11158 : Expr := (Expr.app e1799 e4973)
private abbrev e11159 : Expr := (Expr.app e11154 e11158)
private abbrev e11160 : Expr := (Expr.app e9823 e11143)
private abbrev e11161 : Expr := (Expr.app e11160 e636)
private abbrev e11162 : Expr := (Expr.app e11161 e11153)
private abbrev e11163 : Expr := (Expr.app e11162 e11158)
private abbrev e11164 : Expr := (Expr.app e11143 e641)
private abbrev e11165 : Expr := (Expr.app e11143 e636)
private abbrev e11166 : Expr := (Expr.app e1439 e11143)
private abbrev e11167 : Expr := (Expr.app e11166 e7)
private abbrev e11168 : Expr := (Expr.app e11167 e5)
private abbrev e11169 : Expr := (Expr.app e11168 e8)
private abbrev e11170 : Expr := (Expr.lam e11165 e11169)
private abbrev e11171 : Expr := (Expr.lam e11164 e11170)
private abbrev e11172 : Expr := (Expr.lam e577 e11171)
private abbrev e11173 : Expr := (Expr.app e11172 e636)
private abbrev e11174 : Expr := (Expr.app e11168 e636)
private abbrev e11175 : Expr := (Expr.lam e11165 e11174)
private abbrev e11176 : Expr := (Expr.lam e11164 e11175)
private abbrev e11177 : Expr := (Expr.app e11176 e11153)
private abbrev e11178 : Expr := (Expr.app e11166 e11153)
private abbrev e11179 : Expr := (Expr.app e11178 e5)
private abbrev e11180 : Expr := (Expr.app e11179 e636)
private abbrev e11181 : Expr := (Expr.lam e11165 e11180)
private abbrev e11182 : Expr := (Expr.app e11181 e11158)
private abbrev e11183 : Expr := (Expr.app e11178 e11158)
private abbrev e11184 : Expr := (Expr.app e11183 e636)
private abbrev e9849 : Expr := (Expr.lam e1434 e5)
private abbrev e9850 : Expr := (Expr.lam e1433 e9849)
private abbrev e9852 : Expr := (Expr.lam e9815 e9850)
private abbrev e11185 : Expr := (Expr.app e9852 e11143)
private abbrev e11186 : Expr := (Expr.app e11185 e11153)
private abbrev e11187 : Expr := (Expr.app e11186 e11158)
private abbrev e11188 : Expr := (Expr.lam e11165 e5)
private abbrev e11189 : Expr := (Expr.lam e11164 e11188)
private abbrev e11190 : Expr := (Expr.app e11189 e11153)
private abbrev e11191 : Expr := (Expr.app e11188 e11158)
private abbrev e11057 : Expr := (Expr.app e11053 e11056)
private abbrev e1831 : Expr := (Expr.const 948 [])
private abbrev e11032 : Expr := (Expr.app e1831 e4964)
private abbrev e10704 : Expr := (Expr.app e764 e5940)
private abbrev e10705 : Expr := (Expr.app e764 e5941)
private abbrev e10706 : Expr := (Expr.pi e10704 e10705)
private abbrev e10707 : Expr := (Expr.pi e1 e10706)
private abbrev e11059 : Expr := (Expr.app e11032 e4972)
private abbrev e10708 : Expr := (Expr.app e764 e5948)
private abbrev e10709 : Expr := (Expr.app e764 e4973)
private abbrev e10710 : Expr := (Expr.pi e10708 e10709)
private abbrev e1834 : Expr := (Expr.const 950 [Level.zero])
private abbrev e11202 : Expr := (Expr.const 951 [Level.zero])
private abbrev e11203 : Expr := (Expr.app e11202 e45)
private abbrev e11204 : Expr := (Expr.app e11203 e8)
private abbrev e11205 : Expr := (Expr.app e11204 e7)
private abbrev e11206 : Expr := (Expr.pi e1729 e11205)
private abbrev e11207 : Expr := (Expr.pi e577 e11206)
private abbrev e11208 : Expr := (Expr.pi e577 e11207)
private abbrev e11209 : Expr := (Expr.pi e9 e11208)
private abbrev e1835 : Expr := (Expr.app e1834 e761)
private abbrev e11210 : Expr := (Expr.app e11202 e761)
private abbrev e11211 : Expr := (Expr.app e11210 e8)
private abbrev e11212 : Expr := (Expr.app e11211 e7)
private abbrev e11213 : Expr := (Expr.pi e1729 e11212)
private abbrev e11214 : Expr := (Expr.pi e577 e11213)
private abbrev e11215 : Expr := (Expr.pi e577 e11214)
private abbrev e1836 : Expr := (Expr.app e1835 e636)
private abbrev e1401 : Expr := (Expr.app e578 e636)
private abbrev e9560 : Expr := (Expr.app e1401 e5)
private abbrev e11216 : Expr := (Expr.app e11210 e636)
private abbrev e11217 : Expr := (Expr.app e11216 e7)
private abbrev e11218 : Expr := (Expr.pi e9560 e11217)
private abbrev e11219 : Expr := (Expr.pi e577 e11218)
private abbrev e1837 : Expr := (Expr.app e1836 e641)
private abbrev e9567 : Expr := (Expr.app e1401 e641)
private abbrev e11220 : Expr := (Expr.app e11216 e641)
private abbrev e11221 : Expr := (Expr.pi e9567 e11220)
private abbrev e1848 : Expr := (Expr.const 172 [Level.zero,(Level.succ Level.zero)])
private abbrev e8013 : Expr := (Expr.app e576 e8)
private abbrev e8014 : Expr := (Expr.app e8013 e7)
private abbrev e8015 : Expr := (Expr.app e8014 e5)
private abbrev e9475 : Expr := (Expr.pi e8015 e9)
private abbrev e9476 : Expr := (Expr.pi e7 e9475)
private abbrev e1249 : Expr := (Expr.const 171 [(Level.succ Level.zero)])
private abbrev e11222 : Expr := (Expr.app e1249 e8)
private abbrev e11223 : Expr := (Expr.app e11222 e7)
private abbrev e11224 : Expr := (Expr.app e777 e11223)
private abbrev e7717 : Expr := (Expr.app e576 e50)
private abbrev e7718 : Expr := (Expr.app e7717 e45)
private abbrev e7719 : Expr := (Expr.app e7718 e5)
private abbrev e11225 : Expr := (Expr.pi e7719 e1841)
private abbrev e11226 : Expr := (Expr.pi e45 e11225)
private abbrev e11227 : Expr := (Expr.pi e11224 e11226)
private abbrev e11228 : Expr := (Expr.pi e9476 e11227)
private abbrev e11229 : Expr := (Expr.pi e5 e11228)
private abbrev e11230 : Expr := (Expr.pi e0 e11229)
private abbrev e1849 : Expr := (Expr.app e1848 e577)
private abbrev e9488 : Expr := (Expr.pi e1729 e9)
private abbrev e9489 : Expr := (Expr.pi e577 e9488)
private abbrev e1425 : Expr := (Expr.app e1249 e577)
private abbrev e11231 : Expr := (Expr.app e1425 e7)
private abbrev e11232 : Expr := (Expr.app e777 e11231)
private abbrev e10853 : Expr := (Expr.app e578 e45)
private abbrev e10854 : Expr := (Expr.app e10853 e5)
private abbrev e11233 : Expr := (Expr.pi e10854 e1841)
private abbrev e11234 : Expr := (Expr.pi e577 e11233)
private abbrev e11235 : Expr := (Expr.pi e11232 e11234)
private abbrev e11236 : Expr := (Expr.pi e9489 e11235)
private abbrev e11237 : Expr := (Expr.pi e577 e11236)
private abbrev e11060 : Expr := (Expr.app e1849 e5946)
private abbrev e11061 : Expr := (Expr.app e5947 e5)
private abbrev e11238 : Expr := (Expr.pi e11061 e9)
private abbrev e11239 : Expr := (Expr.pi e577 e11238)
private abbrev e11240 : Expr := (Expr.app e5 e5946)
private abbrev e11241 : Expr := (Expr.app e1425 e5946)
private abbrev e11242 : Expr := (Expr.app e11240 e11241)
private abbrev e11243 : Expr := (Expr.pi e11061 e1841)
private abbrev e11244 : Expr := (Expr.pi e577 e11243)
private abbrev e11245 : Expr := (Expr.pi e11242 e11244)
private abbrev e11246 : Expr := (Expr.pi e11239 e11245)
private abbrev e11247 : Expr := (Expr.app e5947 e10770)
private abbrev e11248 : Expr := (Expr.app e578 e10770)
private abbrev e11249 : Expr := (Expr.app e11248 e641)
private abbrev e11250 : Expr := (Expr.lam e11247 e11249)
private abbrev e11252 : Expr := (Expr.pi e11247 e9)
private abbrev e11251 : Expr := (Expr.fvar 3 e11247)
private abbrev e11062 : Expr := (Expr.lam e11061 e1812)
private abbrev e11063 : Expr := (Expr.lam e577 e11062)
private abbrev e11064 : Expr := (Expr.app e11060 e11063)
private abbrev e11253 : Expr := (Expr.app e11063 e5946)
private abbrev e11254 : Expr := (Expr.app e11253 e11241)
private abbrev e11255 : Expr := (Expr.app e11063 e7)
private abbrev e11256 : Expr := (Expr.app e11255 e5)
private abbrev e11257 : Expr := (Expr.pi e11061 e11256)
private abbrev e11258 : Expr := (Expr.pi e577 e11257)
private abbrev e11259 : Expr := (Expr.pi e11254 e11258)
private abbrev e11192 : Expr := (Expr.fvar 2 e11058)
private abbrev e11260 : Expr := (Expr.app e5947 e5946)
private abbrev e11261 : Expr := (Expr.lam e11260 e11058)
private abbrev e11262 : Expr := (Expr.app e11261 e11241)
private abbrev e11193 : Expr := (Expr.app e11064 e11192)
private abbrev e11194 : Expr := (Expr.app e11193 e636)
private abbrev e11263 : Expr := (Expr.app e11063 e636)
private abbrev e11264 : Expr := (Expr.app e11263 e5)
private abbrev e11265 : Expr := (Expr.pi e5948 e11264)
private abbrev e11199 : Expr := (Expr.fvar 3 e5948)
private abbrev e11200 : Expr := (Expr.app e11194 e11199)
private abbrev e11266 : Expr := (Expr.app e11263 e11199)
private abbrev e11267 : Expr := (Expr.lam e5948 e9567)
private abbrev e11268 : Expr := (Expr.app e11267 e11199)
private abbrev e11201 : Expr := (Expr.app e1837 e11200)
private abbrev e11195 : Expr := (Expr.app e11194 e5)
private abbrev e11196 : Expr := (Expr.app e1837 e11195)
private abbrev e11197 : Expr := (Expr.lam e5948 e11196)
private abbrev e11269 : Expr := (Expr.pi e5948 e11220)
private abbrev e11270 : Expr := (Expr.app e763 e5948)
private abbrev e11271 : Expr := (Expr.pi e5948 e761)
private abbrev e11272 : Expr := (Expr.app e1543 e1440)
private abbrev e11273 : Expr := (Expr.app e11272 e7)
private abbrev e11274 : Expr := (Expr.app e11272 e5)
private abbrev e11275 : Expr := (Expr.app e11274 e306)
private abbrev e11276 : Expr := (Expr.app e11275 e8)
private abbrev e11277 : Expr := (Expr.app e11273 e11276)
private abbrev e11278 : Expr := (Expr.app e11274 e8)
private abbrev e11279 : Expr := (Expr.app e11278 e306)
private abbrev e11280 : Expr := (Expr.app e11277 e11279)
private abbrev e11281 : Expr := (Expr.lam e577 e11280)
private abbrev e11282 : Expr := (Expr.lam e577 e11281)
private abbrev e11283 : Expr := (Expr.lam e9 e11282)
private abbrev e11284 : Expr := (Expr.app e11283 e761)
private abbrev e11285 : Expr := (Expr.app e11284 e636)
private abbrev e11286 : Expr := (Expr.app e11285 e641)
private abbrev e11287 : Expr := (Expr.pi e761 e761)
private abbrev e11288 : Expr := (Expr.app e11274 e11287)
private abbrev e11289 : Expr := (Expr.app e11288 e761)
private abbrev e11290 : Expr := (Expr.app e11273 e11289)
private abbrev e11291 : Expr := (Expr.app e11274 e761)
private abbrev e11292 : Expr := (Expr.app e11291 e11287)
private abbrev e11293 : Expr := (Expr.app e11290 e11292)
private abbrev e11294 : Expr := (Expr.lam e577 e11293)
private abbrev e11295 : Expr := (Expr.lam e577 e11294)
private abbrev e11296 : Expr := (Expr.app e11295 e636)
private abbrev e11297 : Expr := (Expr.app e11272 e636)
private abbrev e11298 : Expr := (Expr.app e11297 e11289)
private abbrev e11299 : Expr := (Expr.app e11298 e11292)
private abbrev e11300 : Expr := (Expr.lam e577 e11299)
private abbrev e11301 : Expr := (Expr.app e11300 e641)
private abbrev e11302 : Expr := (Expr.app e11272 e641)
private abbrev e11303 : Expr := (Expr.app e11302 e11287)
private abbrev e11304 : Expr := (Expr.app e11303 e761)
private abbrev e11305 : Expr := (Expr.app e11297 e11304)
private abbrev e11306 : Expr := (Expr.app e11302 e761)
private abbrev e11307 : Expr := (Expr.app e11306 e11287)
private abbrev e11308 : Expr := (Expr.app e11305 e11307)
private abbrev e11309 : Expr := (Expr.app e9823 e1440)
private abbrev e11310 : Expr := (Expr.app e11309 e636)
private abbrev e11311 : Expr := (Expr.app e11310 e11304)
private abbrev e11312 : Expr := (Expr.app e11311 e11307)
private abbrev e1441 : Expr := (Expr.app e1439 e1440)
private abbrev e11313 : Expr := (Expr.app e1441 e7)
private abbrev e11314 : Expr := (Expr.app e11313 e5)
private abbrev e11315 : Expr := (Expr.app e11314 e8)
private abbrev e11316 : Expr := (Expr.lam e9892 e11315)
private abbrev e11317 : Expr := (Expr.lam e9891 e11316)
private abbrev e11318 : Expr := (Expr.lam e577 e11317)
private abbrev e11319 : Expr := (Expr.app e11318 e636)
private abbrev e11320 : Expr := (Expr.app e11314 e636)
private abbrev e11321 : Expr := (Expr.lam e9892 e11320)
private abbrev e11322 : Expr := (Expr.lam e9891 e11321)
private abbrev e11323 : Expr := (Expr.app e11322 e11304)
private abbrev e11324 : Expr := (Expr.app e1441 e11304)
private abbrev e11325 : Expr := (Expr.app e11324 e5)
private abbrev e11326 : Expr := (Expr.app e11325 e636)
private abbrev e11327 : Expr := (Expr.lam e9892 e11326)
private abbrev e11328 : Expr := (Expr.app e11327 e11307)
private abbrev e11329 : Expr := (Expr.app e11324 e11307)
private abbrev e11330 : Expr := (Expr.app e11329 e636)
private abbrev e11331 : Expr := (Expr.app e9852 e1440)
private abbrev e11332 : Expr := (Expr.app e11331 e11304)
private abbrev e11333 : Expr := (Expr.app e11332 e11307)
private abbrev e11334 : Expr := (Expr.lam e9892 e5)
private abbrev e11335 : Expr := (Expr.lam e9891 e11334)
private abbrev e11336 : Expr := (Expr.app e11335 e11304)
private abbrev e11337 : Expr := (Expr.app e11334 e11307)
private abbrev e11338 : Expr := (Expr.app e11309 e641)
private abbrev e11339 : Expr := (Expr.app e11338 e761)
private abbrev e11340 : Expr := (Expr.app e11339 e11287)
private abbrev e11341 : Expr := (Expr.app e11318 e641)
private abbrev e11342 : Expr := (Expr.app e11314 e641)
private abbrev e11343 : Expr := (Expr.lam e9892 e11342)
private abbrev e11344 : Expr := (Expr.lam e9891 e11343)
private abbrev e11345 : Expr := (Expr.app e11344 e761)
private abbrev e1442 : Expr := (Expr.app e1441 e761)
private abbrev e11346 : Expr := (Expr.app e1442 e5)
private abbrev e11347 : Expr := (Expr.app e11346 e641)
private abbrev e11348 : Expr := (Expr.lam e9892 e11347)
private abbrev e11349 : Expr := (Expr.app e11348 e11287)
private abbrev e11350 : Expr := (Expr.app e1442 e11287)
private abbrev e11351 : Expr := (Expr.app e11350 e641)
private abbrev e11352 : Expr := (Expr.app e9889 e11287)
private abbrev e11353 : Expr := (Expr.app e9896 e11287)
private abbrev e11198 : Expr := (Expr.app e11059 e11197)
private abbrev e11065 : Expr := (Expr.app e11064 e7)
private abbrev e11066 : Expr := (Expr.app e11065 e636)
private abbrev e11067 : Expr := (Expr.app e11066 e5)
private abbrev e11068 : Expr := (Expr.app e1837 e11067)
private abbrev e11069 : Expr := (Expr.lam e5948 e11068)
private abbrev e11070 : Expr := (Expr.app e11059 e11069)
private abbrev e11071 : Expr := (Expr.lam e11058 e11070)
private abbrev e11354 : Expr := (Expr.pi e11058 e10709)
private abbrev e11355 : Expr := (Expr.app e1803 e641)
private abbrev e11356 : Expr := (Expr.app e11355 e4973)
private abbrev e11357 : Expr := (Expr.app e1802 e641)
private abbrev e11358 : Expr := (Expr.app e11357 e4973)
private abbrev e11359 : Expr := (Expr.app e1793 e641)
private abbrev e11360 : Expr := (Expr.app e11359 e5)
private abbrev e11361 : Expr := (Expr.app e11360 e1797)
private abbrev e11362 : Expr := (Expr.app e11361 e1799)
private abbrev e11363 : Expr := (Expr.lam e9 e11362)
private abbrev e11364 : Expr := (Expr.app e11363 e4973)
private abbrev e11365 : Expr := (Expr.app e11359 e4973)
private abbrev e11366 : Expr := (Expr.app e11365 e1797)
private abbrev e11367 : Expr := (Expr.app e11366 e1799)
private abbrev e11368 : Expr := (Expr.app e11112 e641)
private abbrev e11369 : Expr := (Expr.app e11368 e4973)
private abbrev e11370 : Expr := (Expr.app e11369 e1797)
private abbrev e11371 : Expr := (Expr.app e11370 e1799)
private abbrev e11372 : Expr := (Expr.app e11133 e641)
private abbrev e11373 : Expr := (Expr.app e11126 e641)
private abbrev e11374 : Expr := (Expr.app e11373 e1781)
private abbrev e11375 : Expr := (Expr.app e11374 e1783)
private abbrev e11376 : Expr := (Expr.lam e11122 e11375)
private abbrev e11377 : Expr := (Expr.lam e11119 e11376)
private abbrev e11378 : Expr := (Expr.lam e9 e11377)
private abbrev e11379 : Expr := (Expr.app e11378 e4973)
private abbrev e11380 : Expr := (Expr.app e11144 e641)
private abbrev e11381 : Expr := (Expr.app e11380 e11146)
private abbrev e11382 : Expr := (Expr.app e11381 e11148)
private abbrev e11383 : Expr := (Expr.lam e11122 e11382)
private abbrev e11384 : Expr := (Expr.lam e11119 e11383)
private abbrev e11385 : Expr := (Expr.app e11384 e1797)
private abbrev e11386 : Expr := (Expr.app e11380 e11153)
private abbrev e11387 : Expr := (Expr.app e11386 e11148)
private abbrev e11388 : Expr := (Expr.lam e11122 e11387)
private abbrev e11389 : Expr := (Expr.app e11388 e1799)
private abbrev e11390 : Expr := (Expr.app e11386 e11158)
private abbrev e11391 : Expr := (Expr.app e11160 e641)
private abbrev e11392 : Expr := (Expr.app e11391 e11153)
private abbrev e11393 : Expr := (Expr.app e11392 e11158)
private abbrev e11394 : Expr := (Expr.app e11172 e641)
private abbrev e11395 : Expr := (Expr.app e11168 e641)
private abbrev e11396 : Expr := (Expr.lam e11165 e11395)
private abbrev e11397 : Expr := (Expr.lam e11164 e11396)
private abbrev e11398 : Expr := (Expr.app e11397 e11153)
private abbrev e11399 : Expr := (Expr.app e11179 e641)
private abbrev e11400 : Expr := (Expr.lam e11165 e11399)
private abbrev e11401 : Expr := (Expr.app e11400 e11158)
private abbrev e11402 : Expr := (Expr.app e11183 e641)
private abbrev e11403 : Expr := (Expr.app e9879 e11143)
private abbrev e11404 : Expr := (Expr.app e11403 e11153)
private abbrev e11405 : Expr := (Expr.app e11404 e11158)
private abbrev e11406 : Expr := (Expr.lam e11165 e7)
private abbrev e11407 : Expr := (Expr.lam e11164 e11406)
private abbrev e11408 : Expr := (Expr.app e11407 e11153)
private abbrev e11409 : Expr := (Expr.lam e11165 e11153)
private abbrev e11410 : Expr := (Expr.app e11409 e11158)
private abbrev e11072 : Expr := (Expr.app e11057 e11071)
private abbrev e11022 : Expr := (Expr.app e1819 e5941)
private abbrev e11023 : Expr := (Expr.lam e577 e11022)
private abbrev e11024 : Expr := (Expr.app e1818 e11023)
private abbrev e11025 : Expr := (Expr.app e11024 e5938)
private abbrev e11027 : Expr := (Expr.app e11026 e7)
private abbrev e11028 : Expr := (Expr.app e11027 e5)
private abbrev e11029 : Expr := (Expr.lam e5940 e11028)
private abbrev e11030 : Expr := (Expr.app e11025 e11029)
private abbrev e11031 : Expr := (Expr.app e5939 e641)
private abbrev e11033 : Expr := (Expr.app e11032 e7)
private abbrev e10424 : Expr := (Expr.app e5937 e7)
private abbrev e10425 : Expr := (Expr.app e578 e10424)
private abbrev e10426 : Expr := (Expr.app e10425 e636)
private abbrev e10434 : Expr := (Expr.app e5937 e8)
private abbrev e11034 : Expr := (Expr.app e1849 e10434)
private abbrev e11035 : Expr := (Expr.app e5937 e45)
private abbrev e11036 : Expr := (Expr.app e578 e11035)
private abbrev e11037 : Expr := (Expr.app e11036 e5)
private abbrev e11038 : Expr := (Expr.lam e11037 e1812)
private abbrev e11039 : Expr := (Expr.lam e577 e11038)
private abbrev e11040 : Expr := (Expr.app e11034 e11039)
private abbrev e11041 : Expr := (Expr.app e11040 e7)
private abbrev e11042 : Expr := (Expr.app e11041 e636)
private abbrev e11043 : Expr := (Expr.app e11042 e5)
private abbrev e11044 : Expr := (Expr.app e1837 e11043)
private abbrev e11045 : Expr := (Expr.lam e10426 e11044)
private abbrev e11046 : Expr := (Expr.app e11033 e11045)
private abbrev e11047 : Expr := (Expr.lam e11031 e11046)
private abbrev e11048 : Expr := (Expr.app e11030 e11047)
private abbrev e11049 : Expr := (Expr.lam e1 e11048)
private abbrev e11411 : Expr := (Expr.app e11023 e5938)
private abbrev e11412 : Expr := (Expr.pi e1 e11411)
private abbrev e1820 : Expr := (Expr.app e1819 e665)
private abbrev e1821 : Expr := (Expr.lam e577 e1820)
private abbrev e1822 : Expr := (Expr.app e1818 e1821)
private abbrev e1823 : Expr := (Expr.app e1822 e662)
private abbrev e1825 : Expr := (Expr.app e1824 e8)
private abbrev e1826 : Expr := (Expr.app e1825 e7)
private abbrev e1827 : Expr := (Expr.app e1826 e5)
private abbrev e1828 : Expr := (Expr.lam e664 e1827)
private abbrev e1829 : Expr := (Expr.app e1823 e1828)
private abbrev e1830 : Expr := (Expr.app e663 e641)
private abbrev e1832 : Expr := (Expr.app e1831 e8)
private abbrev e1833 : Expr := (Expr.app e1832 e7)
private abbrev e671 : Expr := (Expr.app e660 e8)
private abbrev e1644 : Expr := (Expr.app e671 e7)
private abbrev e1645 : Expr := (Expr.app e578 e1644)
private abbrev e1646 : Expr := (Expr.app e1645 e636)
private abbrev e1595 : Expr := (Expr.app e660 e45)
private abbrev e1697 : Expr := (Expr.app e1595 e8)
private abbrev e1850 : Expr := (Expr.app e1849 e1697)
private abbrev e1650 : Expr := (Expr.app e660 e50)
private abbrev e1851 : Expr := (Expr.app e1650 e45)
private abbrev e1852 : Expr := (Expr.app e578 e1851)
private abbrev e1853 : Expr := (Expr.app e1852 e5)
private abbrev e1854 : Expr := (Expr.lam e1853 e1812)
private abbrev e1855 : Expr := (Expr.lam e577 e1854)
private abbrev e1856 : Expr := (Expr.app e1850 e1855)
private abbrev e1857 : Expr := (Expr.app e1856 e7)
private abbrev e1858 : Expr := (Expr.app e1857 e636)
private abbrev e1859 : Expr := (Expr.app e1858 e5)
private abbrev e1860 : Expr := (Expr.app e1837 e1859)
private abbrev e1861 : Expr := (Expr.lam e1646 e1860)
private abbrev e1862 : Expr := (Expr.app e1833 e1861)
private abbrev e1863 : Expr := (Expr.lam e1830 e1862)
private abbrev e1864 : Expr := (Expr.app e1829 e1863)
private abbrev e1865 : Expr := (Expr.lam e1 e1864)
private abbrev e1866 : Expr := (Expr.lam e1 e1865)
private abbrev e11413 : Expr := (Expr.app e1821 e662)
private abbrev e11414 : Expr := (Expr.pi e1 e11413)
private abbrev e11415 : Expr := (Expr.pi e1 e11414)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c43 : G.1.constType 170 1 e575 0
  c44 : G.1.constType 15 0 e0 0
  c45 : G.1.constType 21 0 e580 0
  c48 : G.1.constType 17 0 e577 0
  c49 : G.1.constType 16 0 e577 0
  c52 : G.1.constType 947 0 e749 0
  c54 : G.1.constType 155 0 e760 0
  c55 : G.1.constType 153 0 e9 0
  c80 : G.1.constType 157 1 e1533 0
  c84 : G.1.constType 948 0 e1695 0
  c85 : G.1.constType 951 1 e1713 0
  c86 : G.1.constType 950 1 e1737 0
  c88 : G.1.constType 159 0 e1762 0
  c89 : G.1.constType 158 1 e1775 0
  c90 : G.1.constType 949 0 e1817 0
  c91 : G.1.constType 172 2 e1847 0
  v2 : G.1.constValue 74 e16 0
  v4 : G.1.constValue 75 e31 0
  v54 : G.1.constValue 155 e763 0
  v80 : G.1.constValue 157 e1542 0
  v85 : G.1.constValue 951 e1727 0
  v88 : G.1.constValue 159 e1802 0
  v89 : G.1.constValue 158 e1789 0
  plain2 : G.1.natOpClass 74 = 0
  elim2 : G.1.eliminator 74 = false
  plain4 : G.1.natOpClass 75 = 0
  elim4 : G.1.eliminator 75 = false
  plain6 : G.1.natOpClass 65 = 0
  elim6 : G.1.eliminator 65 = false
  plain43 : G.1.natOpClass 170 = 0
  elim43 : G.1.eliminator 170 = false
  plain54 : G.1.natOpClass 155 = 0
  elim54 : G.1.eliminator 155 = false
  plain55 : G.1.natOpClass 153 = 0
  elim55 : G.1.eliminator 153 = false
  plain80 : G.1.natOpClass 157 = 0
  elim80 : G.1.eliminator 157 = false
  plain85 : G.1.natOpClass 951 = 0
  elim85 : G.1.eliminator 951 = false
  plain88 : G.1.natOpClass 159 = 0
  elim88 : G.1.eliminator 159 = false
  plain89 : G.1.natOpClass 158 = 0
  elim89 : G.1.eliminator 158 = false
  bool : NatReflectsReduction.BoolColumns G
  le : NatWitnessLE.Slots G

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h40 (s : Reads G) : Core.Check G.1 G.2 e17 e4979 :=
  baseFull (.check_const 74 1 0 [Level.zero] e13 e4979 rfl s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h51 (s : Reads G) : Core.Check G.1 G.2 e18 e4980 :=
  baseFull (.check_app e17 e1 e4979 e0 e4978 e0 e4980 (h40 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4978 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h53 (s : Reads G) : Core.Check G.1 G.2 e32 e20 :=
  baseFull (.check_const 75 0 0 [] e20 e20 rfl s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h55 (s : Reads G) : Core.Check G.1 G.2 e33 e29 :=
  baseFull (.check_app e18 e32 e4980 e20 e29 e20 e29 (h51 s) (.inl rfl) (h53 s) (fun h => (h rfl).elim) (by exact plugCorrect [e32] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h58 (s : Reads G) : Core.Check G.1 G.2 e4965 e28 :=
  baseFull (.check_app e33 e4964 e29 e1 e28 e1 e28 (h55 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h61 (s : Reads G) : Core.Check G.1 G.2 e4973 e9 :=
  baseFull (.check_app e4965 e4972 e28 e1 e9 e1 e9 (h58 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h366 (s : Reads G) : Core.Red G.1 G.2 e17 e5092 :=
  baseFull (.red_delta 74 1 0 [Level.zero] e16 e13 e5092 rfl s.plain2 s.elim2 s.v2 s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h367 (s : Reads G) : Core.Red G.1 G.2 e18 e5093 :=
  baseFull (.red_app e17 e5092 e1 (h366 s) ⟨by decide, by decide⟩)

private theorem h368 (s : Reads G) : Core.Red G.1 G.2 e33 e5094 :=
  baseFull (.red_app e18 e5093 e32 (h367 s) ⟨by decide, by decide⟩)

private theorem h369 (s : Reads G) : Core.Red G.1 G.2 e4965 e5095 :=
  baseFull (.red_app e33 e5094 e4964 (h368 s) ⟨by decide, by decide⟩)

private theorem h370 (s : Reads G) : Core.Red G.1 G.2 e4973 e5096 :=
  baseFull (.red_app e4965 e5095 e4972 (h369 s) ⟨by decide, by decide⟩)

private theorem h373 (s : Reads G) : Core.Red G.1 G.2 e5093 e5097 :=
  baseFull (.red_beta e0 e5091 e1 e5097 (by exact plugCorrect [e1] rfl e5091 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h374 (s : Reads G) : Core.Red G.1 G.2 e5094 e5098 :=
  baseFull (.red_app e5093 e5097 e32 (h373 s) ⟨by decide, by decide⟩)

private theorem h378 (s : Reads G) : Core.Red G.1 G.2 e5098 e5099 :=
  baseFull (.red_beta e20 e14 e32 e5099 (by exact plugCorrect [e32] rfl e14 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h379 (s : Reads G) : Core.Red G.1 G.2 e5094 e5099 :=
  baseFull (.red_trans e5094 e5098 e5099 (h374 s) (h378 s) ⟨by decide, by decide⟩)

private theorem h380 (s : Reads G) : Core.Red G.1 G.2 e5095 e5100 :=
  baseFull (.red_app e5094 e5099 e4964 (h379 s) ⟨by decide, by decide⟩)

private theorem h381 (s : Reads G) : Core.Red G.1 G.2 e5096 e5101 :=
  baseFull (.red_app e5095 e5100 e4972 (h380 s) ⟨by decide, by decide⟩)

private theorem h383 (s : Reads G) : Core.Red G.1 G.2 e32 e31 :=
  baseFull (.red_delta 75 0 0 [] e31 e20 e31 rfl s.plain4 s.elim4 s.v4 s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h389 (s : Reads G) : Core.Red G.1 G.2 e5099 e30 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 71 0 e32 e31 e30 (.inr (h383 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨72,1,1,0,0,[.zero],[e1,e30],s.le.fields,by decide,s.le.parent,IotaWitness.spine 72 [.zero] [e1,e30],getOfLookup rfl,⟨rfl,⟨0,s.le.data⟩,rfl,s.le.universes.symm⟩⟩

private theorem h390 (s : Reads G) : Core.Red G.1 G.2 e5100 e5016 :=
  baseFull (.red_app e5099 e30 e4964 (h389 s) ⟨by decide, by decide⟩)

private theorem h391 (s : Reads G) : Core.Red G.1 G.2 e5101 e5089 :=
  baseFull (.red_app e5100 e5016 e4972 (h390 s) ⟨by decide, by decide⟩)

private theorem h396 (s : Reads G) : Core.DefEq G.1 G.2 e5101 e5089 true :=
  baseFull (.defeq_red e5101 e5089 e5089 true true false (h391 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4964,e4972]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h397 (s : Reads G) : Core.DefEq G.1 G.2 e5096 e5089 true :=
  baseFull (.defeq_red e5096 e5101 e5089 true true true (h381 s) (fun _ => h396 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h398 (s : Reads G) : Core.DefEq G.1 G.2 e4973 e5089 true :=
  baseFull (.defeq_red e4973 e5096 e5089 true true true (h370 s) (fun _ => h397 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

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

private theorem h4245 (s : Reads G) : Core.Check G.1 G.2 e5951 e5948 :=
  baseFull (.check_fvar 2 e5948 ⟨by decide, by decide⟩)

private theorem h4331 (s : Reads G) : Core.Check G.1 G.2 e761 e9 :=
  baseFull (.check_const 153 0 0 [] e9 e9 rfl s.c55 (by lv) ⟨by decide, by decide⟩)

private theorem h4344 (s : Reads G) : Core.Red G.1 G.2 e764 e763 :=
  baseFull (.red_delta 155 0 0 [] e763 e760 e763 rfl s.plain54 s.elim54 s.v54 s.c54 (by lv) ⟨by decide, by decide⟩)

private theorem h11790 (s : Reads G) : Core.Check G.1 G.2 e641 e577 :=
  baseFull (.check_const 16 0 0 [] e577 e577 rfl s.c49 (by lv) ⟨by decide, by decide⟩)

private theorem h12379 (s : Reads G) : Core.Red G.1 G.2 e1543 e9823 :=
  baseFull (.red_delta 157 1 0 [(Level.succ Level.zero)] e1542 e1533 e9823 rfl s.plain80 s.elim80 s.v80 s.c80 (by lv) ⟨by decide, by decide⟩)

private theorem h12555 (s : Reads G) : Core.Red G.1 G.2 e9888 e9894 :=
  baseFull (.red_beta e9815 e9877 e1440 e9894 (by exact plugCorrect [e1440] rfl e9877 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12556 (s : Reads G) : Core.Red G.1 G.2 e9889 e9895 :=
  baseFull (.red_app e9888 e9894 e761 (h12555 s) ⟨by decide, by decide⟩)

private theorem h12561 (s : Reads G) : Core.Red G.1 G.2 e9895 e9896 :=
  baseFull (.red_beta e9891 e9893 e761 e9896 (by exact plugCorrect [e761] rfl e9893 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12562 (s : Reads G) : Core.Red G.1 G.2 e9889 e9896 :=
  baseFull (.red_trans e9889 e9895 e9896 (h12556 s) (h12561 s) ⟨by decide, by decide⟩)

private theorem h14998 (s : Reads G) : Core.Check G.1 G.2 e10770 e577 :=
  baseFull (.check_fvar 2 e577 ⟨by decide, by decide⟩)

private theorem h15705 (s : Reads G) : Core.Check G.1 G.2 e1803 e1762 :=
  baseFull (.check_const 159 0 0 [] e1762 e1762 rfl s.c88 (by lv) ⟨by decide, by decide⟩)

private theorem h15707 (s : Reads G) : Core.Check G.1 G.2 e11020 e760 :=
  baseFull (.check_app e1803 e5946 e1762 e577 e760 e577 e760 (h15705 s) (.inl rfl) (h2481 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5946] rfl e760 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15708 (s : Reads G) : Core.Check G.1 G.2 e11021 e9 :=
  baseFull (.check_app e11020 e4973 e760 e9 e9 e9 e9 (h15707 s) (.inl rfl) (h61 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4973] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15709 (s : Reads G) : Core.Check G.1 G.2 e11019 e9 :=
  baseFull (.check_pi e1 e11018 e11021 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e11018 0 (by decide)) (h1 s) (.inl rfl) (h15708 s) (.inl rfl) (.limax_zero_r _) ⟨by decide, by decide⟩)

private theorem h15710 (s : Reads G) : Core.Check G.1 G.2 e1807 e9 :=
  baseFull (.check_pi e1 e1806 e11019 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e1806 0 (by decide)) (h1 s) (.inl rfl) (h15709 s) (.inl rfl) (.limax_zero_r _) ⟨by decide, by decide⟩)

private theorem h15784 (s : Reads G) : Core.Check G.1 G.2 e1818 e1817 :=
  baseFull (.check_const 949 0 0 [] e1817 e1817 rfl s.c90 (by lv) ⟨by decide, by decide⟩)

private theorem h15790 (s : Reads G) : Core.Check G.1 G.2 e11073 e760 :=
  baseFull (.check_app e1803 e10770 e1762 e577 e760 e577 e760 (h15705 s) (.inl rfl) (h14998 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10770] rfl e760 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15791 (s : Reads G) : Core.Check G.1 G.2 e11074 e9 :=
  baseFull (.check_app e11073 e4973 e760 e9 e9 e9 e9 (h15790 s) (.inl rfl) (h61 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4973] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15793 (s : Reads G) : Core.Check G.1 G.2 e11051 e1808 :=
  baseFull (.check_lam e577 e11050 e11074 e9 e9 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e10770] rfl e11050 0 (by decide)) (h2468 s) (.inl rfl) (h15791 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15811 (s : Reads G) : Core.Check G.1 G.2 e11052 e11082 :=
  baseFull (.check_app e1818 e11051 e1817 e1808 e1816 e1808 e11082 (h15784 s) (.inl rfl) (h15793 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11051] rfl e1816 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15832 (s : Reads G) : Core.Check G.1 G.2 e11053 e11087 :=
  baseFull (.check_app e11052 e5946 e11082 e577 e11081 e577 e11087 (h15811 s) (.inl rfl) (h2481 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5946] rfl e11081 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15836 (s : Reads G) : Core.Check G.1 G.2 e1824 e749 :=
  baseFull (.check_const 947 0 0 [] e749 e749 rfl s.c52 (by lv) ⟨by decide, by decide⟩)

private theorem h15837 (s : Reads G) : Core.Check G.1 G.2 e11026 e5943 :=
  baseFull (.check_app e1824 e4964 e749 e1 e667 e1 e5943 (h15836 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e667 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15838 (s : Reads G) : Core.Check G.1 G.2 e11054 e5949 :=
  baseFull (.check_app e11026 e4972 e5943 e1 e5942 e1 e5949 (h15837 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e5942 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15839 (s : Reads G) : Core.Check G.1 G.2 e11088 e4973 :=
  baseFull (.check_app e11054 e5951 e5949 e5948 e4973 e5948 e4973 (h15838 s) (.inl rfl) (h4245 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5951] rfl e4973 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15840 (s : Reads G) : Core.Check G.1 G.2 e11056 e5949 :=
  baseFull (.check_lam e5948 e11055 e11088 e4973 e4973 e9 2 Level.zero (by decide) (by exact plugCorrect [e5951] rfl e11055 0 (by decide)) (h2487 s) (.inl rfl) (h15839 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15846 (s : Reads G) : Core.Red G.1 G.2 e11075 e11090 :=
  baseFull (.red_beta e577 e11050 e636 e11090 (by exact plugCorrect [e636] rfl e11050 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15848 (s : Reads G) : Core.Red G.1 G.2 e1803 e1802 :=
  baseFull (.red_delta 159 0 0 [] e1802 e1762 e1802 rfl s.plain88 s.elim88 s.v88 s.c88 (by lv) ⟨by decide, by decide⟩)

private theorem h15849 (s : Reads G) : Core.Red G.1 G.2 e11089 e11091 :=
  baseFull (.red_app e1803 e1802 e636 (h15848 s) ⟨by decide, by decide⟩)

private theorem h15850 (s : Reads G) : Core.Red G.1 G.2 e11090 e11092 :=
  baseFull (.red_app e11089 e11091 e4973 (h15849 s) ⟨by decide, by decide⟩)

private theorem h15859 (s : Reads G) : Core.Red G.1 G.2 e11091 e11097 :=
  baseFull (.red_beta e577 e1801 e636 e11097 (by exact plugCorrect [e636] rfl e1801 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15860 (s : Reads G) : Core.Red G.1 G.2 e11092 e11098 :=
  baseFull (.red_app e11091 e11097 e4973 (h15859 s) ⟨by decide, by decide⟩)

private theorem h15867 (s : Reads G) : Core.Red G.1 G.2 e11098 e11101 :=
  baseFull (.red_beta e9 e11096 e4973 e11101 (by exact plugCorrect [e4973] rfl e11096 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15868 (s : Reads G) : Core.Red G.1 G.2 e11092 e11101 :=
  baseFull (.red_trans e11092 e11098 e11101 (h15860 s) (h15867 s) ⟨by decide, by decide⟩)

private theorem h15887 (s : Reads G) : Core.Red G.1 G.2 e1790 e11111 :=
  baseFull (.red_delta 158 1 0 [(Level.succ Level.zero)] e1789 e1775 e11111 rfl s.plain89 s.elim89 s.v89 s.c89 (by lv) ⟨by decide, by decide⟩)

private theorem h15888 (s : Reads G) : Core.Red G.1 G.2 e1793 e11112 :=
  baseFull (.red_app e1790 e11111 e1792 (h15887 s) ⟨by decide, by decide⟩)

private theorem h15889 (s : Reads G) : Core.Red G.1 G.2 e11093 e11113 :=
  baseFull (.red_app e1793 e11112 e636 (h15888 s) ⟨by decide, by decide⟩)

private theorem h15890 (s : Reads G) : Core.Red G.1 G.2 e11099 e11114 :=
  baseFull (.red_app e11093 e11113 e4973 (h15889 s) ⟨by decide, by decide⟩)

private theorem h15891 (s : Reads G) : Core.Red G.1 G.2 e11100 e11115 :=
  baseFull (.red_app e11099 e11114 e1797 (h15890 s) ⟨by decide, by decide⟩)

private theorem h15892 (s : Reads G) : Core.Red G.1 G.2 e11101 e11116 :=
  baseFull (.red_app e11100 e11115 e1799 (h15891 s) ⟨by decide, by decide⟩)

private theorem h15929 (s : Reads G) : Core.Red G.1 G.2 e11112 e11133 :=
  baseFull (.red_beta e11102 e11110 e1792 e11133 (by exact plugCorrect [e1792] rfl e11110 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15930 (s : Reads G) : Core.Red G.1 G.2 e11113 e11134 :=
  baseFull (.red_app e11112 e11133 e636 (h15929 s) ⟨by decide, by decide⟩)

private theorem h15943 (s : Reads G) : Core.Red G.1 G.2 e11134 e11140 :=
  baseFull (.red_beta e577 e11132 e636 e11140 (by exact plugCorrect [e636] rfl e11132 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15944 (s : Reads G) : Core.Red G.1 G.2 e11113 e11140 :=
  baseFull (.red_trans e11113 e11134 e11140 (h15930 s) (h15943 s) ⟨by decide, by decide⟩)

private theorem h15945 (s : Reads G) : Core.Red G.1 G.2 e11114 e11141 :=
  baseFull (.red_app e11113 e11140 e4973 (h15944 s) ⟨by decide, by decide⟩)

private theorem h15966 (s : Reads G) : Core.Red G.1 G.2 e11141 e11151 :=
  baseFull (.red_beta e9 e11139 e4973 e11151 (by exact plugCorrect [e4973] rfl e11139 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15967 (s : Reads G) : Core.Red G.1 G.2 e11114 e11151 :=
  baseFull (.red_trans e11114 e11141 e11151 (h15945 s) (h15966 s) ⟨by decide, by decide⟩)

private theorem h15968 (s : Reads G) : Core.Red G.1 G.2 e11115 e11152 :=
  baseFull (.red_app e11114 e11151 e1797 (h15967 s) ⟨by decide, by decide⟩)

private theorem h15979 (s : Reads G) : Core.Red G.1 G.2 e11152 e11156 :=
  baseFull (.red_beta e11119 e11150 e1797 e11156 (by exact plugCorrect [e1797] rfl e11150 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15980 (s : Reads G) : Core.Red G.1 G.2 e11115 e11156 :=
  baseFull (.red_trans e11115 e11152 e11156 (h15968 s) (h15979 s) ⟨by decide, by decide⟩)

private theorem h15981 (s : Reads G) : Core.Red G.1 G.2 e11116 e11157 :=
  baseFull (.red_app e11115 e11156 e1799 (h15980 s) ⟨by decide, by decide⟩)

private theorem h15988 (s : Reads G) : Core.Red G.1 G.2 e11157 e11159 :=
  baseFull (.red_beta e11122 e11155 e1799 e11159 (by exact plugCorrect [e1799] rfl e11155 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15989 (s : Reads G) : Core.Red G.1 G.2 e11116 e11159 :=
  baseFull (.red_trans e11116 e11157 e11159 (h15981 s) (h15988 s) ⟨by decide, by decide⟩)

private theorem h15990 (s : Reads G) : Core.Red G.1 G.2 e11144 e11160 :=
  baseFull (.red_app e1543 e9823 e11143 (h12379 s) ⟨by decide, by decide⟩)

private theorem h15991 (s : Reads G) : Core.Red G.1 G.2 e11145 e11161 :=
  baseFull (.red_app e11144 e11160 e636 (h15990 s) ⟨by decide, by decide⟩)

private theorem h15992 (s : Reads G) : Core.Red G.1 G.2 e11154 e11162 :=
  baseFull (.red_app e11145 e11161 e11153 (h15991 s) ⟨by decide, by decide⟩)

private theorem h15993 (s : Reads G) : Core.Red G.1 G.2 e11159 e11163 :=
  baseFull (.red_app e11154 e11162 e11158 (h15992 s) ⟨by decide, by decide⟩)

private theorem h16014 (s : Reads G) : Core.Red G.1 G.2 e11160 e11172 :=
  baseFull (.red_beta e9815 e9822 e11143 e11172 (by exact plugCorrect [e11143] rfl e9822 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16015 (s : Reads G) : Core.Red G.1 G.2 e11161 e11173 :=
  baseFull (.red_app e11160 e11172 e636 (h16014 s) ⟨by decide, by decide⟩)

private theorem h16022 (s : Reads G) : Core.Red G.1 G.2 e11173 e11176 :=
  baseFull (.red_beta e577 e11171 e636 e11176 (by exact plugCorrect [e636] rfl e11171 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16023 (s : Reads G) : Core.Red G.1 G.2 e11161 e11176 :=
  baseFull (.red_trans e11161 e11173 e11176 (h16015 s) (h16022 s) ⟨by decide, by decide⟩)

private theorem h16024 (s : Reads G) : Core.Red G.1 G.2 e11162 e11177 :=
  baseFull (.red_app e11161 e11176 e11153 (h16023 s) ⟨by decide, by decide⟩)

private theorem h16035 (s : Reads G) : Core.Red G.1 G.2 e11177 e11181 :=
  baseFull (.red_beta e11164 e11175 e11153 e11181 (by exact plugCorrect [e11153] rfl e11175 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16036 (s : Reads G) : Core.Red G.1 G.2 e11162 e11181 :=
  baseFull (.red_trans e11162 e11177 e11181 (h16024 s) (h16035 s) ⟨by decide, by decide⟩)

private theorem h16037 (s : Reads G) : Core.Red G.1 G.2 e11163 e11182 :=
  baseFull (.red_app e11162 e11181 e11158 (h16036 s) ⟨by decide, by decide⟩)

private theorem h16044 (s : Reads G) : Core.Red G.1 G.2 e11182 e11184 :=
  baseFull (.red_beta e11165 e11180 e11158 e11184 (by exact plugCorrect [e11158] rfl e11180 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16055 (s : Reads G) : Core.Red G.1 G.2 e11184 e11187 :=
  NatReflectsReduction.dispatchReduced s.bool true (.inl rfl) rfl rfl rfl rfl

private theorem h16064 (s : Reads G) : Core.Red G.1 G.2 e11185 e11189 :=
  baseFull (.red_beta e9815 e9850 e11143 e11189 (by exact plugCorrect [e11143] rfl e9850 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16065 (s : Reads G) : Core.Red G.1 G.2 e11186 e11190 :=
  baseFull (.red_app e11185 e11189 e11153 (h16064 s) ⟨by decide, by decide⟩)

private theorem h16067 (s : Reads G) : Core.Red G.1 G.2 e11190 e11188 :=
  baseFull (.red_beta e11164 e11188 e11153 e11188 (by exact plugCorrect [e11153] rfl e11188 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16068 (s : Reads G) : Core.Red G.1 G.2 e11186 e11188 :=
  baseFull (.red_trans e11186 e11190 e11188 (h16065 s) (h16067 s) ⟨by decide, by decide⟩)

private theorem h16069 (s : Reads G) : Core.Red G.1 G.2 e11187 e11191 :=
  baseFull (.red_app e11186 e11188 e11158 (h16068 s) ⟨by decide, by decide⟩)

private theorem h16070 (s : Reads G) : Core.Red G.1 G.2 e11191 e11158 :=
  baseFull (.red_beta e11165 e5 e11158 e11158 (by exact plugCorrect [e11158] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16071 (s : Reads G) : Core.Red G.1 G.2 e11158 e4973 :=
  baseFull (.red_beta e9 e5 e4973 e4973 (by exact plugCorrect [e4973] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16072 (s : Reads G) : Core.Red G.1 G.2 e11191 e4973 :=
  baseFull (.red_trans e11191 e11158 e4973 (h16070 s) (h16071 s) ⟨by decide, by decide⟩)

private theorem h16073 (s : Reads G) : Core.Red G.1 G.2 e11187 e4973 :=
  baseFull (.red_trans e11187 e11191 e4973 (h16069 s) (h16072 s) ⟨by decide, by decide⟩)

private theorem h16074 (s : Reads G) : Core.Red G.1 G.2 e11184 e4973 :=
  baseFull (.red_trans e11184 e11187 e4973 (h16055 s) (h16073 s) ⟨by decide, by decide⟩)

private theorem h16075 (s : Reads G) : Core.Red G.1 G.2 e11182 e4973 :=
  baseFull (.red_trans e11182 e11184 e4973 (h16044 s) (h16074 s) ⟨by decide, by decide⟩)

private theorem h16076 (s : Reads G) : Core.Red G.1 G.2 e11163 e4973 :=
  baseFull (.red_trans e11163 e11182 e4973 (h16037 s) (h16075 s) ⟨by decide, by decide⟩)

private theorem h16077 (s : Reads G) : Core.DefEq G.1 G.2 e11163 e5089 true :=
  baseFull (.defeq_red e11163 e4973 e5089 true true true (h16076 s) (fun _ => h398 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16078 (s : Reads G) : Core.DefEq G.1 G.2 e11159 e5089 true :=
  baseFull (.defeq_red e11159 e11163 e5089 true true true (h15993 s) (fun _ => h16077 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16079 (s : Reads G) : Core.DefEq G.1 G.2 e11116 e5089 true :=
  baseFull (.defeq_red e11116 e11159 e5089 true true true (h15989 s) (fun _ => h16078 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16080 (s : Reads G) : Core.DefEq G.1 G.2 e11101 e5089 true :=
  baseFull (.defeq_red e11101 e11116 e5089 true true true (h15892 s) (fun _ => h16079 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16081 (s : Reads G) : Core.DefEq G.1 G.2 e5089 e11101 true :=
  baseFull (.defeq_symm e5089 e11101 true true (h16080 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16082 (s : Reads G) : Core.DefEq G.1 G.2 e5101 e11101 true :=
  baseFull (.defeq_red e5101 e5089 e11101 true true true (h391 s) (fun _ => h16081 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16083 (s : Reads G) : Core.DefEq G.1 G.2 e11101 e5101 true :=
  baseFull (.defeq_symm e11101 e5101 true true (h16082 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16084 (s : Reads G) : Core.DefEq G.1 G.2 e11092 e5101 true :=
  baseFull (.defeq_red e11092 e11101 e5101 true true true (h15868 s) (fun _ => h16083 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16085 (s : Reads G) : Core.DefEq G.1 G.2 e5101 e11092 true :=
  baseFull (.defeq_symm e5101 e11092 true true (h16084 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16086 (s : Reads G) : Core.DefEq G.1 G.2 e5096 e11092 true :=
  baseFull (.defeq_red e5096 e5101 e11092 true true true (h381 s) (fun _ => h16085 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16087 (s : Reads G) : Core.DefEq G.1 G.2 e4973 e11092 true :=
  baseFull (.defeq_red e4973 e5096 e11092 true true true (h370 s) (fun _ => h16086 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16088 (s : Reads G) : Core.DefEq G.1 G.2 e11092 e4973 true :=
  baseFull (.defeq_symm e11092 e4973 true true (h16087 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16089 (s : Reads G) : Core.DefEq G.1 G.2 e11090 e4973 true :=
  baseFull (.defeq_red e11090 e11092 e4973 true true true (h15850 s) (fun _ => h16088 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16090 (s : Reads G) : Core.DefEq G.1 G.2 e11075 e4973 true :=
  baseFull (.defeq_red e11075 e11090 e4973 true true true (h15846 s) (fun _ => h16089 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16091 (s : Reads G) : Core.DefEq G.1 G.2 e4973 e11075 true :=
  baseFull (.defeq_symm e4973 e11075 true true (h16090 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16092 (s : Reads G) : Core.DefEq G.1 G.2 e5949 e11083 true :=
  baseFull (.defeq_pi e5948 e5948 e4973 e11075 e4973 e11075 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5951] rfl e4973 0 (by decide)) (by exact plugCorrect [e5951] rfl e11075 0 (by decide)) (fun _ => h16091 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16094 (s : Reads G) : Core.Check G.1 G.2 e11057 e11086 :=
  baseFull (.check_app e11053 e11056 e11087 e11083 e11086 e5949 e11086 (h15832 s) (.inl rfl) (h15840 s) (fun _ => h16092 s) (by exact plugCorrect [e11056] rfl e11086 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16096 (s : Reads G) : Core.Check G.1 G.2 e11058 e9 :=
  baseFull (.check_app e5947 e641 e1808 e577 e9 e577 e9 (h2483 s) (.inl rfl) (h11790 s) (fun h => (h rfl).elim) (by exact plugCorrect [e641] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16112 (s : Reads G) : Core.Check G.1 G.2 e1831 e1695 :=
  baseFull (.check_const 948 0 0 [] e1695 e1695 rfl s.c84 (by lv) ⟨by decide, by decide⟩)

private theorem h16113 (s : Reads G) : Core.Check G.1 G.2 e11032 e10707 :=
  baseFull (.check_app e1831 e4964 e1695 e1 e1694 e1 e10707 (h16112 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1694 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16114 (s : Reads G) : Core.Check G.1 G.2 e11059 e10710 :=
  baseFull (.check_app e11032 e4972 e10707 e1 e10706 e1 e10710 (h16113 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e10706 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16131 (s : Reads G) : Core.Check G.1 G.2 e1834 e11209 :=
  baseFull (.check_const 950 1 0 [Level.zero] e1737 e11209 rfl s.c86 (by lv) ⟨by decide, by decide⟩)

private theorem h16145 (s : Reads G) : Core.Check G.1 G.2 e1835 e11215 :=
  baseFull (.check_app e1834 e761 e11209 e9 e11208 e9 e11215 (h16131 s) (.inl rfl) (h4331 s) (fun h => (h rfl).elim) (by exact plugCorrect [e761] rfl e11208 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16151 (s : Reads G) : Core.Check G.1 G.2 e1836 e11219 :=
  baseFull (.check_app e1835 e636 e11215 e577 e11214 e577 e11219 (h16145 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e11214 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16155 (s : Reads G) : Core.Check G.1 G.2 e1837 e11221 :=
  baseFull (.check_app e1836 e641 e11219 e577 e11218 e577 e11221 (h16151 s) (.inl rfl) (h11790 s) (fun h => (h rfl).elim) (by exact plugCorrect [e641] rfl e11218 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16166 (s : Reads G) : Core.Check G.1 G.2 e1848 e11230 :=
  baseFull (.check_const 172 2 0 [Level.zero,(Level.succ Level.zero)] e1847 e11230 rfl s.c91 (by lv) ⟨by decide, by decide⟩)

private theorem h16177 (s : Reads G) : Core.Check G.1 G.2 e1849 e11237 :=
  baseFull (.check_app e1848 e577 e11230 e0 e11229 e0 e11237 (h16166 s) (.inl rfl) (h2468 s) (fun h => (h rfl).elim) (by exact plugCorrect [e577] rfl e11229 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16199 (s : Reads G) : Core.Check G.1 G.2 e11060 e11246 :=
  baseFull (.check_app e1849 e5946 e11237 e577 e11236 e577 e11246 (h16177 s) (.inl rfl) (h2481 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5946] rfl e11236 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16207 (s : Reads G) : Core.Check G.1 G.2 e11247 e9 :=
  baseFull (.check_app e5947 e10770 e1808 e577 e9 e577 e9 (h2483 s) (.inl rfl) (h14998 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10770] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16210 (s : Reads G) : Core.Check G.1 G.2 e11248 e1808 :=
  baseFull (.check_app e578 e10770 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h14998 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10770] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16211 (s : Reads G) : Core.Check G.1 G.2 e11249 e9 :=
  baseFull (.check_app e11248 e641 e1808 e577 e9 e577 e9 (h16210 s) (.inl rfl) (h11790 s) (fun h => (h rfl).elim) (by exact plugCorrect [e641] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16213 (s : Reads G) : Core.Check G.1 G.2 e11250 e11252 :=
  baseFull (.check_lam e11247 e11249 e11249 e9 e9 e9 3 Level.zero (by decide) (by exact plugCorrect [e11251] rfl e11249 0 (by decide)) (h16207 s) (.inl rfl) (h16211 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h16218 (s : Reads G) : Core.Check G.1 G.2 e11063 e11239 :=
  baseFull (.check_lam e577 e11062 e11250 e11252 e11238 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e10770] rfl e11062 0 (by decide)) (h2468 s) (.inl rfl) (h16213 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h16235 (s : Reads G) : Core.Check G.1 G.2 e11064 e11259 :=
  baseFull (.check_app e11060 e11063 e11246 e11239 e11245 e11239 e11259 (h16199 s) (.inl rfl) (h16218 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11063] rfl e11245 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16236 (s : Reads G) : Core.Check G.1 G.2 e11192 e11058 :=
  baseFull (.check_fvar 2 e11058 ⟨by decide, by decide⟩)

private theorem h16240 (s : Reads G) : Core.Red G.1 G.2 e11253 e11261 :=
  baseFull (.red_beta e577 e11062 e5946 e11261 (by exact plugCorrect [e5946] rfl e11062 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16241 (s : Reads G) : Core.Red G.1 G.2 e11254 e11262 :=
  baseFull (.red_app e11253 e11261 e11241 (h16240 s) ⟨by decide, by decide⟩)

private theorem h16243 (s : Reads G) : Core.Red G.1 G.2 e11262 e11058 :=
  baseFull (.red_beta e11260 e11058 e11241 e11058 (by exact plugCorrect [e11241] rfl e11058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16244 (s : Reads G) : Core.Red G.1 G.2 e11254 e11058 :=
  baseFull (.red_trans e11254 e11262 e11058 (h16241 s) (h16243 s) ⟨by decide, by decide⟩)

private theorem h16247 (s : Reads G) : Core.DefEq G.1 G.2 e11254 e11058 true :=
  baseFull (.defeq_red e11254 e11058 e11058 true true false (h16244 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e5946,e641]) s.elim43 s.plain43) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16248 (s : Reads G) : Core.DefEq G.1 G.2 e11058 e11254 true :=
  baseFull (.defeq_symm e11058 e11254 true true (h16247 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16250 (s : Reads G) : Core.Check G.1 G.2 e11193 e11258 :=
  baseFull (.check_app e11064 e11192 e11259 e11254 e11258 e11058 e11258 (h16235 s) (.inl rfl) (h16236 s) (fun _ => h16248 s) (by exact plugCorrect [e11192] rfl e11258 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16257 (s : Reads G) : Core.Check G.1 G.2 e11194 e11265 :=
  baseFull (.check_app e11193 e636 e11258 e577 e11257 e577 e11265 (h16250 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e11257 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16258 (s : Reads G) : Core.Check G.1 G.2 e11199 e5948 :=
  baseFull (.check_fvar 3 e5948 ⟨by decide, by decide⟩)

private theorem h16261 (s : Reads G) : Core.Check G.1 G.2 e11200 e11266 :=
  baseFull (.check_app e11194 e11199 e11265 e5948 e11264 e5948 e11266 (h16257 s) (.inl rfl) (h16258 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11199] rfl e11264 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16265 (s : Reads G) : Core.Red G.1 G.2 e11263 e11267 :=
  baseFull (.red_beta e577 e11062 e636 e11267 (by exact plugCorrect [e636] rfl e11062 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16266 (s : Reads G) : Core.Red G.1 G.2 e11266 e11268 :=
  baseFull (.red_app e11263 e11267 e11199 (h16265 s) ⟨by decide, by decide⟩)

private theorem h16268 (s : Reads G) : Core.Red G.1 G.2 e11268 e9567 :=
  baseFull (.red_beta e5948 e9567 e11199 e9567 (by exact plugCorrect [e11199] rfl e9567 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16269 (s : Reads G) : Core.Red G.1 G.2 e11266 e9567 :=
  baseFull (.red_trans e11266 e11268 e9567 (h16266 s) (h16268 s) ⟨by decide, by decide⟩)

private theorem h16270 (s : Reads G) : Core.DefEq G.1 G.2 e11266 e9567 true :=
  baseFull (.defeq_red e11266 e9567 e9567 true true false (h16269 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e636,e641]) s.elim43 s.plain43) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16272 (s : Reads G) : Core.Check G.1 G.2 e11201 e11220 :=
  baseFull (.check_app e1837 e11200 e11221 e9567 e11220 e11266 e11220 (h16155 s) (.inl rfl) (h16261 s) (fun _ => h16270 s) (by exact plugCorrect [e11200] rfl e11220 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16274 (s : Reads G) : Core.Check G.1 G.2 e11197 e11269 :=
  baseFull (.check_lam e5948 e11196 e11201 e11220 e11220 e9 3 Level.zero (by decide) (by exact plugCorrect [e11199] rfl e11196 0 (by decide)) (h2487 s) (.inl rfl) (h16272 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h16275 (s : Reads G) : Core.Red G.1 G.2 e10708 e11270 :=
  baseFull (.red_app e764 e763 e5948 (h4344 s) ⟨by decide, by decide⟩)

private theorem h16279 (s : Reads G) : Core.Red G.1 G.2 e11270 e11271 :=
  baseFull (.red_beta e9 e762 e5948 e11271 (by exact plugCorrect [e5948] rfl e762 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16298 (s : Reads G) : Core.Red G.1 G.2 e11202 e11283 :=
  baseFull (.red_delta 951 1 0 [Level.zero] e1727 e1713 e11283 rfl s.plain85 s.elim85 s.v85 s.c85 (by lv) ⟨by decide, by decide⟩)

private theorem h16299 (s : Reads G) : Core.Red G.1 G.2 e11210 e11284 :=
  baseFull (.red_app e11202 e11283 e761 (h16298 s) ⟨by decide, by decide⟩)

private theorem h16300 (s : Reads G) : Core.Red G.1 G.2 e11216 e11285 :=
  baseFull (.red_app e11210 e11284 e636 (h16299 s) ⟨by decide, by decide⟩)

private theorem h16301 (s : Reads G) : Core.Red G.1 G.2 e11220 e11286 :=
  baseFull (.red_app e11216 e11285 e641 (h16300 s) ⟨by decide, by decide⟩)

private theorem h16313 (s : Reads G) : Core.Red G.1 G.2 e11284 e11295 :=
  baseFull (.red_beta e9 e11282 e761 e11295 (by exact plugCorrect [e761] rfl e11282 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16314 (s : Reads G) : Core.Red G.1 G.2 e11285 e11296 :=
  baseFull (.red_app e11284 e11295 e636 (h16313 s) ⟨by decide, by decide⟩)

private theorem h16322 (s : Reads G) : Core.Red G.1 G.2 e11296 e11300 :=
  baseFull (.red_beta e577 e11294 e636 e11300 (by exact plugCorrect [e636] rfl e11294 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16323 (s : Reads G) : Core.Red G.1 G.2 e11285 e11300 :=
  baseFull (.red_trans e11285 e11296 e11300 (h16314 s) (h16322 s) ⟨by decide, by decide⟩)

private theorem h16324 (s : Reads G) : Core.Red G.1 G.2 e11286 e11301 :=
  baseFull (.red_app e11285 e11300 e641 (h16323 s) ⟨by decide, by decide⟩)

private theorem h16336 (s : Reads G) : Core.Red G.1 G.2 e11301 e11308 :=
  baseFull (.red_beta e577 e11299 e641 e11308 (by exact plugCorrect [e641] rfl e11299 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16337 (s : Reads G) : Core.Red G.1 G.2 e11286 e11308 :=
  baseFull (.red_trans e11286 e11301 e11308 (h16324 s) (h16336 s) ⟨by decide, by decide⟩)

private theorem h16338 (s : Reads G) : Core.Red G.1 G.2 e11272 e11309 :=
  baseFull (.red_app e1543 e9823 e1440 (h12379 s) ⟨by decide, by decide⟩)

private theorem h16339 (s : Reads G) : Core.Red G.1 G.2 e11297 e11310 :=
  baseFull (.red_app e11272 e11309 e636 (h16338 s) ⟨by decide, by decide⟩)

private theorem h16340 (s : Reads G) : Core.Red G.1 G.2 e11305 e11311 :=
  baseFull (.red_app e11297 e11310 e11304 (h16339 s) ⟨by decide, by decide⟩)

private theorem h16341 (s : Reads G) : Core.Red G.1 G.2 e11308 e11312 :=
  baseFull (.red_app e11305 e11311 e11307 (h16340 s) ⟨by decide, by decide⟩)

private theorem h16360 (s : Reads G) : Core.Red G.1 G.2 e11309 e11318 :=
  baseFull (.red_beta e9815 e9822 e1440 e11318 (by exact plugCorrect [e1440] rfl e9822 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16361 (s : Reads G) : Core.Red G.1 G.2 e11310 e11319 :=
  baseFull (.red_app e11309 e11318 e636 (h16360 s) ⟨by decide, by decide⟩)

private theorem h16368 (s : Reads G) : Core.Red G.1 G.2 e11319 e11322 :=
  baseFull (.red_beta e577 e11317 e636 e11322 (by exact plugCorrect [e636] rfl e11317 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16369 (s : Reads G) : Core.Red G.1 G.2 e11310 e11322 :=
  baseFull (.red_trans e11310 e11319 e11322 (h16361 s) (h16368 s) ⟨by decide, by decide⟩)

private theorem h16370 (s : Reads G) : Core.Red G.1 G.2 e11311 e11323 :=
  baseFull (.red_app e11310 e11322 e11304 (h16369 s) ⟨by decide, by decide⟩)

private theorem h16381 (s : Reads G) : Core.Red G.1 G.2 e11323 e11327 :=
  baseFull (.red_beta e9891 e11321 e11304 e11327 (by exact plugCorrect [e11304] rfl e11321 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16382 (s : Reads G) : Core.Red G.1 G.2 e11311 e11327 :=
  baseFull (.red_trans e11311 e11323 e11327 (h16370 s) (h16381 s) ⟨by decide, by decide⟩)

private theorem h16383 (s : Reads G) : Core.Red G.1 G.2 e11312 e11328 :=
  baseFull (.red_app e11311 e11327 e11307 (h16382 s) ⟨by decide, by decide⟩)

private theorem h16390 (s : Reads G) : Core.Red G.1 G.2 e11328 e11330 :=
  baseFull (.red_beta e9892 e11326 e11307 e11330 (by exact plugCorrect [e11307] rfl e11326 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16400 (s : Reads G) : Core.Red G.1 G.2 e11330 e11333 :=
  NatReflectsReduction.dispatchReduced s.bool true (.inl rfl) rfl rfl rfl rfl

private theorem h16404 (s : Reads G) : Core.Red G.1 G.2 e11331 e11335 :=
  baseFull (.red_beta e9815 e9850 e1440 e11335 (by exact plugCorrect [e1440] rfl e9850 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16405 (s : Reads G) : Core.Red G.1 G.2 e11332 e11336 :=
  baseFull (.red_app e11331 e11335 e11304 (h16404 s) ⟨by decide, by decide⟩)

private theorem h16407 (s : Reads G) : Core.Red G.1 G.2 e11336 e11334 :=
  baseFull (.red_beta e9891 e11334 e11304 e11334 (by exact plugCorrect [e11304] rfl e11334 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16408 (s : Reads G) : Core.Red G.1 G.2 e11332 e11334 :=
  baseFull (.red_trans e11332 e11336 e11334 (h16405 s) (h16407 s) ⟨by decide, by decide⟩)

private theorem h16409 (s : Reads G) : Core.Red G.1 G.2 e11333 e11337 :=
  baseFull (.red_app e11332 e11334 e11307 (h16408 s) ⟨by decide, by decide⟩)

private theorem h16410 (s : Reads G) : Core.Red G.1 G.2 e11337 e11307 :=
  baseFull (.red_beta e9892 e5 e11307 e11307 (by exact plugCorrect [e11307] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16411 (s : Reads G) : Core.Red G.1 G.2 e11333 e11307 :=
  baseFull (.red_trans e11333 e11337 e11307 (h16409 s) (h16410 s) ⟨by decide, by decide⟩)

private theorem h16412 (s : Reads G) : Core.Red G.1 G.2 e11330 e11307 :=
  baseFull (.red_trans e11330 e11333 e11307 (h16400 s) (h16411 s) ⟨by decide, by decide⟩)

private theorem h16413 (s : Reads G) : Core.Red G.1 G.2 e11328 e11307 :=
  baseFull (.red_trans e11328 e11330 e11307 (h16390 s) (h16412 s) ⟨by decide, by decide⟩)

private theorem h16414 (s : Reads G) : Core.Red G.1 G.2 e11312 e11307 :=
  baseFull (.red_trans e11312 e11328 e11307 (h16383 s) (h16413 s) ⟨by decide, by decide⟩)

private theorem h16415 (s : Reads G) : Core.Red G.1 G.2 e11302 e11338 :=
  baseFull (.red_app e11272 e11309 e641 (h16338 s) ⟨by decide, by decide⟩)

private theorem h16416 (s : Reads G) : Core.Red G.1 G.2 e11306 e11339 :=
  baseFull (.red_app e11302 e11338 e761 (h16415 s) ⟨by decide, by decide⟩)

private theorem h16417 (s : Reads G) : Core.Red G.1 G.2 e11307 e11340 :=
  baseFull (.red_app e11306 e11339 e11287 (h16416 s) ⟨by decide, by decide⟩)

private theorem h16418 (s : Reads G) : Core.Red G.1 G.2 e11338 e11341 :=
  baseFull (.red_app e11309 e11318 e641 (h16360 s) ⟨by decide, by decide⟩)

private theorem h16425 (s : Reads G) : Core.Red G.1 G.2 e11341 e11344 :=
  baseFull (.red_beta e577 e11317 e641 e11344 (by exact plugCorrect [e641] rfl e11317 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16426 (s : Reads G) : Core.Red G.1 G.2 e11338 e11344 :=
  baseFull (.red_trans e11338 e11341 e11344 (h16418 s) (h16425 s) ⟨by decide, by decide⟩)

private theorem h16427 (s : Reads G) : Core.Red G.1 G.2 e11339 e11345 :=
  baseFull (.red_app e11338 e11344 e761 (h16426 s) ⟨by decide, by decide⟩)

private theorem h16435 (s : Reads G) : Core.Red G.1 G.2 e11345 e11348 :=
  baseFull (.red_beta e9891 e11343 e761 e11348 (by exact plugCorrect [e761] rfl e11343 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16436 (s : Reads G) : Core.Red G.1 G.2 e11339 e11348 :=
  baseFull (.red_trans e11339 e11345 e11348 (h16427 s) (h16435 s) ⟨by decide, by decide⟩)

private theorem h16437 (s : Reads G) : Core.Red G.1 G.2 e11340 e11349 :=
  baseFull (.red_app e11339 e11348 e11287 (h16436 s) ⟨by decide, by decide⟩)

private theorem h16444 (s : Reads G) : Core.Red G.1 G.2 e11349 e11351 :=
  baseFull (.red_beta e9892 e11347 e11287 e11351 (by exact plugCorrect [e11287] rfl e11347 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16451 (s : Reads G) : Core.Red G.1 G.2 e11351 e11352 :=
  NatReflectsReduction.dispatchReduced s.bool false (.inl rfl) rfl rfl rfl rfl

private theorem h16452 (s : Reads G) : Core.Red G.1 G.2 e11352 e11353 :=
  baseFull (.red_app e9889 e9896 e11287 (h12562 s) ⟨by decide, by decide⟩)

private theorem h16454 (s : Reads G) : Core.Red G.1 G.2 e11353 e761 :=
  baseFull (.red_beta e9892 e761 e11287 e761 (by exact plugCorrect [e11287] rfl e761 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16455 (s : Reads G) : Core.Red G.1 G.2 e11352 e761 :=
  baseFull (.red_trans e11352 e11353 e761 (h16452 s) (h16454 s) ⟨by decide, by decide⟩)

private theorem h16456 (s : Reads G) : Core.Red G.1 G.2 e11351 e761 :=
  baseFull (.red_trans e11351 e11352 e761 (h16451 s) (h16455 s) ⟨by decide, by decide⟩)

private theorem h16457 (s : Reads G) : Core.Red G.1 G.2 e11349 e761 :=
  baseFull (.red_trans e11349 e11351 e761 (h16444 s) (h16456 s) ⟨by decide, by decide⟩)

private theorem h16458 (s : Reads G) : Core.Red G.1 G.2 e11340 e761 :=
  baseFull (.red_trans e11340 e11349 e761 (h16437 s) (h16457 s) ⟨by decide, by decide⟩)

private theorem h16459 (s : Reads G) : Core.DefEq G.1 G.2 e11340 e761 true :=
  baseFull (.defeq_red e11340 e761 e761 true true false (h16458 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 153 [] []) s.elim55 s.plain55) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16460 (s : Reads G) : Core.DefEq G.1 G.2 e11307 e761 true :=
  baseFull (.defeq_red e11307 e11340 e761 true true true (h16417 s) (fun _ => h16459 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16461 (s : Reads G) : Core.DefEq G.1 G.2 e11312 e761 true :=
  baseFull (.defeq_red e11312 e11307 e761 true true true (h16414 s) (fun _ => h16460 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16462 (s : Reads G) : Core.DefEq G.1 G.2 e11308 e761 true :=
  baseFull (.defeq_red e11308 e11312 e761 true true true (h16341 s) (fun _ => h16461 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16463 (s : Reads G) : Core.DefEq G.1 G.2 e11286 e761 true :=
  baseFull (.defeq_red e11286 e11308 e761 true true true (h16337 s) (fun _ => h16462 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16464 (s : Reads G) : Core.DefEq G.1 G.2 e11220 e761 true :=
  baseFull (.defeq_red e11220 e11286 e761 true true true (h16301 s) (fun _ => h16463 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16465 (s : Reads G) : Core.DefEq G.1 G.2 e761 e11220 true :=
  baseFull (.defeq_symm e761 e11220 true true (h16464 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16466 (s : Reads G) : Core.DefEq G.1 G.2 e11271 e11269 true :=
  baseFull (.defeq_pi e5948 e5948 e761 e11220 e761 e11220 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5951] rfl e761 0 (by decide)) (by exact plugCorrect [e5951] rfl e11220 0 (by decide)) (fun _ => h16465 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16467 (s : Reads G) : Core.DefEq G.1 G.2 e11270 e11269 true :=
  baseFull (.defeq_red e11270 e11271 e11269 true true true (h16279 s) (fun _ => h16466 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16468 (s : Reads G) : Core.DefEq G.1 G.2 e10708 e11269 true :=
  baseFull (.defeq_red e10708 e11270 e11269 true true true (h16275 s) (fun _ => h16467 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16469 (s : Reads G) : Core.DefEq G.1 G.2 e11269 e10708 true :=
  baseFull (.defeq_symm e11269 e10708 true true (h16468 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16471 (s : Reads G) : Core.Check G.1 G.2 e11198 e10709 :=
  baseFull (.check_app e11059 e11197 e10710 e10708 e10709 e11269 e10709 (h16114 s) (.inl rfl) (h16274 s) (fun _ => h16469 s) (by exact plugCorrect [e11197] rfl e10709 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16473 (s : Reads G) : Core.Check G.1 G.2 e11071 e11354 :=
  baseFull (.check_lam e11058 e11070 e11198 e10709 e10709 e9 2 Level.zero (by decide) (by exact plugCorrect [e11192] rfl e11070 0 (by decide)) (h16096 s) (.inl rfl) (h16471 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h16480 (s : Reads G) : Core.Red G.1 G.2 e11077 e11356 :=
  baseFull (.red_beta e577 e11050 e641 e11356 (by exact plugCorrect [e641] rfl e11050 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16481 (s : Reads G) : Core.Red G.1 G.2 e11355 e11357 :=
  baseFull (.red_app e1803 e1802 e641 (h15848 s) ⟨by decide, by decide⟩)

private theorem h16482 (s : Reads G) : Core.Red G.1 G.2 e11356 e11358 :=
  baseFull (.red_app e11355 e11357 e4973 (h16481 s) ⟨by decide, by decide⟩)

private theorem h16492 (s : Reads G) : Core.Red G.1 G.2 e11357 e11363 :=
  baseFull (.red_beta e577 e1801 e641 e11363 (by exact plugCorrect [e641] rfl e1801 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16493 (s : Reads G) : Core.Red G.1 G.2 e11358 e11364 :=
  baseFull (.red_app e11357 e11363 e4973 (h16492 s) ⟨by decide, by decide⟩)

private theorem h16498 (s : Reads G) : Core.Red G.1 G.2 e11364 e11367 :=
  baseFull (.red_beta e9 e11362 e4973 e11367 (by exact plugCorrect [e4973] rfl e11362 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16499 (s : Reads G) : Core.Red G.1 G.2 e11358 e11367 :=
  baseFull (.red_trans e11358 e11364 e11367 (h16493 s) (h16498 s) ⟨by decide, by decide⟩)

private theorem h16500 (s : Reads G) : Core.Red G.1 G.2 e11359 e11368 :=
  baseFull (.red_app e1793 e11112 e641 (h15888 s) ⟨by decide, by decide⟩)

private theorem h16501 (s : Reads G) : Core.Red G.1 G.2 e11365 e11369 :=
  baseFull (.red_app e11359 e11368 e4973 (h16500 s) ⟨by decide, by decide⟩)

private theorem h16502 (s : Reads G) : Core.Red G.1 G.2 e11366 e11370 :=
  baseFull (.red_app e11365 e11369 e1797 (h16501 s) ⟨by decide, by decide⟩)

private theorem h16503 (s : Reads G) : Core.Red G.1 G.2 e11367 e11371 :=
  baseFull (.red_app e11366 e11370 e1799 (h16502 s) ⟨by decide, by decide⟩)

private theorem h16504 (s : Reads G) : Core.Red G.1 G.2 e11368 e11372 :=
  baseFull (.red_app e11112 e11133 e641 (h15929 s) ⟨by decide, by decide⟩)

private theorem h16517 (s : Reads G) : Core.Red G.1 G.2 e11372 e11378 :=
  baseFull (.red_beta e577 e11132 e641 e11378 (by exact plugCorrect [e641] rfl e11132 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16518 (s : Reads G) : Core.Red G.1 G.2 e11368 e11378 :=
  baseFull (.red_trans e11368 e11372 e11378 (h16504 s) (h16517 s) ⟨by decide, by decide⟩)

private theorem h16519 (s : Reads G) : Core.Red G.1 G.2 e11369 e11379 :=
  baseFull (.red_app e11368 e11378 e4973 (h16518 s) ⟨by decide, by decide⟩)

private theorem h16526 (s : Reads G) : Core.Red G.1 G.2 e11379 e11384 :=
  baseFull (.red_beta e9 e11377 e4973 e11384 (by exact plugCorrect [e4973] rfl e11377 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16527 (s : Reads G) : Core.Red G.1 G.2 e11369 e11384 :=
  baseFull (.red_trans e11369 e11379 e11384 (h16519 s) (h16526 s) ⟨by decide, by decide⟩)

private theorem h16528 (s : Reads G) : Core.Red G.1 G.2 e11370 e11385 :=
  baseFull (.red_app e11369 e11384 e1797 (h16527 s) ⟨by decide, by decide⟩)

private theorem h16533 (s : Reads G) : Core.Red G.1 G.2 e11385 e11388 :=
  baseFull (.red_beta e11119 e11383 e1797 e11388 (by exact plugCorrect [e1797] rfl e11383 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16534 (s : Reads G) : Core.Red G.1 G.2 e11370 e11388 :=
  baseFull (.red_trans e11370 e11385 e11388 (h16528 s) (h16533 s) ⟨by decide, by decide⟩)

private theorem h16535 (s : Reads G) : Core.Red G.1 G.2 e11371 e11389 :=
  baseFull (.red_app e11370 e11388 e1799 (h16534 s) ⟨by decide, by decide⟩)

private theorem h16538 (s : Reads G) : Core.Red G.1 G.2 e11389 e11390 :=
  baseFull (.red_beta e11122 e11387 e1799 e11390 (by exact plugCorrect [e1799] rfl e11387 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16539 (s : Reads G) : Core.Red G.1 G.2 e11371 e11390 :=
  baseFull (.red_trans e11371 e11389 e11390 (h16535 s) (h16538 s) ⟨by decide, by decide⟩)

private theorem h16540 (s : Reads G) : Core.Red G.1 G.2 e11380 e11391 :=
  baseFull (.red_app e11144 e11160 e641 (h15990 s) ⟨by decide, by decide⟩)

private theorem h16541 (s : Reads G) : Core.Red G.1 G.2 e11386 e11392 :=
  baseFull (.red_app e11380 e11391 e11153 (h16540 s) ⟨by decide, by decide⟩)

private theorem h16542 (s : Reads G) : Core.Red G.1 G.2 e11390 e11393 :=
  baseFull (.red_app e11386 e11392 e11158 (h16541 s) ⟨by decide, by decide⟩)

private theorem h16543 (s : Reads G) : Core.Red G.1 G.2 e11391 e11394 :=
  baseFull (.red_app e11160 e11172 e641 (h16014 s) ⟨by decide, by decide⟩)

private theorem h16550 (s : Reads G) : Core.Red G.1 G.2 e11394 e11397 :=
  baseFull (.red_beta e577 e11171 e641 e11397 (by exact plugCorrect [e641] rfl e11171 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16551 (s : Reads G) : Core.Red G.1 G.2 e11391 e11397 :=
  baseFull (.red_trans e11391 e11394 e11397 (h16543 s) (h16550 s) ⟨by decide, by decide⟩)

private theorem h16552 (s : Reads G) : Core.Red G.1 G.2 e11392 e11398 :=
  baseFull (.red_app e11391 e11397 e11153 (h16551 s) ⟨by decide, by decide⟩)

private theorem h16556 (s : Reads G) : Core.Red G.1 G.2 e11398 e11400 :=
  baseFull (.red_beta e11164 e11396 e11153 e11400 (by exact plugCorrect [e11153] rfl e11396 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16557 (s : Reads G) : Core.Red G.1 G.2 e11392 e11400 :=
  baseFull (.red_trans e11392 e11398 e11400 (h16552 s) (h16556 s) ⟨by decide, by decide⟩)

private theorem h16558 (s : Reads G) : Core.Red G.1 G.2 e11393 e11401 :=
  baseFull (.red_app e11392 e11400 e11158 (h16557 s) ⟨by decide, by decide⟩)

private theorem h16561 (s : Reads G) : Core.Red G.1 G.2 e11401 e11402 :=
  baseFull (.red_beta e11165 e11399 e11158 e11402 (by exact plugCorrect [e11158] rfl e11399 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16568 (s : Reads G) : Core.Red G.1 G.2 e11402 e11405 :=
  NatReflectsReduction.dispatchReduced s.bool false (.inl rfl) rfl rfl rfl rfl

private theorem h16572 (s : Reads G) : Core.Red G.1 G.2 e11403 e11407 :=
  baseFull (.red_beta e9815 e9877 e11143 e11407 (by exact plugCorrect [e11143] rfl e9877 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16573 (s : Reads G) : Core.Red G.1 G.2 e11404 e11408 :=
  baseFull (.red_app e11403 e11407 e11153 (h16572 s) ⟨by decide, by decide⟩)

private theorem h16575 (s : Reads G) : Core.Red G.1 G.2 e11408 e11409 :=
  baseFull (.red_beta e11164 e11406 e11153 e11409 (by exact plugCorrect [e11153] rfl e11406 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16576 (s : Reads G) : Core.Red G.1 G.2 e11404 e11409 :=
  baseFull (.red_trans e11404 e11408 e11409 (h16573 s) (h16575 s) ⟨by decide, by decide⟩)

private theorem h16577 (s : Reads G) : Core.Red G.1 G.2 e11405 e11410 :=
  baseFull (.red_app e11404 e11409 e11158 (h16576 s) ⟨by decide, by decide⟩)

private theorem h16579 (s : Reads G) : Core.Red G.1 G.2 e11410 e11153 :=
  baseFull (.red_beta e11165 e11153 e11158 e11153 (by exact plugCorrect [e11158] rfl e11153 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16582 (s : Reads G) : Core.Red G.1 G.2 e11153 e10709 :=
  baseFull (.red_beta e9 e1796 e4973 e10709 (by exact plugCorrect [e4973] rfl e1796 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16583 (s : Reads G) : Core.Red G.1 G.2 e11410 e10709 :=
  baseFull (.red_trans e11410 e11153 e10709 (h16579 s) (h16582 s) ⟨by decide, by decide⟩)

private theorem h16584 (s : Reads G) : Core.Red G.1 G.2 e11405 e10709 :=
  baseFull (.red_trans e11405 e11410 e10709 (h16577 s) (h16583 s) ⟨by decide, by decide⟩)

private theorem h16585 (s : Reads G) : Core.Red G.1 G.2 e11402 e10709 :=
  baseFull (.red_trans e11402 e11405 e10709 (h16568 s) (h16584 s) ⟨by decide, by decide⟩)

private theorem h16586 (s : Reads G) : Core.Red G.1 G.2 e11401 e10709 :=
  baseFull (.red_trans e11401 e11402 e10709 (h16561 s) (h16585 s) ⟨by decide, by decide⟩)

private theorem h16587 (s : Reads G) : Core.Red G.1 G.2 e11393 e10709 :=
  baseFull (.red_trans e11393 e11401 e10709 (h16558 s) (h16586 s) ⟨by decide, by decide⟩)

private theorem h16591 (s : Reads G) : Core.DefEq G.1 G.2 e11393 e10709 true :=
  baseFull (.defeq_red e11393 e10709 e10709 true true false (h16587 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 155 [] [e4973]) s.elim54 s.plain54) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16592 (s : Reads G) : Core.DefEq G.1 G.2 e11390 e10709 true :=
  baseFull (.defeq_red e11390 e11393 e10709 true true true (h16542 s) (fun _ => h16591 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16593 (s : Reads G) : Core.DefEq G.1 G.2 e11371 e10709 true :=
  baseFull (.defeq_red e11371 e11390 e10709 true true true (h16539 s) (fun _ => h16592 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16594 (s : Reads G) : Core.DefEq G.1 G.2 e11367 e10709 true :=
  baseFull (.defeq_red e11367 e11371 e10709 true true true (h16503 s) (fun _ => h16593 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16595 (s : Reads G) : Core.DefEq G.1 G.2 e11358 e10709 true :=
  baseFull (.defeq_red e11358 e11367 e10709 true true true (h16499 s) (fun _ => h16594 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16596 (s : Reads G) : Core.DefEq G.1 G.2 e11356 e10709 true :=
  baseFull (.defeq_red e11356 e11358 e10709 true true true (h16482 s) (fun _ => h16595 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16597 (s : Reads G) : Core.DefEq G.1 G.2 e11077 e10709 true :=
  baseFull (.defeq_red e11077 e11356 e10709 true true true (h16480 s) (fun _ => h16596 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16598 (s : Reads G) : Core.DefEq G.1 G.2 e10709 e11077 true :=
  baseFull (.defeq_symm e10709 e11077 true true (h16597 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16599 (s : Reads G) : Core.DefEq G.1 G.2 e11354 e11084 true :=
  baseFull (.defeq_pi e11058 e11058 e10709 e11077 e10709 e11077 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e11192] rfl e10709 0 (by decide)) (by exact plugCorrect [e11192] rfl e11077 0 (by decide)) (fun _ => h16598 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16601 (s : Reads G) : Core.Check G.1 G.2 e11072 e11085 :=
  baseFull (.check_app e11057 e11071 e11086 e11084 e11085 e11354 e11085 (h16094 s) (.inl rfl) (h16473 s) (fun _ => h16599 s) (by exact plugCorrect [e11071] rfl e11085 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16607 (s : Reads G) : Core.Check G.1 G.2 e11049 e11412 :=
  baseFull (.check_lam e1 e11048 e11072 e11085 e11411 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e11048 0 (by decide)) (h1 s) (.inl rfl) (h16601 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h16614 (s : Reads G) : Core.Check G.1 G.2 e1866 e11415 :=
  baseFull (.check_lam e1 e1865 e11049 e11412 e11414 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1865 0 (by decide)) (h1 s) (.inl rfl) (h16607 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h16622 (s : Reads G) : Core.Red G.1 G.2 e11085 e11021 :=
  baseFull (.red_beta e577 e11050 e5946 e11021 (by exact plugCorrect [e5946] rfl e11050 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16627 (s : Reads G) : Core.DefEq G.1 G.2 e11085 e11021 true :=
  baseFull (.defeq_red e11085 e11021 e11021 true true false (h16622 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 159 [] [e5946,e4973]) s.elim88 s.plain88) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16628 (s : Reads G) : Core.DefEq G.1 G.2 e11412 e11019 true :=
  baseFull (.defeq_pi e1 e1 e11411 e11018 e11085 e11021 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e11411 0 (by decide)) (by exact plugCorrect [e4972] rfl e11018 0 (by decide)) (fun _ => h16627 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16629 (s : Reads G) : Core.DefEq G.1 G.2 e11415 e1807 false :=
  baseFull (.defeq_pi e1 e1 e11414 e1806 e11412 e11019 0 true false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e11414 0 (by decide)) (by exact plugCorrect [e4964] rfl e1806 0 (by decide)) (fun _ => h16628 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e1807
def declValue : Expr := e1866
def point (i : Nat) : Point := ⟨i,(ConLeche.natName.str "decLe").str "_proof_1",0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ .zero
    ⟨_,h15710 s,.inl rfl⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h16614 s,.inr (h16629 s)⟩

private def sourceNames : CoreSoundness.Names := ⟨fun i => match i with
  | 0 => ConLeche.natName
  | 15 => ConLeche.boolName
  | 16 => ConLeche.boolName.str "false"
  | 17 => ConLeche.boolName.str "true"
  | 21 => ConLeche.natBleName
  | 74 => (ConLeche.Name.str .anonymous "LE").str "le"
  | 75 => .str .anonymous "instLENat"
  | 153 => .str .anonymous "False"
  | 155 => .str .anonymous "Not"
  | 159 => ConLeche.boolName.str "Reflects"
  | 170 => ConLeche.eqName
  | 172 => ConLeche.eqName.str "rec"
  | 947 => ConLeche.natName.str "le_of_ble_eq_true"
  | 948 => ConLeche.natName.str "not_le_of_not_ble_eq_true"
  | 949 => ConLeche.natName.str "decEq" |>.str "match_1"
  | 950 => ConLeche.boolName.str "noConfusion"
  | _ => .num .anonymous i,.num .anonymous⟩

example :
    ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 176).name) =
      some (inputPoint sourceNames (point 176)) := by decide

end VLean.TermAdmission.NatRealDecLe
