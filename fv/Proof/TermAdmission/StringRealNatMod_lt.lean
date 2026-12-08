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

namespace VLean.TermAdmission.StringRealNatMod_lt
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


private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e17 : Expr := (Expr.const 79 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e40 : Expr := (Expr.const 80 [])
private abbrev e41 : Expr := (Expr.app e18 e40)
private abbrev e54 : Expr := (Expr.const 31 [Level.zero])
private abbrev e55 : Expr := (Expr.app e54 e1)
private abbrev e56 : Expr := (Expr.natLit 0)
private abbrev e57 : Expr := (Expr.app e55 e56)
private abbrev e72 : Expr := (Expr.const 32 [])
private abbrev e73 : Expr := (Expr.app e72 e56)
private abbrev e74 : Expr := (Expr.app e57 e73)
private abbrev e75 : Expr := (Expr.app e41 e74)
private abbrev e32 : Expr := (Expr.const 2 [])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e76 : Expr := (Expr.app e32 e5)
private abbrev e77 : Expr := (Expr.app e75 e76)
private abbrev e78 : Expr := (Expr.pi e1 e77)
private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e4 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e6 : Expr := (Expr.app e4 e5)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e12 : Expr := (Expr.pi e6 e11)
private abbrev e13 : Expr := (Expr.pi e2 e12)
private abbrev e19 : Expr := (Expr.const 76 [Level.zero])
private abbrev e20 : Expr := (Expr.app e19 e1)
private abbrev e31 : Expr := (Expr.pi e1 e1)
private abbrev e44 : Expr := (Expr.const 28 [(Level.param 0)])
private abbrev e45 : Expr := (Expr.app e44 e7)
private abbrev e46 : Expr := (Expr.app e45 e5)
private abbrev e47 : Expr := (Expr.pi e46 e8)
private abbrev e48 : Expr := (Expr.pi e1 e47)
private abbrev e49 : Expr := (Expr.pi e2 e48)
private abbrev e58 : Expr := (Expr.const 28 [Level.zero])
private abbrev e59 : Expr := (Expr.app e58 e1)
private abbrev e60 : Expr := (Expr.app e59 e5)
private abbrev e61 : Expr := (Expr.pi e1 e60)
private abbrev e79 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e80 : Expr := (Expr.app e79 e5)
private abbrev e81 : Expr := (Expr.pi e80 e11)
private abbrev e82 : Expr := (Expr.pi e2 e81)
private abbrev e88 : Expr := (Expr.const 71 [Level.zero])
private abbrev e89 : Expr := (Expr.app e88 e1)
private abbrev e116 : Expr := (Expr.pi e9 e0)
private abbrev e122 : Expr := (Expr.const 15 [])
private abbrev e119 : Expr := (Expr.sort (Level.param 0))
private abbrev e144 : Expr := (Expr.pi e122 e119)
private abbrev e128 : Expr := (Expr.const 16 [])
private abbrev e145 : Expr := (Expr.app e7 e128)
private abbrev e133 : Expr := (Expr.const 17 [])
private abbrev e146 : Expr := (Expr.app e8 e133)
private abbrev e127 : Expr := (Expr.bvar 3)
private abbrev e147 : Expr := (Expr.app e127 e8)
private abbrev e148 : Expr := (Expr.pi e146 e147)
private abbrev e149 : Expr := (Expr.pi e145 e148)
private abbrev e150 : Expr := (Expr.pi e122 e149)
private abbrev e151 : Expr := (Expr.pi e144 e150)
private abbrev e123 : Expr := (Expr.pi e9 e9)
private abbrev e117 : Expr := (Expr.const 162 [])
private abbrev e86 : Expr := (Expr.const 74 [Level.zero])
private abbrev e87 : Expr := (Expr.app e86 e1)
private abbrev e96 : Expr := (Expr.const 75 [])
private abbrev e97 : Expr := (Expr.app e87 e96)
private abbrev e246 : Expr := (Expr.app e97 e5)
private abbrev e33 : Expr := (Expr.app e32 e7)
private abbrev e247 : Expr := (Expr.app e246 e33)
private abbrev e248 : Expr := (Expr.app e117 e247)
private abbrev e249 : Expr := (Expr.pi e248 e9)
private abbrev e98 : Expr := (Expr.app e97 e7)
private abbrev e100 : Expr := (Expr.app e32 e8)
private abbrev e250 : Expr := (Expr.app e98 e100)
private abbrev e251 : Expr := (Expr.app e117 e250)
private abbrev e252 : Expr := (Expr.app e97 e8)
private abbrev e253 : Expr := (Expr.app e32 e127)
private abbrev e254 : Expr := (Expr.app e252 e253)
private abbrev e209 : Expr := (Expr.const 163 [])
private abbrev e255 : Expr := (Expr.app e97 e127)
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e256 : Expr := (Expr.app e32 e132)
private abbrev e257 : Expr := (Expr.app e255 e256)
private abbrev e258 : Expr := (Expr.app e209 e257)
private abbrev e259 : Expr := (Expr.app e258 e133)
private abbrev e260 : Expr := (Expr.app e259 e5)
private abbrev e261 : Expr := (Expr.app e8 e260)
private abbrev e262 : Expr := (Expr.pi e254 e261)
private abbrev e193 : Expr := (Expr.const 155 [])
private abbrev e263 : Expr := (Expr.app e193 e257)
private abbrev e264 : Expr := (Expr.app e97 e132)
private abbrev e169 : Expr := (Expr.bvar 5)
private abbrev e265 : Expr := (Expr.app e32 e169)
private abbrev e266 : Expr := (Expr.app e264 e265)
private abbrev e267 : Expr := (Expr.app e209 e266)
private abbrev e268 : Expr := (Expr.app e267 e128)
private abbrev e269 : Expr := (Expr.app e268 e5)
private abbrev e270 : Expr := (Expr.app e127 e269)
private abbrev e271 : Expr := (Expr.pi e263 e270)
private abbrev e272 : Expr := (Expr.pi e271 e147)
private abbrev e273 : Expr := (Expr.pi e262 e272)
private abbrev e274 : Expr := (Expr.pi e251 e273)
private abbrev e275 : Expr := (Expr.pi e249 e274)
private abbrev e276 : Expr := (Expr.pi e1 e275)
private abbrev e277 : Expr := (Expr.pi e1 e276)
private abbrev e621 : Expr := (Expr.pi e1 e119)
private abbrev e612 : Expr := (Expr.const 1 [])
private abbrev e622 : Expr := (Expr.app e7 e612)
private abbrev e615 : Expr := (Expr.app e127 e76)
private abbrev e616 : Expr := (Expr.pi e1 e615)
private abbrev e617 : Expr := (Expr.pi e616 e147)
private abbrev e623 : Expr := (Expr.pi e622 e617)
private abbrev e624 : Expr := (Expr.pi e1 e623)
private abbrev e625 : Expr := (Expr.pi e621 e624)
private abbrev e1103 : Expr := (Expr.pi e119 e119)
private abbrev e1180 : Expr := (Expr.const 10 [(Level.param 0)])
private abbrev e1181 : Expr := (Expr.app e1180 e8)
private abbrev e1182 : Expr := (Expr.app e1181 e5)
private abbrev e949 : Expr := (Expr.app e127 e7)
private abbrev e1183 : Expr := (Expr.pi e1182 e949)
private abbrev e1184 : Expr := (Expr.pi e1 e1183)
private abbrev e216 : Expr := (Expr.app e8 e7)
private abbrev e1185 : Expr := (Expr.pi e1184 e216)
private abbrev e1186 : Expr := (Expr.pi e1 e1185)
private abbrev e1187 : Expr := (Expr.pi e621 e1186)
private abbrev e948 : Expr := (Expr.const 7 [(Level.param 0),(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e1188 : Expr := (Expr.app e948 e216)
private abbrev e1189 : Expr := (Expr.app e1181 e7)
private abbrev e1190 : Expr := (Expr.app e1188 e1189)
private abbrev e1191 : Expr := (Expr.pi e1184 e1190)
private abbrev e1192 : Expr := (Expr.pi e1 e1191)
private abbrev e1193 : Expr := (Expr.pi e621 e1192)
private abbrev e99 : Expr := (Expr.app e98 e5)
private abbrev e1465 : Expr := (Expr.app e193 e99)
private abbrev e658 : Expr := (Expr.app e41 e7)
private abbrev e747 : Expr := (Expr.app e658 e8)
private abbrev e1466 : Expr := (Expr.pi e1465 e747)
private abbrev e1467 : Expr := (Expr.pi e1 e1466)
private abbrev e1468 : Expr := (Expr.pi e1 e1467)
private abbrev e194 : Expr := (Expr.app e193 e5)
private abbrev e121 : Expr := (Expr.app e117 e7)
private abbrev e1481 : Expr := (Expr.pi e194 e121)
private abbrev e1482 : Expr := (Expr.pi e9 e1481)
private abbrev e118 : Expr := (Expr.app e117 e5)
private abbrev e1675 : Expr := (Expr.pi e7 e127)
private abbrev e586 : Expr := (Expr.app e193 e8)
private abbrev e1676 : Expr := (Expr.pi e586 e132)
private abbrev e1677 : Expr := (Expr.pi e1676 e132)
private abbrev e1678 : Expr := (Expr.pi e1675 e1677)
private abbrev e1679 : Expr := (Expr.pi e118 e1678)
private abbrev e1680 : Expr := (Expr.pi e9 e1679)
private abbrev e1681 : Expr := (Expr.pi e119 e1680)
private abbrev e1685 : Expr := (Expr.pi e118 e122)
private abbrev e1686 : Expr := (Expr.pi e9 e1685)
private abbrev e399 : Expr := (Expr.app e117 e99)
private abbrev e1715 : Expr := (Expr.pi e1 e399)
private abbrev e1716 : Expr := (Expr.pi e1 e1715)
private abbrev e1598 : Expr := (Expr.pi e1 e122)
private abbrev e1599 : Expr := (Expr.pi e1 e1598)
private abbrev e1248 : Expr := (Expr.const 10 [(Level.succ Level.zero)])
private abbrev e1718 : Expr := (Expr.lam e1 e1598)
private abbrev e1721 : Expr := (Expr.app e1248 e1718)
private abbrev e1722 : Expr := (Expr.app e1721 e5)
private abbrev e1723 : Expr := (Expr.pi e1722 e1598)
private abbrev e1724 : Expr := (Expr.pi e1 e1723)
private abbrev e1253 : Expr := (Expr.pi e1 e621)
private abbrev e1725 : Expr := (Expr.app e127 e612)
private abbrev e1726 : Expr := (Expr.app e1725 e5)
private abbrev e1727 : Expr := (Expr.pi e1 e1726)
private abbrev e1728 : Expr := (Expr.app e132 e76)
private abbrev e1729 : Expr := (Expr.app e1728 e612)
private abbrev e1730 : Expr := (Expr.pi e1 e1729)
private abbrev e286 : Expr := (Expr.bvar 6)
private abbrev e1731 : Expr := (Expr.app e286 e33)
private abbrev e1732 : Expr := (Expr.app e1731 e76)
private abbrev e1733 : Expr := (Expr.pi e1 e1732)
private abbrev e1734 : Expr := (Expr.pi e1 e1733)
private abbrev e1265 : Expr := (Expr.app e169 e132)
private abbrev e1735 : Expr := (Expr.app e1265 e127)
private abbrev e1736 : Expr := (Expr.pi e1734 e1735)
private abbrev e1737 : Expr := (Expr.pi e1730 e1736)
private abbrev e1738 : Expr := (Expr.pi e1727 e1737)
private abbrev e1739 : Expr := (Expr.pi e1 e1738)
private abbrev e1740 : Expr := (Expr.pi e1 e1739)
private abbrev e1741 : Expr := (Expr.pi e1253 e1740)
private abbrev e330 : Expr := (Expr.app e75 e5)
private abbrev e2048 : Expr := (Expr.const 136 [])
private abbrev e2049 : Expr := (Expr.app e2048 e8)
private abbrev e2050 : Expr := (Expr.app e2049 e7)
private abbrev e2051 : Expr := (Expr.app e41 e2050)
private abbrev e2052 : Expr := (Expr.app e2051 e7)
private abbrev e2053 : Expr := (Expr.pi e330 e2052)
private abbrev e2054 : Expr := (Expr.pi e1 e2053)
private abbrev e2055 : Expr := (Expr.pi e1 e2054)
private abbrev e1179 : Expr := (Expr.pi e1 e31)
private abbrev e659 : Expr := (Expr.app e658 e5)
private abbrev e2021 : Expr := (Expr.app e117 e659)
private abbrev e2022 : Expr := (Expr.pi e1 e2021)
private abbrev e2023 : Expr := (Expr.pi e1 e2022)
private abbrev e1102 : Expr := (Expr.sort (Level.succ (Level.param 1)))
private abbrev e1105 : Expr := (Expr.const 81 [(Level.succ (Level.succ (Level.param 2)))])
private abbrev e1106 : Expr := (Expr.sort (Level.succ (Level.param 2)))
private abbrev e1107 : Expr := (Expr.app e1105 e1106)
private abbrev e2116 : Expr := (Expr.const 305 [(Level.param 0),(Level.param 1),(Level.param 2)])
private abbrev e2117 : Expr := (Expr.app e2116 e8)
private abbrev e2118 : Expr := (Expr.app e2117 e7)
private abbrev e2119 : Expr := (Expr.app e2118 e5)
private abbrev e548 : Expr := (Expr.pi e127 e127)
private abbrev e1116 : Expr := (Expr.pi e127 e548)
private abbrev e2120 : Expr := (Expr.pi e2119 e1116)
private abbrev e2121 : Expr := (Expr.pi e1107 e2120)
private abbrev e2122 : Expr := (Expr.pi e1102 e2121)
private abbrev e2123 : Expr := (Expr.pi e2 e2122)
private abbrev e2133 : Expr := (Expr.const 300 [(Level.param 0)])
private abbrev e2134 : Expr := (Expr.app e2133 e5)
private abbrev e2135 : Expr := (Expr.const 305 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e2136 : Expr := (Expr.app e2135 e7)
private abbrev e2137 : Expr := (Expr.app e2136 e7)
private abbrev e2138 : Expr := (Expr.app e2137 e7)
private abbrev e2139 : Expr := (Expr.pi e2134 e2138)
private abbrev e2140 : Expr := (Expr.pi e2 e2139)
private abbrev e1151 : Expr := (Expr.pi e8 e127)
private abbrev e1152 : Expr := (Expr.pi e7 e1151)
private abbrev e2152 : Expr := (Expr.pi e2134 e1152)
private abbrev e2153 : Expr := (Expr.pi e2 e2152)
private abbrev e2169 : Expr := (Expr.const 300 [Level.zero])
private abbrev e2170 : Expr := (Expr.app e2169 e1)
private abbrev e2176 : Expr := (Expr.app e127 e74)
private abbrev e2177 : Expr := (Expr.app e2176 e5)
private abbrev e2178 : Expr := (Expr.pi e1 e2177)
private abbrev e736 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e737 : Expr := (Expr.app e736 e1)
private abbrev e744 : Expr := (Expr.app e737 e7)
private abbrev e2179 : Expr := (Expr.app e744 e76)
private abbrev e291 : Expr := (Expr.bvar 7)
private abbrev e2187 : Expr := (Expr.const 1138 [(Level.succ Level.zero)])
private abbrev e2188 : Expr := (Expr.app e2187 e1)
private abbrev e2189 : Expr := (Expr.app e2188 e127)
private abbrev e2190 : Expr := (Expr.app e2189 e100)
private abbrev e2191 : Expr := (Expr.app e2190 e7)
private abbrev e2192 : Expr := (Expr.app e291 e2191)
private abbrev e2193 : Expr := (Expr.app e2192 e5)
private abbrev e2194 : Expr := (Expr.pi e1 e2193)
private abbrev e2195 : Expr := (Expr.pi e2179 e2194)
private abbrev e2196 : Expr := (Expr.pi e1 e2195)
private abbrev e2197 : Expr := (Expr.pi e1 e2196)
private abbrev e137 : Expr := (Expr.app e132 e127)
private abbrev e138 : Expr := (Expr.app e137 e8)
private abbrev e2198 : Expr := (Expr.pi e2197 e138)
private abbrev e2199 : Expr := (Expr.pi e2178 e2198)
private abbrev e2200 : Expr := (Expr.pi e1 e2199)
private abbrev e2201 : Expr := (Expr.pi e1 e2200)
private abbrev e2202 : Expr := (Expr.pi e1253 e2201)
private abbrev e2227 : Expr := (Expr.pi e127 e132)
private abbrev e2228 : Expr := (Expr.pi e8 e2227)
private abbrev e2229 : Expr := (Expr.pi e118 e2228)
private abbrev e2230 : Expr := (Expr.pi e9 e2229)
private abbrev e2231 : Expr := (Expr.pi e119 e2230)
private abbrev e2276 : Expr := (Expr.pi e330 e9)
private abbrev e2277 : Expr := (Expr.pi e1 e2276)
private abbrev e2278 : Expr := (Expr.pi e1 e2277)
private abbrev e2279 : Expr := (Expr.app e169 e74)
private abbrev e2280 : Expr := (Expr.app e2279 e33)
private abbrev e2281 : Expr := (Expr.app e2280 e5)
private abbrev e2282 : Expr := (Expr.pi e77 e2281)
private abbrev e2283 : Expr := (Expr.pi e1 e2282)
private abbrev e2284 : Expr := (Expr.app e291 e100)
private abbrev e2285 : Expr := (Expr.app e2284 e7)
private abbrev e2286 : Expr := (Expr.app e2285 e5)
private abbrev e2287 : Expr := (Expr.pi e330 e2286)
private abbrev e2288 : Expr := (Expr.pi e1 e2287)
private abbrev e2289 : Expr := (Expr.pi e1 e2288)
private abbrev e2290 : Expr := (Expr.app e1735 e8)
private abbrev e2291 : Expr := (Expr.pi e2289 e2290)
private abbrev e2292 : Expr := (Expr.pi e2283 e2291)
private abbrev e2293 : Expr := (Expr.pi e330 e2292)
private abbrev e2294 : Expr := (Expr.pi e1 e2293)
private abbrev e2295 : Expr := (Expr.pi e1 e2294)
private abbrev e2296 : Expr := (Expr.pi e2278 e2295)
private abbrev e14 : Expr := (Expr.proj 76 0 e5)
private abbrev e15 : Expr := (Expr.lam e6 e14)
private abbrev e16 : Expr := (Expr.lam e2 e15)
private abbrev e26 : Expr := (Expr.const 77 [Level.zero])
private abbrev e27 : Expr := (Expr.app e26 e1)
private abbrev e38 : Expr := (Expr.const 70 [])
private abbrev e39 : Expr := (Expr.app e27 e38)
private abbrev e50 : Expr := (Expr.proj 28 0 e5)
private abbrev e51 : Expr := (Expr.lam e46 e50)
private abbrev e52 : Expr := (Expr.lam e1 e51)
private abbrev e53 : Expr := (Expr.lam e2 e52)
private abbrev e67 : Expr := (Expr.const 29 [Level.zero])
private abbrev e68 : Expr := (Expr.app e67 e1)
private abbrev e69 : Expr := (Expr.app e68 e5)
private abbrev e70 : Expr := (Expr.app e69 e5)
private abbrev e71 : Expr := (Expr.lam e1 e70)
private abbrev e83 : Expr := (Expr.proj 71 0 e5)
private abbrev e84 : Expr := (Expr.lam e80 e83)
private abbrev e85 : Expr := (Expr.lam e2 e84)
private abbrev e93 : Expr := (Expr.const 72 [Level.zero])
private abbrev e94 : Expr := (Expr.app e93 e1)
private abbrev e30 : Expr := (Expr.const 65 [])
private abbrev e95 : Expr := (Expr.app e94 e30)
private abbrev e159 : Expr := (Expr.const 18 [(Level.param 0)])
private abbrev e160 : Expr := (Expr.app e159 e127)
private abbrev e161 : Expr := (Expr.app e160 e7)
private abbrev e162 : Expr := (Expr.app e161 e5)
private abbrev e163 : Expr := (Expr.app e162 e8)
private abbrev e164 : Expr := (Expr.lam e146 e163)
private abbrev e165 : Expr := (Expr.lam e145 e164)
private abbrev e166 : Expr := (Expr.lam e122 e165)
private abbrev e167 : Expr := (Expr.lam e144 e166)
private abbrev e634 : Expr := (Expr.const 3 [(Level.param 0)])
private abbrev e635 : Expr := (Expr.app e634 e127)
private abbrev e636 : Expr := (Expr.app e635 e7)
private abbrev e281 : Expr := (Expr.app e132 e5)
private abbrev e637 : Expr := (Expr.lam e281 e216)
private abbrev e638 : Expr := (Expr.lam e1 e637)
private abbrev e639 : Expr := (Expr.app e636 e638)
private abbrev e640 : Expr := (Expr.app e639 e8)
private abbrev e641 : Expr := (Expr.lam e616 e640)
private abbrev e642 : Expr := (Expr.lam e622 e641)
private abbrev e643 : Expr := (Expr.lam e1 e642)
private abbrev e644 : Expr := (Expr.lam e621 e643)
private abbrev e1104 : Expr := (Expr.lam e119 e5)
private abbrev e1236 : Expr := (Expr.const 13 [(Level.param 0)])
private abbrev e1237 : Expr := (Expr.app e1236 e8)
private abbrev e1238 : Expr := (Expr.app e1237 e7)
private abbrev e1239 : Expr := (Expr.app e1238 e5)
private abbrev e1240 : Expr := (Expr.proj 7 0 e1239)
private abbrev e1241 : Expr := (Expr.lam e1184 e1240)
private abbrev e1242 : Expr := (Expr.lam e1 e1241)
private abbrev e1243 : Expr := (Expr.lam e621 e1242)
private abbrev e1194 : Expr := (Expr.const 3 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e154 : Expr := (Expr.app e127 e5)
private abbrev e1195 : Expr := (Expr.app e948 e154)
private abbrev e1196 : Expr := (Expr.app e1180 e127)
private abbrev e1197 : Expr := (Expr.app e1196 e5)
private abbrev e1198 : Expr := (Expr.app e1195 e1197)
private abbrev e1199 : Expr := (Expr.lam e1 e1198)
private abbrev e1200 : Expr := (Expr.app e1194 e1199)
private abbrev e1208 : Expr := (Expr.const 8 [(Level.param 0),(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e613 : Expr := (Expr.app e8 e612)
private abbrev e1209 : Expr := (Expr.app e1208 e613)
private abbrev e942 : Expr := (Expr.const 4 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e1210 : Expr := (Expr.app e1209 e942)
private abbrev e626 : Expr := (Expr.app e5 e612)
private abbrev e1212 : Expr := (Expr.const 5 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e1213 : Expr := (Expr.app e626 e1212)
private abbrev e1214 : Expr := (Expr.app e1210 e1213)
private abbrev e1215 : Expr := (Expr.app e1214 e1212)
private abbrev e1216 : Expr := (Expr.app e1200 e1215)
private abbrev e1217 : Expr := (Expr.app e132 e33)
private abbrev e1218 : Expr := (Expr.app e1208 e1217)
private abbrev e1219 : Expr := (Expr.app e132 e7)
private abbrev e1220 : Expr := (Expr.app e948 e1219)
private abbrev e1221 : Expr := (Expr.app e1180 e132)
private abbrev e1222 : Expr := (Expr.app e1221 e7)
private abbrev e1223 : Expr := (Expr.app e1220 e1222)
private abbrev e1224 : Expr := (Expr.app e1218 e1223)
private abbrev e1225 : Expr := (Expr.app e8 e33)
private abbrev e1226 : Expr := (Expr.app e1225 e5)
private abbrev e1227 : Expr := (Expr.app e1224 e1226)
private abbrev e1228 : Expr := (Expr.app e1227 e5)
private abbrev e1229 : Expr := (Expr.lam e1198 e1228)
private abbrev e1230 : Expr := (Expr.lam e1 e1229)
private abbrev e1231 : Expr := (Expr.app e1216 e1230)
private abbrev e1232 : Expr := (Expr.app e1231 e7)
private abbrev e1233 : Expr := (Expr.lam e1184 e1232)
private abbrev e1234 : Expr := (Expr.lam e1 e1233)
private abbrev e1235 : Expr := (Expr.lam e621 e1234)
private abbrev e461 : Expr := (Expr.app e209 e7)
private abbrev e1483 : Expr := (Expr.app e461 e128)
private abbrev e1484 : Expr := (Expr.app e1483 e5)
private abbrev e1485 : Expr := (Expr.lam e194 e1484)
private abbrev e1486 : Expr := (Expr.lam e9 e1485)
private abbrev e168 : Expr := (Expr.const 157 [(Level.param 0)])
private abbrev e201 : Expr := (Expr.const 159 [])
private abbrev e202 : Expr := (Expr.app e201 e5)
private abbrev e236 : Expr := (Expr.app e202 e132)
private abbrev e1682 : Expr := (Expr.pi e236 e286)
private abbrev e1683 : Expr := (Expr.lam e122 e1682)
private abbrev e1684 : Expr := (Expr.app e168 e1683)
private abbrev e1690 : Expr := (Expr.const 165 [])
private abbrev e1691 : Expr := (Expr.app e1690 e127)
private abbrev e1692 : Expr := (Expr.app e1691 e8)
private abbrev e1693 : Expr := (Expr.app e1684 e1692)
private abbrev e1694 : Expr := (Expr.app e1693 e5)
private abbrev e1695 : Expr := (Expr.app e1694 e7)
private abbrev e1702 : Expr := (Expr.const 182 [])
private abbrev e1703 : Expr := (Expr.app e1702 e127)
private abbrev e1704 : Expr := (Expr.app e1703 e8)
private abbrev e1705 : Expr := (Expr.app e1695 e1704)
private abbrev e1706 : Expr := (Expr.lam e1676 e1705)
private abbrev e1707 : Expr := (Expr.lam e1675 e1706)
private abbrev e1708 : Expr := (Expr.lam e118 e1707)
private abbrev e1709 : Expr := (Expr.lam e9 e1708)
private abbrev e1710 : Expr := (Expr.lam e119 e1709)
private abbrev e1687 : Expr := (Expr.proj 162 0 e5)
private abbrev e1688 : Expr := (Expr.lam e118 e1687)
private abbrev e1689 : Expr := (Expr.lam e9 e1688)
private abbrev e1717 : Expr := (Expr.app e209 e99)
private abbrev e1794 : Expr := (Expr.const 21 [])
private abbrev e1795 : Expr := (Expr.app e1794 e7)
private abbrev e1796 : Expr := (Expr.app e1795 e5)
private abbrev e1797 : Expr := (Expr.app e1717 e1796)
private abbrev e1802 : Expr := (Expr.const 176 [])
private abbrev e1803 : Expr := (Expr.app e1802 e7)
private abbrev e1804 : Expr := (Expr.app e1803 e5)
private abbrev e1805 : Expr := (Expr.app e1797 e1804)
private abbrev e1806 : Expr := (Expr.lam e1 e1805)
private abbrev e1807 : Expr := (Expr.lam e1 e1806)
private abbrev e1244 : Expr := (Expr.const 14 [(Level.succ Level.zero)])
private abbrev e1719 : Expr := (Expr.app e1244 e1718)
private abbrev e1720 : Expr := (Expr.app e1719 e7)
private abbrev e1789 : Expr := (Expr.const 20 [])
private abbrev e1790 : Expr := (Expr.app e1720 e1789)
private abbrev e1791 : Expr := (Expr.app e1790 e5)
private abbrev e1792 : Expr := (Expr.lam e1 e1791)
private abbrev e1793 : Expr := (Expr.lam e1 e1792)
private abbrev e1763 : Expr := (Expr.const 19 [(Level.succ Level.zero)])
private abbrev e1764 : Expr := (Expr.app e1721 e7)
private abbrev e1765 : Expr := (Expr.pi e1764 e122)
private abbrev e1766 : Expr := (Expr.lam e1 e1765)
private abbrev e1767 : Expr := (Expr.lam e1 e1766)
private abbrev e1768 : Expr := (Expr.app e1763 e1767)
private abbrev e1769 : Expr := (Expr.app e1768 e8)
private abbrev e1770 : Expr := (Expr.app e1769 e5)
private abbrev e1771 : Expr := (Expr.app e1721 e612)
private abbrev e1772 : Expr := (Expr.lam e1771 e133)
private abbrev e1773 : Expr := (Expr.lam e1 e1772)
private abbrev e1774 : Expr := (Expr.app e1770 e1773)
private abbrev e1775 : Expr := (Expr.app e1721 e76)
private abbrev e1776 : Expr := (Expr.lam e1775 e128)
private abbrev e1777 : Expr := (Expr.lam e1 e1776)
private abbrev e1778 : Expr := (Expr.app e1774 e1777)
private abbrev e1779 : Expr := (Expr.app e1721 e33)
private abbrev e1293 : Expr := (Expr.proj 7 0 e5)
private abbrev e1780 : Expr := (Expr.app e1293 e7)
private abbrev e1781 : Expr := (Expr.lam e1779 e1780)
private abbrev e1782 : Expr := (Expr.lam e1 e1781)
private abbrev e1783 : Expr := (Expr.lam e1 e1782)
private abbrev e1784 : Expr := (Expr.app e1778 e1783)
private abbrev e1785 : Expr := (Expr.app e1784 e7)
private abbrev e1786 : Expr := (Expr.lam e1 e1785)
private abbrev e1787 : Expr := (Expr.lam e1722 e1786)
private abbrev e1788 : Expr := (Expr.lam e1 e1787)
private abbrev e1264 : Expr := (Expr.const 11 [(Level.param 0)])
private abbrev e1742 : Expr := (Expr.app e286 e5)
private abbrev e1743 : Expr := (Expr.app e1742 e132)
private abbrev e1744 : Expr := (Expr.lam e1 e1743)
private abbrev e1745 : Expr := (Expr.app e1264 e1744)
private abbrev e1746 : Expr := (Expr.app e1745 e132)
private abbrev e1530 : Expr := (Expr.app e8 e127)
private abbrev e1747 : Expr := (Expr.app e1746 e1530)
private abbrev e806 : Expr := (Expr.app e291 e33)
private abbrev e1748 : Expr := (Expr.app e806 e5)
private abbrev e1749 : Expr := (Expr.lam e1 e1748)
private abbrev e1750 : Expr := (Expr.app e1264 e1749)
private abbrev e1751 : Expr := (Expr.app e1750 e132)
private abbrev e228 : Expr := (Expr.app e8 e5)
private abbrev e1752 : Expr := (Expr.app e1751 e228)
private abbrev e237 : Expr := (Expr.app e216 e5)
private abbrev e1753 : Expr := (Expr.lam e1 e237)
private abbrev e1754 : Expr := (Expr.app e1752 e1753)
private abbrev e1755 : Expr := (Expr.lam e1 e1754)
private abbrev e1756 : Expr := (Expr.app e1747 e1755)
private abbrev e1757 : Expr := (Expr.lam e1734 e1756)
private abbrev e1758 : Expr := (Expr.lam e1730 e1757)
private abbrev e1759 : Expr := (Expr.lam e1727 e1758)
private abbrev e1760 : Expr := (Expr.lam e1 e1759)
private abbrev e1761 : Expr := (Expr.lam e1 e1760)
private abbrev e1762 : Expr := (Expr.lam e1253 e1761)
private abbrev e1711 : Expr := (Expr.const 166 [(Level.succ Level.zero)])
private abbrev e1712 : Expr := (Expr.app e1711 e1)
private abbrev e2020 : Expr := (Expr.app e1712 e330)
private abbrev e2028 : Expr := (Expr.const 178 [])
private abbrev e2029 : Expr := (Expr.app e2028 e74)
private abbrev e2030 : Expr := (Expr.app e2029 e5)
private abbrev e2031 : Expr := (Expr.app e2020 e2030)
private abbrev e1890 : Expr := (Expr.const 135 [])
private abbrev e2032 : Expr := (Expr.app e1890 e7)
private abbrev e2033 : Expr := (Expr.app e2032 e5)
private abbrev e2034 : Expr := (Expr.app e2033 e100)
private abbrev e2035 : Expr := (Expr.app e2034 e8)
private abbrev e2038 : Expr := (Expr.const 188 [])
private abbrev e2039 : Expr := (Expr.app e2038 e8)
private abbrev e2040 : Expr := (Expr.app e2035 e2039)
private abbrev e2041 : Expr := (Expr.lam e330 e2040)
private abbrev e2042 : Expr := (Expr.app e2031 e2041)
private abbrev e2043 : Expr := (Expr.app e193 e330)
private abbrev e2044 : Expr := (Expr.lam e2043 e8)
private abbrev e2045 : Expr := (Expr.app e2042 e2044)
private abbrev e2046 : Expr := (Expr.lam e1 e2045)
private abbrev e2047 : Expr := (Expr.lam e1 e2046)
private abbrev e1808 : Expr := (Expr.const 177 [])
private abbrev e2024 : Expr := (Expr.app e1808 e33)
private abbrev e2025 : Expr := (Expr.app e2024 e5)
private abbrev e2026 : Expr := (Expr.lam e1 e2025)
private abbrev e2027 : Expr := (Expr.lam e1 e2026)
private abbrev e2124 : Expr := (Expr.proj 305 0 e5)
private abbrev e2125 : Expr := (Expr.lam e2119 e2124)
private abbrev e2126 : Expr := (Expr.lam e1107 e2125)
private abbrev e2127 : Expr := (Expr.lam e1102 e2126)
private abbrev e2128 : Expr := (Expr.lam e2 e2127)
private abbrev e2148 : Expr := (Expr.const 306 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e2149 : Expr := (Expr.app e2148 e7)
private abbrev e2150 : Expr := (Expr.app e2149 e7)
private abbrev e2151 : Expr := (Expr.app e2150 e7)
private abbrev e2157 : Expr := (Expr.const 303 [(Level.param 0)])
private abbrev e2158 : Expr := (Expr.app e2157 e127)
private abbrev e2159 : Expr := (Expr.app e2158 e8)
private abbrev e2160 : Expr := (Expr.app e2159 e7)
private abbrev e2161 : Expr := (Expr.app e2160 e5)
private abbrev e2162 : Expr := (Expr.lam e8 e2161)
private abbrev e2163 : Expr := (Expr.lam e7 e2162)
private abbrev e2164 : Expr := (Expr.app e2151 e2163)
private abbrev e2165 : Expr := (Expr.lam e2134 e2164)
private abbrev e2166 : Expr := (Expr.lam e2 e2165)
private abbrev e2154 : Expr := (Expr.proj 300 0 e5)
private abbrev e2155 : Expr := (Expr.lam e2134 e2154)
private abbrev e2156 : Expr := (Expr.lam e2 e2155)
private abbrev e2174 : Expr := (Expr.const 301 [Level.zero])
private abbrev e2175 : Expr := (Expr.app e2174 e1)
private abbrev e2264 : Expr := (Expr.const 138 [])
private abbrev e2265 : Expr := (Expr.app e2175 e2264)
private abbrev e2219 : Expr := (Expr.const 137 [(Level.succ Level.zero)])
private abbrev e2220 : Expr := (Expr.lam e1 e1)
private abbrev e2221 : Expr := (Expr.lam e1 e2220)
private abbrev e2222 : Expr := (Expr.app e2219 e2221)
private abbrev e2223 : Expr := (Expr.app e2222 e7)
private abbrev e2224 : Expr := (Expr.app e2223 e5)
private abbrev e2225 : Expr := (Expr.lam e1 e74)
private abbrev e2226 : Expr := (Expr.app e2224 e2225)
private abbrev e2246 : Expr := (Expr.const 132 [(Level.succ Level.zero)])
private abbrev e2247 : Expr := (Expr.app e2246 e1)
private abbrev e2248 : Expr := (Expr.app e246 e127)
private abbrev e2249 : Expr := (Expr.app e2247 e2248)
private abbrev e2250 : Expr := (Expr.app e1808 e5)
private abbrev e2251 : Expr := (Expr.app e2250 e127)
private abbrev e2252 : Expr := (Expr.app e2249 e2251)
private abbrev e2253 : Expr := (Expr.app e2048 e127)
private abbrev e2254 : Expr := (Expr.app e2253 e5)
private abbrev e2255 : Expr := (Expr.app e2252 e2254)
private abbrev e2256 : Expr := (Expr.app e2255 e127)
private abbrev e2257 : Expr := (Expr.lam e1 e2256)
private abbrev e2258 : Expr := (Expr.lam e2179 e2257)
private abbrev e2259 : Expr := (Expr.lam e1 e2258)
private abbrev e2260 : Expr := (Expr.lam e1 e2259)
private abbrev e2261 : Expr := (Expr.app e2226 e2260)
private abbrev e2262 : Expr := (Expr.lam e1 e2261)
private abbrev e2263 : Expr := (Expr.lam e1 e2262)
private abbrev e170 : Expr := (Expr.app e169 e5)
private abbrev e171 : Expr := (Expr.app e170 e127)
private abbrev e2203 : Expr := (Expr.lam e1 e171)
private abbrev e2204 : Expr := (Expr.app e1264 e2203)
private abbrev e2205 : Expr := (Expr.app e2204 e127)
private abbrev e175 : Expr := (Expr.app e7 e8)
private abbrev e2206 : Expr := (Expr.app e2205 e175)
private abbrev e2207 : Expr := (Expr.app e7 e76)
private abbrev e2208 : Expr := (Expr.app e2207 e5)
private abbrev e1635 : Expr := (Expr.const 171 [(Level.succ Level.zero)])
private abbrev e1636 : Expr := (Expr.app e1635 e1)
private abbrev e2209 : Expr := (Expr.app e1636 e76)
private abbrev e2210 : Expr := (Expr.app e2208 e2209)
private abbrev e2211 : Expr := (Expr.app e2210 e127)
private abbrev e2212 : Expr := (Expr.lam e1 e2211)
private abbrev e2213 : Expr := (Expr.app e2206 e2212)
private abbrev e2214 : Expr := (Expr.lam e2197 e2213)
private abbrev e2215 : Expr := (Expr.lam e2178 e2214)
private abbrev e2216 : Expr := (Expr.lam e1 e2215)
private abbrev e2217 : Expr := (Expr.lam e1 e2216)
private abbrev e2218 : Expr := (Expr.lam e1253 e2217)
private abbrev e2232 : Expr := (Expr.const 166 [(Level.param 0)])
private abbrev e2233 : Expr := (Expr.app e2232 e132)
private abbrev e2234 : Expr := (Expr.app e2233 e127)
private abbrev e2235 : Expr := (Expr.app e2234 e8)
private abbrev e2236 : Expr := (Expr.lam e127 e8)
private abbrev e2237 : Expr := (Expr.app e2235 e2236)
private abbrev e2238 : Expr := (Expr.app e193 e127)
private abbrev e2239 : Expr := (Expr.lam e2238 e7)
private abbrev e2240 : Expr := (Expr.app e2237 e2239)
private abbrev e2241 : Expr := (Expr.lam e127 e2240)
private abbrev e2242 : Expr := (Expr.lam e8 e2241)
private abbrev e2243 : Expr := (Expr.lam e118 e2242)
private abbrev e2244 : Expr := (Expr.lam e9 e2243)
private abbrev e2245 : Expr := (Expr.lam e119 e2244)
private abbrev e4355 : Expr := (Expr.app e19 e5)
private abbrev e4356 : Expr := (Expr.pi e4355 e11)
private abbrev e4357 : Expr := (Expr.pi e0 e4356)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4358 : Expr := (Expr.pi e20 e29)
private abbrev e4359 : Expr := (Expr.app e58 e7)
private abbrev e4360 : Expr := (Expr.app e4359 e5)
private abbrev e4361 : Expr := (Expr.pi e4360 e8)
private abbrev e4362 : Expr := (Expr.pi e1 e4361)
private abbrev e4363 : Expr := (Expr.pi e0 e4362)
private abbrev e4364 : Expr := (Expr.pi e60 e1)
private abbrev e4365 : Expr := (Expr.pi e1 e4364)
private abbrev e4366 : Expr := (Expr.app e59 e56)
private abbrev e4367 : Expr := (Expr.pi e4366 e1)
private abbrev e4352 : Expr := (Expr.fvar 0 e1)
private abbrev e4353 : Expr := (Expr.app e32 e4352)
private abbrev e4354 : Expr := (Expr.app e75 e4353)
private abbrev e4381 : Expr := (Expr.app e88 e5)
private abbrev e4382 : Expr := (Expr.lam e4381 e83)
private abbrev e4383 : Expr := (Expr.lam e0 e4382)
private abbrev e4384 : Expr := (Expr.app e4383 e1)
private abbrev e4385 : Expr := (Expr.app e4384 e96)
private abbrev e4388 : Expr := (Expr.lam e4355 e14)
private abbrev e4389 : Expr := (Expr.lam e0 e4388)
private abbrev e4390 : Expr := (Expr.app e4389 e1)
private abbrev e4391 : Expr := (Expr.app e4390 e40)
private abbrev e4392 : Expr := (Expr.app e4391 e74)
private abbrev e4393 : Expr := (Expr.app e4392 e4353)
private abbrev e4394 : Expr := (Expr.lam e20 e14)
private abbrev e4395 : Expr := (Expr.app e4394 e40)
private abbrev e4396 : Expr := (Expr.proj 76 0 e40)
private abbrev e4397 : Expr := (Expr.app e4396 e74)
private abbrev e4398 : Expr := (Expr.app e4397 e4353)
private abbrev e4399 : Expr := (Expr.lam e89 e83)
private abbrev e4400 : Expr := (Expr.app e4399 e96)
private abbrev e4401 : Expr := (Expr.proj 71 0 e96)
private abbrev e4406 : Expr := (Expr.app e38 e74)
private abbrev e4407 : Expr := (Expr.app e4406 e4353)
private abbrev e4541 : Expr := (Expr.pi e4381 e11)
private abbrev e4542 : Expr := (Expr.pi e0 e4541)
private abbrev e4543 : Expr := (Expr.pi e89 e29)
private abbrev e4522 : Expr := (Expr.fvar 1 e1)
private abbrev e4523 : Expr := (Expr.app e97 e4522)
private abbrev e4524 : Expr := (Expr.app e4523 e4353)
private abbrev e4525 : Expr := (Expr.app e117 e4524)
private abbrev e4566 : Expr := (Expr.app e4385 e4522)
private abbrev e4567 : Expr := (Expr.app e4566 e4353)
private abbrev e4579 : Expr := (Expr.app e4401 e4522)
private abbrev e4580 : Expr := (Expr.app e4579 e4353)
private abbrev e4581 : Expr := (Expr.app e30 e4522)
private abbrev e4582 : Expr := (Expr.app e4581 e4353)
private abbrev e4642 : Expr := (Expr.pi e122 e0)
private abbrev e1592 : Expr := (Expr.const 18 [(Level.succ Level.zero)])
private abbrev e4643 : Expr := (Expr.app e1592 e127)
private abbrev e4644 : Expr := (Expr.app e4643 e7)
private abbrev e4645 : Expr := (Expr.app e4644 e5)
private abbrev e4646 : Expr := (Expr.app e4645 e8)
private abbrev e4647 : Expr := (Expr.lam e146 e4646)
private abbrev e4648 : Expr := (Expr.lam e145 e4647)
private abbrev e4649 : Expr := (Expr.lam e122 e4648)
private abbrev e4650 : Expr := (Expr.lam e4642 e4649)
private abbrev e4584 : Expr := (Expr.const 157 [(Level.succ Level.zero)])
private abbrev e4532 : Expr := (Expr.app e193 e4524)
private abbrev e7286 : Expr := (Expr.lam e4360 e50)
private abbrev e7287 : Expr := (Expr.lam e1 e7286)
private abbrev e7288 : Expr := (Expr.lam e0 e7287)
private abbrev e7289 : Expr := (Expr.app e7288 e1)
private abbrev e7290 : Expr := (Expr.app e7289 e56)
private abbrev e7291 : Expr := (Expr.app e7290 e73)
private abbrev e7292 : Expr := (Expr.lam e60 e50)
private abbrev e7293 : Expr := (Expr.lam e1 e7292)
private abbrev e7294 : Expr := (Expr.app e7293 e56)
private abbrev e7295 : Expr := (Expr.lam e4366 e50)
private abbrev e7296 : Expr := (Expr.app e7295 e73)
private abbrev e7297 : Expr := (Expr.proj 28 0 e73)
private abbrev e7298 : Expr := (Expr.app e71 e56)
private abbrev e7299 : Expr := (Expr.app e68 e56)
private abbrev e7300 : Expr := (Expr.app e7299 e56)
private abbrev e7509 : Expr := (Expr.sort (Level.succ (Level.succ Level.zero)))
private abbrev e7673 : Expr := (Expr.lam e7509 e5)
private abbrev e7651 : Expr := (Expr.const 81 [(Level.succ (Level.succ Level.zero))])
private abbrev e7674 : Expr := (Expr.app e7673 e0)
private abbrev e7652 : Expr := (Expr.app e7651 e0)
private abbrev e2359 : Expr := (Expr.pi e1 e0)
private abbrev e7791 : Expr := (Expr.app e1248 e8)
private abbrev e7792 : Expr := (Expr.app e7791 e5)
private abbrev e7793 : Expr := (Expr.pi e7792 e949)
private abbrev e7794 : Expr := (Expr.pi e1 e7793)
private abbrev e7795 : Expr := (Expr.const 13 [(Level.succ Level.zero)])
private abbrev e7796 : Expr := (Expr.app e7795 e8)
private abbrev e7797 : Expr := (Expr.app e7796 e7)
private abbrev e7798 : Expr := (Expr.app e7797 e5)
private abbrev e7799 : Expr := (Expr.proj 7 0 e7798)
private abbrev e7800 : Expr := (Expr.lam e7794 e7799)
private abbrev e7801 : Expr := (Expr.lam e1 e7800)
private abbrev e7802 : Expr := (Expr.lam e2359 e7801)
private abbrev e7825 : Expr := (Expr.const 3 [(Level.succ Level.zero)])
private abbrev e7826 : Expr := (Expr.const 7 [(Level.succ Level.zero),(Level.succ Level.zero)])
private abbrev e7827 : Expr := (Expr.app e7826 e154)
private abbrev e7828 : Expr := (Expr.app e1248 e127)
private abbrev e7829 : Expr := (Expr.app e7828 e5)
private abbrev e7830 : Expr := (Expr.app e7827 e7829)
private abbrev e7831 : Expr := (Expr.lam e1 e7830)
private abbrev e7832 : Expr := (Expr.app e7825 e7831)
private abbrev e7833 : Expr := (Expr.const 8 [(Level.succ Level.zero),(Level.succ Level.zero)])
private abbrev e7834 : Expr := (Expr.app e7833 e613)
private abbrev e7486 : Expr := (Expr.const 4 [(Level.succ Level.zero)])
private abbrev e7835 : Expr := (Expr.app e7834 e7486)
private abbrev e7836 : Expr := (Expr.const 5 [(Level.succ Level.zero)])
private abbrev e7837 : Expr := (Expr.app e626 e7836)
private abbrev e7838 : Expr := (Expr.app e7835 e7837)
private abbrev e7839 : Expr := (Expr.app e7838 e7836)
private abbrev e7840 : Expr := (Expr.app e7832 e7839)
private abbrev e7841 : Expr := (Expr.app e7833 e1217)
private abbrev e7842 : Expr := (Expr.app e7826 e1219)
private abbrev e7843 : Expr := (Expr.app e1248 e132)
private abbrev e7844 : Expr := (Expr.app e7843 e7)
private abbrev e7845 : Expr := (Expr.app e7842 e7844)
private abbrev e7846 : Expr := (Expr.app e7841 e7845)
private abbrev e7847 : Expr := (Expr.app e7846 e1226)
private abbrev e7848 : Expr := (Expr.app e7847 e5)
private abbrev e7849 : Expr := (Expr.lam e7830 e7848)
private abbrev e7850 : Expr := (Expr.lam e1 e7849)
private abbrev e7851 : Expr := (Expr.app e7840 e7850)
private abbrev e7852 : Expr := (Expr.app e7851 e7)
private abbrev e7853 : Expr := (Expr.lam e7794 e7852)
private abbrev e7854 : Expr := (Expr.lam e1 e7853)
private abbrev e7855 : Expr := (Expr.lam e2359 e7854)
private abbrev e7910 : Expr := (Expr.app e32 e56)
private abbrev e1315 : Expr := (Expr.natLit 1)
private abbrev e7911 : Expr := (Expr.app e7825 e127)
private abbrev e8053 : Expr := (Expr.app e7911 e7)
private abbrev e8054 : Expr := (Expr.app e8053 e638)
private abbrev e8055 : Expr := (Expr.app e8054 e8)
private abbrev e8056 : Expr := (Expr.lam e616 e8055)
private abbrev e8057 : Expr := (Expr.lam e622 e8056)
private abbrev e8058 : Expr := (Expr.lam e1 e8057)
private abbrev e8059 : Expr := (Expr.lam e2359 e8058)
private abbrev e7988 : Expr := (Expr.const 11 [(Level.succ Level.zero)])
private abbrev e8782 : Expr := (Expr.app e75 e4522)
private abbrev e8793 : Expr := (Expr.fvar 2 e8782)
private abbrev e6592 : Expr := (Expr.app e4523 e5)
private abbrev e9198 : Expr := (Expr.app e117 e6592)
private abbrev e9199 : Expr := (Expr.pi e1 e9198)
private abbrev e8843 : Expr := (Expr.app e1808 e4522)
private abbrev e9694 : Expr := (Expr.app e4584 e1683)
private abbrev e9695 : Expr := (Expr.app e9694 e1692)
private abbrev e9696 : Expr := (Expr.app e9695 e5)
private abbrev e9697 : Expr := (Expr.app e9696 e7)
private abbrev e9698 : Expr := (Expr.app e9697 e1704)
private abbrev e9699 : Expr := (Expr.lam e1676 e9698)
private abbrev e9700 : Expr := (Expr.lam e1675 e9699)
private abbrev e9701 : Expr := (Expr.lam e118 e9700)
private abbrev e9702 : Expr := (Expr.lam e9 e9701)
private abbrev e9703 : Expr := (Expr.lam e0 e9702)
private abbrev e9704 : Expr := (Expr.app e9703 e1)
private abbrev e9187 : Expr := (Expr.pi e7 e1)
private abbrev e9188 : Expr := (Expr.pi e586 e1)
private abbrev e9709 : Expr := (Expr.pi e236 e1)
private abbrev e9710 : Expr := (Expr.lam e122 e9709)
private abbrev e9711 : Expr := (Expr.app e4584 e9710)
private abbrev e9712 : Expr := (Expr.app e9711 e1692)
private abbrev e9713 : Expr := (Expr.app e9712 e5)
private abbrev e9714 : Expr := (Expr.app e9713 e7)
private abbrev e9715 : Expr := (Expr.app e9714 e1704)
private abbrev e9716 : Expr := (Expr.lam e9188 e9715)
private abbrev e9717 : Expr := (Expr.lam e9187 e9716)
private abbrev e9718 : Expr := (Expr.lam e118 e9717)
private abbrev e9719 : Expr := (Expr.lam e9 e9718)
private abbrev e1998 : Expr := (Expr.const 1132 [])
private abbrev e9847 : Expr := (Expr.app e193 e6592)
private abbrev e9848 : Expr := (Expr.app e658 e4522)
private abbrev e9849 : Expr := (Expr.pi e9847 e9848)
private abbrev e9850 : Expr := (Expr.pi e1 e9849)
private abbrev e8899 : Expr := (Expr.app e1998 e4522)
private abbrev e2000 : Expr := (Expr.const 1110 [])
private abbrev e11105 : Expr := (Expr.app e9704 e8782)
private abbrev e10640 : Expr := (Expr.app e1712 e8782)
private abbrev e11109 : Expr := (Expr.app e9719 e8782)
private abbrev e10655 : Expr := (Expr.app e117 e8782)
private abbrev e10695 : Expr := (Expr.pi e8782 e1)
private abbrev e10649 : Expr := (Expr.app e193 e8782)
private abbrev e10696 : Expr := (Expr.pi e10649 e1)
private abbrev e11110 : Expr := (Expr.app e202 e8782)
private abbrev e11111 : Expr := (Expr.pi e11110 e1)
private abbrev e11112 : Expr := (Expr.lam e122 e11111)
private abbrev e11113 : Expr := (Expr.app e4584 e11112)
private abbrev e11114 : Expr := (Expr.app e1690 e8782)
private abbrev e11115 : Expr := (Expr.app e11114 e8)
private abbrev e11116 : Expr := (Expr.app e11113 e11115)
private abbrev e11117 : Expr := (Expr.app e11116 e5)
private abbrev e11118 : Expr := (Expr.app e11117 e7)
private abbrev e11119 : Expr := (Expr.app e1702 e8782)
private abbrev e11120 : Expr := (Expr.app e11119 e8)
private abbrev e11121 : Expr := (Expr.app e11118 e11120)
private abbrev e11122 : Expr := (Expr.lam e10696 e11121)
private abbrev e11123 : Expr := (Expr.lam e10695 e11122)
private abbrev e11124 : Expr := (Expr.lam e10655 e11123)
private abbrev e11183 : Expr := (Expr.app e4650 e11112)
private abbrev e11188 : Expr := (Expr.app e11112 e128)
private abbrev e11189 : Expr := (Expr.app e11112 e133)
private abbrev e11190 : Expr := (Expr.app e1592 e11112)
private abbrev e11191 : Expr := (Expr.app e11190 e7)
private abbrev e11192 : Expr := (Expr.app e11191 e5)
private abbrev e11193 : Expr := (Expr.app e11192 e8)
private abbrev e11194 : Expr := (Expr.lam e11189 e11193)
private abbrev e11195 : Expr := (Expr.lam e11188 e11194)
private abbrev e11196 : Expr := (Expr.lam e122 e11195)
private abbrev e11209 : Expr := (Expr.app e1689 e8782)
private abbrev e11211 : Expr := (Expr.lam e10655 e1687)
private abbrev e13068 : Expr := (Expr.app e7802 e1718)
private abbrev e13072 : Expr := (Expr.app e1718 e7)
private abbrev e13073 : Expr := (Expr.pi e1722 e13072)
private abbrev e13074 : Expr := (Expr.pi e1 e13073)
private abbrev e13075 : Expr := (Expr.app e7795 e1718)
private abbrev e13076 : Expr := (Expr.app e13075 e7)
private abbrev e13077 : Expr := (Expr.app e13076 e5)
private abbrev e13078 : Expr := (Expr.proj 7 0 e13077)
private abbrev e13079 : Expr := (Expr.lam e13074 e13078)
private abbrev e13080 : Expr := (Expr.lam e1 e13079)
private abbrev e13090 : Expr := (Expr.app e7855 e1718)
private abbrev e13093 : Expr := (Expr.app e1718 e5)
private abbrev e13094 : Expr := (Expr.app e7826 e13093)
private abbrev e13095 : Expr := (Expr.app e13094 e1722)
private abbrev e13096 : Expr := (Expr.lam e1 e13095)
private abbrev e13097 : Expr := (Expr.app e7825 e13096)
private abbrev e13098 : Expr := (Expr.app e1718 e612)
private abbrev e13099 : Expr := (Expr.app e7833 e13098)
private abbrev e13100 : Expr := (Expr.app e13099 e7486)
private abbrev e13101 : Expr := (Expr.app e13100 e7837)
private abbrev e13102 : Expr := (Expr.app e13101 e7836)
private abbrev e13103 : Expr := (Expr.app e13097 e13102)
private abbrev e13104 : Expr := (Expr.app e1718 e33)
private abbrev e13105 : Expr := (Expr.app e7833 e13104)
private abbrev e13106 : Expr := (Expr.app e7826 e13072)
private abbrev e13107 : Expr := (Expr.app e13106 e1764)
private abbrev e13108 : Expr := (Expr.app e13105 e13107)
private abbrev e13109 : Expr := (Expr.app e13108 e1226)
private abbrev e13110 : Expr := (Expr.app e13109 e5)
private abbrev e13111 : Expr := (Expr.lam e13095 e13110)
private abbrev e13112 : Expr := (Expr.lam e1 e13111)
private abbrev e13113 : Expr := (Expr.app e13103 e13112)
private abbrev e13114 : Expr := (Expr.app e13113 e7)
private abbrev e13115 : Expr := (Expr.lam e13074 e13114)
private abbrev e13116 : Expr := (Expr.lam e1 e13115)
private abbrev e13222 : Expr := (Expr.const 305 [Level.zero,Level.zero,Level.zero])
private abbrev e13223 : Expr := (Expr.app e13222 e8)
private abbrev e13224 : Expr := (Expr.app e13223 e7)
private abbrev e13225 : Expr := (Expr.app e13224 e5)
private abbrev e13226 : Expr := (Expr.pi e13225 e1116)
private abbrev e13227 : Expr := (Expr.pi e7652 e13226)
private abbrev e13228 : Expr := (Expr.pi e0 e13227)
private abbrev e13229 : Expr := (Expr.pi e0 e13228)
private abbrev e2129 : Expr := (Expr.const 308 [Level.zero,Level.zero,Level.zero])
private abbrev e13230 : Expr := (Expr.app e13222 e1)
private abbrev e13231 : Expr := (Expr.app e13230 e7)
private abbrev e13232 : Expr := (Expr.app e13231 e5)
private abbrev e7664 : Expr := (Expr.pi e1 e548)
private abbrev e13233 : Expr := (Expr.pi e13232 e7664)
private abbrev e13234 : Expr := (Expr.pi e7652 e13233)
private abbrev e13235 : Expr := (Expr.pi e0 e13234)
private abbrev e2130 : Expr := (Expr.app e2129 e1)
private abbrev e13236 : Expr := (Expr.app e13230 e1)
private abbrev e13237 : Expr := (Expr.app e13236 e5)
private abbrev e2790 : Expr := (Expr.pi e1 e127)
private abbrev e7670 : Expr := (Expr.pi e1 e2790)
private abbrev e13238 : Expr := (Expr.pi e13237 e7670)
private abbrev e13239 : Expr := (Expr.pi e7652 e13238)
private abbrev e2131 : Expr := (Expr.app e2130 e1)
private abbrev e13240 : Expr := (Expr.app e13236 e1)
private abbrev e13241 : Expr := (Expr.pi e13240 e1179)
private abbrev e2132 : Expr := (Expr.app e2131 e1)
private abbrev e13242 : Expr := (Expr.app e2169 e5)
private abbrev e13243 : Expr := (Expr.app e13222 e7)
private abbrev e13244 : Expr := (Expr.app e13243 e7)
private abbrev e13245 : Expr := (Expr.app e13244 e7)
private abbrev e13246 : Expr := (Expr.pi e13242 e13245)
private abbrev e13247 : Expr := (Expr.pi e0 e13246)
private abbrev e2167 : Expr := (Expr.const 309 [Level.zero])
private abbrev e13248 : Expr := (Expr.pi e2170 e13240)
private abbrev e2168 : Expr := (Expr.app e2167 e1)
private abbrev e2266 : Expr := (Expr.const 304 [])
private abbrev e2267 : Expr := (Expr.app e2168 e2266)
private abbrev e2268 : Expr := (Expr.app e2132 e2267)
private abbrev e13212 : Expr := (Expr.app e2268 e4352)
private abbrev e13218 : Expr := (Expr.app e13212 e4522)
private abbrev e13219 : Expr := (Expr.app e41 e13218)
private abbrev e13220 : Expr := (Expr.app e13219 e4522)
private abbrev e13221 : Expr := (Expr.pi e8782 e13220)
private abbrev e13213 : Expr := (Expr.app e13212 e7)
private abbrev e13214 : Expr := (Expr.app e41 e13213)
private abbrev e13215 : Expr := (Expr.app e13214 e7)
private abbrev e13216 : Expr := (Expr.pi e330 e13215)
private abbrev e13217 : Expr := (Expr.pi e1 e13216)
private abbrev e2269 : Expr := (Expr.app e2268 e8)
private abbrev e2270 : Expr := (Expr.app e2269 e7)
private abbrev e2271 : Expr := (Expr.app e41 e2270)
private abbrev e2272 : Expr := (Expr.app e2271 e7)
private abbrev e2273 : Expr := (Expr.pi e330 e2272)
private abbrev e2274 : Expr := (Expr.pi e1 e2273)
private abbrev e2275 : Expr := (Expr.pi e1 e2274)
private abbrev e2297 : Expr := (Expr.const 1139 [])
private abbrev e13267 : Expr := (Expr.pi e8782 e9)
private abbrev e13266 : Expr := (Expr.lam e8782 e13220)
private abbrev e13264 : Expr := (Expr.lam e330 e13215)
private abbrev e13265 : Expr := (Expr.lam e1 e13264)
private abbrev e2298 : Expr := (Expr.lam e330 e2272)
private abbrev e2299 : Expr := (Expr.lam e1 e2298)
private abbrev e2300 : Expr := (Expr.lam e1 e2299)
private abbrev e13268 : Expr := (Expr.app e2300 e74)
private abbrev e13269 : Expr := (Expr.app e13268 e33)
private abbrev e13270 : Expr := (Expr.app e13269 e5)
private abbrev e13271 : Expr := (Expr.pi e77 e13270)
private abbrev e13272 : Expr := (Expr.pi e1 e13271)
private abbrev e13273 : Expr := (Expr.app e2300 e100)
private abbrev e13274 : Expr := (Expr.app e13273 e7)
private abbrev e13275 : Expr := (Expr.app e13274 e5)
private abbrev e13276 : Expr := (Expr.pi e330 e13275)
private abbrev e13277 : Expr := (Expr.pi e1 e13276)
private abbrev e13278 : Expr := (Expr.pi e1 e13277)
private abbrev e13279 : Expr := (Expr.app e2300 e132)
private abbrev e13280 : Expr := (Expr.app e13279 e127)
private abbrev e13281 : Expr := (Expr.app e13280 e8)
private abbrev e13282 : Expr := (Expr.pi e13278 e13281)
private abbrev e13283 : Expr := (Expr.pi e13272 e13282)
private abbrev e13284 : Expr := (Expr.pi e330 e13283)
private abbrev e13285 : Expr := (Expr.pi e1 e13284)
private abbrev e13286 : Expr := (Expr.pi e1 e13285)
private abbrev e2301 : Expr := (Expr.app e2297 e2300)
private abbrev e13287 : Expr := (Expr.app e2300 e4352)
private abbrev e13288 : Expr := (Expr.app e13287 e127)
private abbrev e13289 : Expr := (Expr.app e13288 e8)
private abbrev e13290 : Expr := (Expr.pi e13278 e13289)
private abbrev e13291 : Expr := (Expr.pi e13272 e13290)
private abbrev e13292 : Expr := (Expr.pi e330 e13291)
private abbrev e13293 : Expr := (Expr.pi e1 e13292)
private abbrev e13249 : Expr := (Expr.app e2301 e4352)
private abbrev e13294 : Expr := (Expr.app e13287 e4522)
private abbrev e13295 : Expr := (Expr.app e13294 e8)
private abbrev e13296 : Expr := (Expr.pi e13278 e13295)
private abbrev e13297 : Expr := (Expr.pi e13272 e13296)
private abbrev e13298 : Expr := (Expr.pi e8782 e13297)
private abbrev e13256 : Expr := (Expr.app e13249 e4522)
private abbrev e13299 : Expr := (Expr.app e13294 e8793)
private abbrev e13300 : Expr := (Expr.pi e13278 e13299)
private abbrev e13301 : Expr := (Expr.pi e13272 e13300)
private abbrev e13261 : Expr := (Expr.app e13256 e8793)
private abbrev e2305 : Expr := (Expr.const 1100 [])
private abbrev e13302 : Expr := (Expr.app e2305 e4352)
private abbrev e13305 : Expr := (Expr.pi e4354 e4354)
private abbrev e13303 : Expr := (Expr.lam e4354 e13302)
private abbrev e13304 : Expr := (Expr.fvar 1 e4354)
private abbrev e2540 : Expr := (Expr.app e75 e33)
private abbrev e13306 : Expr := (Expr.pi e77 e2540)
private abbrev e13307 : Expr := (Expr.pi e1 e13306)
private abbrev e2306 : Expr := (Expr.app e2305 e7)
private abbrev e2307 : Expr := (Expr.lam e77 e2306)
private abbrev e2308 : Expr := (Expr.lam e1 e2307)
private abbrev e13312 : Expr := (Expr.app e2268 e74)
private abbrev e13313 : Expr := (Expr.app e13312 e7)
private abbrev e13314 : Expr := (Expr.app e41 e13313)
private abbrev e13315 : Expr := (Expr.app e13314 e7)
private abbrev e13316 : Expr := (Expr.lam e330 e13315)
private abbrev e13317 : Expr := (Expr.lam e1 e13316)
private abbrev e13318 : Expr := (Expr.app e13317 e4353)
private abbrev e13308 : Expr := (Expr.app e13268 e4353)
private abbrev e13319 : Expr := (Expr.app e13312 e4353)
private abbrev e13320 : Expr := (Expr.app e41 e13319)
private abbrev e13321 : Expr := (Expr.app e13320 e4353)
private abbrev e13322 : Expr := (Expr.lam e4354 e13321)
private abbrev e13323 : Expr := (Expr.app e13322 e13304)
private abbrev e13311 : Expr := (Expr.app e13308 e13304)
private abbrev e13324 : Expr := (Expr.app e4391 e13319)
private abbrev e13325 : Expr := (Expr.app e13324 e4353)
private abbrev e13326 : Expr := (Expr.app e4396 e13319)
private abbrev e13327 : Expr := (Expr.app e13326 e4353)
private abbrev e13328 : Expr := (Expr.app e38 e13319)
private abbrev e13329 : Expr := (Expr.app e13328 e4353)
private abbrev e13330 : Expr := (Expr.lam e13225 e2124)
private abbrev e13331 : Expr := (Expr.lam e7652 e13330)
private abbrev e13332 : Expr := (Expr.lam e0 e13331)
private abbrev e13333 : Expr := (Expr.lam e0 e13332)
private abbrev e13334 : Expr := (Expr.app e13333 e1)
private abbrev e13335 : Expr := (Expr.app e13334 e1)
private abbrev e13336 : Expr := (Expr.app e13335 e1)
private abbrev e13337 : Expr := (Expr.app e13336 e2267)
private abbrev e13338 : Expr := (Expr.app e13337 e74)
private abbrev e13339 : Expr := (Expr.app e13338 e4353)
private abbrev e13340 : Expr := (Expr.lam e13232 e2124)
private abbrev e13341 : Expr := (Expr.lam e7652 e13340)
private abbrev e13342 : Expr := (Expr.lam e0 e13341)
private abbrev e13343 : Expr := (Expr.app e13342 e1)
private abbrev e13344 : Expr := (Expr.lam e13237 e2124)
private abbrev e13345 : Expr := (Expr.lam e7652 e13344)
private abbrev e13346 : Expr := (Expr.app e13345 e1)
private abbrev e13347 : Expr := (Expr.lam e13240 e2124)
private abbrev e13348 : Expr := (Expr.app e13347 e2267)
private abbrev e13349 : Expr := (Expr.proj 305 0 e2267)
private abbrev e13350 : Expr := (Expr.app e13349 e74)
private abbrev e13351 : Expr := (Expr.app e13350 e4353)
private abbrev e13352 : Expr := (Expr.const 306 [Level.zero,Level.zero,Level.zero])
private abbrev e13353 : Expr := (Expr.app e13352 e7)
private abbrev e13354 : Expr := (Expr.app e13353 e7)
private abbrev e13355 : Expr := (Expr.app e13354 e7)
private abbrev e13356 : Expr := (Expr.const 303 [Level.zero])
private abbrev e13357 : Expr := (Expr.app e13356 e127)
private abbrev e13358 : Expr := (Expr.app e13357 e8)
private abbrev e13359 : Expr := (Expr.app e13358 e7)
private abbrev e13360 : Expr := (Expr.app e13359 e5)
private abbrev e13361 : Expr := (Expr.lam e8 e13360)
private abbrev e13362 : Expr := (Expr.lam e7 e13361)
private abbrev e13363 : Expr := (Expr.app e13355 e13362)
private abbrev e13364 : Expr := (Expr.lam e13242 e13363)
private abbrev e13365 : Expr := (Expr.lam e0 e13364)
private abbrev e13366 : Expr := (Expr.app e13365 e1)
private abbrev e13367 : Expr := (Expr.app e13366 e2266)
private abbrev e13368 : Expr := (Expr.app e13352 e1)
private abbrev e13369 : Expr := (Expr.app e13368 e1)
private abbrev e13370 : Expr := (Expr.app e13369 e1)
private abbrev e13371 : Expr := (Expr.app e13356 e1)
private abbrev e13372 : Expr := (Expr.app e13371 e8)
private abbrev e13373 : Expr := (Expr.app e13372 e7)
private abbrev e13374 : Expr := (Expr.app e13373 e5)
private abbrev e13375 : Expr := (Expr.lam e1 e13374)
private abbrev e13376 : Expr := (Expr.lam e1 e13375)
private abbrev e13377 : Expr := (Expr.app e13370 e13376)
private abbrev e13378 : Expr := (Expr.lam e2170 e13377)
private abbrev e13379 : Expr := (Expr.app e13378 e2266)
private abbrev e13380 : Expr := (Expr.app e13371 e2266)
private abbrev e13381 : Expr := (Expr.app e13380 e7)
private abbrev e13382 : Expr := (Expr.app e13381 e5)
private abbrev e13383 : Expr := (Expr.lam e1 e13382)
private abbrev e13384 : Expr := (Expr.lam e1 e13383)
private abbrev e13385 : Expr := (Expr.app e13370 e13384)
private abbrev e13386 : Expr := (Expr.app e13384 e74)
private abbrev e13387 : Expr := (Expr.app e13380 e74)
private abbrev e13388 : Expr := (Expr.app e13387 e5)
private abbrev e13389 : Expr := (Expr.lam e1 e13388)
private abbrev e13390 : Expr := (Expr.app e13389 e4353)
private abbrev e13391 : Expr := (Expr.app e13387 e4353)
private abbrev e13392 : Expr := (Expr.lam e13242 e2154)
private abbrev e13393 : Expr := (Expr.lam e0 e13392)
private abbrev e13394 : Expr := (Expr.app e13393 e1)
private abbrev e13395 : Expr := (Expr.app e13394 e2266)
private abbrev e13396 : Expr := (Expr.app e13395 e74)
private abbrev e13397 : Expr := (Expr.app e13396 e4353)
private abbrev e13398 : Expr := (Expr.lam e2170 e2154)
private abbrev e13399 : Expr := (Expr.app e13398 e2266)
private abbrev e13400 : Expr := (Expr.proj 300 0 e2266)
private abbrev e13401 : Expr := (Expr.app e13400 e74)
private abbrev e13402 : Expr := (Expr.app e13401 e4353)
private abbrev e13403 : Expr := (Expr.app e2264 e74)
private abbrev e13404 : Expr := (Expr.app e13403 e4353)
private abbrev e13407 : Expr := (Expr.app e2222 e74)
private abbrev e13408 : Expr := (Expr.app e13407 e5)
private abbrev e13409 : Expr := (Expr.app e13408 e2225)
private abbrev e13410 : Expr := (Expr.app e13409 e2260)
private abbrev e13411 : Expr := (Expr.lam e1 e13410)
private abbrev e13405 : Expr := (Expr.app e2263 e74)
private abbrev e13412 : Expr := (Expr.app e13411 e4353)
private abbrev e13406 : Expr := (Expr.app e13405 e4353)
private abbrev e13413 : Expr := (Expr.app e13407 e4353)
private abbrev e13414 : Expr := (Expr.app e13413 e2225)
private abbrev e13415 : Expr := (Expr.app e13414 e2260)
private abbrev e7987 : Expr := (Expr.pi e1 e2359)
private abbrev e13416 : Expr := (Expr.app e7988 e2203)
private abbrev e13417 : Expr := (Expr.app e13416 e127)
private abbrev e13418 : Expr := (Expr.app e13417 e175)
private abbrev e13419 : Expr := (Expr.app e13418 e2212)
private abbrev e13420 : Expr := (Expr.lam e2197 e13419)
private abbrev e13421 : Expr := (Expr.lam e2178 e13420)
private abbrev e13422 : Expr := (Expr.lam e1 e13421)
private abbrev e13423 : Expr := (Expr.lam e1 e13422)
private abbrev e13424 : Expr := (Expr.lam e7987 e13423)
private abbrev e13425 : Expr := (Expr.app e13424 e2221)
private abbrev e13426 : Expr := (Expr.app e13425 e74)
private abbrev e13427 : Expr := (Expr.app e13426 e4353)
private abbrev e13428 : Expr := (Expr.app e13427 e2225)
private abbrev e13429 : Expr := (Expr.app e13428 e2260)
private abbrev e13430 : Expr := (Expr.app e2221 e74)
private abbrev e13431 : Expr := (Expr.app e13430 e5)
private abbrev e13432 : Expr := (Expr.pi e1 e13431)
private abbrev e13433 : Expr := (Expr.app e2221 e2191)
private abbrev e13434 : Expr := (Expr.app e13433 e5)
private abbrev e13435 : Expr := (Expr.pi e1 e13434)
private abbrev e13436 : Expr := (Expr.pi e2179 e13435)
private abbrev e13437 : Expr := (Expr.pi e1 e13436)
private abbrev e13438 : Expr := (Expr.pi e1 e13437)
private abbrev e13439 : Expr := (Expr.app e2221 e5)
private abbrev e13440 : Expr := (Expr.app e13439 e127)
private abbrev e13441 : Expr := (Expr.lam e1 e13440)
private abbrev e13442 : Expr := (Expr.app e7988 e13441)
private abbrev e13443 : Expr := (Expr.app e13442 e127)
private abbrev e13444 : Expr := (Expr.app e13443 e175)
private abbrev e13445 : Expr := (Expr.app e13444 e2212)
private abbrev e13446 : Expr := (Expr.lam e13438 e13445)
private abbrev e13447 : Expr := (Expr.lam e13432 e13446)
private abbrev e13448 : Expr := (Expr.lam e1 e13447)
private abbrev e13449 : Expr := (Expr.lam e1 e13448)
private abbrev e13450 : Expr := (Expr.app e13449 e74)
private abbrev e13451 : Expr := (Expr.app e13442 e74)
private abbrev e13452 : Expr := (Expr.app e13451 e175)
private abbrev e13453 : Expr := (Expr.app e13452 e2212)
private abbrev e13454 : Expr := (Expr.lam e13438 e13453)
private abbrev e13455 : Expr := (Expr.lam e13432 e13454)
private abbrev e13456 : Expr := (Expr.lam e1 e13455)
private abbrev e13457 : Expr := (Expr.app e13456 e4353)
private abbrev e13458 : Expr := (Expr.app e13439 e4353)
private abbrev e13459 : Expr := (Expr.lam e1 e13458)
private abbrev e13460 : Expr := (Expr.app e7988 e13459)
private abbrev e13461 : Expr := (Expr.app e13460 e74)
private abbrev e13462 : Expr := (Expr.app e7 e4353)
private abbrev e13463 : Expr := (Expr.app e13461 e13462)
private abbrev e13464 : Expr := (Expr.app e2210 e4353)
private abbrev e13465 : Expr := (Expr.lam e1 e13464)
private abbrev e13466 : Expr := (Expr.app e13463 e13465)
private abbrev e13467 : Expr := (Expr.lam e13438 e13466)
private abbrev e13468 : Expr := (Expr.lam e13432 e13467)
private abbrev e13469 : Expr := (Expr.app e13468 e2225)
private abbrev e13470 : Expr := (Expr.app e2225 e4353)
private abbrev e13471 : Expr := (Expr.app e13461 e13470)
private abbrev e13472 : Expr := (Expr.app e13471 e13465)
private abbrev e13473 : Expr := (Expr.lam e13438 e13472)
private abbrev e13474 : Expr := (Expr.app e13473 e2260)
private abbrev e13475 : Expr := (Expr.app e2260 e76)
private abbrev e13476 : Expr := (Expr.app e13475 e5)
private abbrev e13477 : Expr := (Expr.app e13476 e2209)
private abbrev e13478 : Expr := (Expr.app e13477 e4353)
private abbrev e13479 : Expr := (Expr.lam e1 e13478)
private abbrev e13480 : Expr := (Expr.app e13471 e13479)
private abbrev e13481 : Expr := (Expr.app e8059 e13459)
private abbrev e13482 : Expr := (Expr.app e13481 e74)
private abbrev e13483 : Expr := (Expr.app e13482 e13470)
private abbrev e13484 : Expr := (Expr.app e13483 e13479)
private abbrev e13485 : Expr := (Expr.app e13459 e612)
private abbrev e13486 : Expr := (Expr.app e13459 e76)
private abbrev e13487 : Expr := (Expr.pi e1 e13486)
private abbrev e13488 : Expr := (Expr.app e7825 e13459)
private abbrev e13489 : Expr := (Expr.app e13488 e7)
private abbrev e13490 : Expr := (Expr.app e13459 e5)
private abbrev e13491 : Expr := (Expr.lam e13490 e216)
private abbrev e13492 : Expr := (Expr.lam e1 e13491)
private abbrev e13493 : Expr := (Expr.app e13489 e13492)
private abbrev e13494 : Expr := (Expr.app e13493 e8)
private abbrev e13495 : Expr := (Expr.lam e13487 e13494)
private abbrev e13496 : Expr := (Expr.lam e13485 e13495)
private abbrev e13497 : Expr := (Expr.lam e1 e13496)
private abbrev e13498 : Expr := (Expr.app e13497 e74)
private abbrev e13499 : Expr := (Expr.app e13493 e74)
private abbrev e13500 : Expr := (Expr.lam e13487 e13499)
private abbrev e13501 : Expr := (Expr.lam e13485 e13500)
private abbrev e13502 : Expr := (Expr.app e13501 e13470)
private abbrev e13503 : Expr := (Expr.app e13488 e13470)
private abbrev e13504 : Expr := (Expr.app e13503 e13492)
private abbrev e13505 : Expr := (Expr.app e13504 e74)
private abbrev e13506 : Expr := (Expr.lam e13487 e13505)
private abbrev e13507 : Expr := (Expr.app e13506 e13479)
private abbrev e13508 : Expr := (Expr.app e13479 e7)
private abbrev e13509 : Expr := (Expr.lam e13490 e13508)
private abbrev e13510 : Expr := (Expr.lam e1 e13509)
private abbrev e13511 : Expr := (Expr.app e13503 e13510)
private abbrev e13512 : Expr := (Expr.app e13511 e74)
private abbrev e627 : Expr := (Expr.app e127 e33)
private abbrev e628 : Expr := (Expr.pi e228 e627)
private abbrev e629 : Expr := (Expr.pi e1 e628)
private abbrev e8137 : Expr := (Expr.lam e629 e7)
private abbrev e8138 : Expr := (Expr.lam e626 e8137)
private abbrev e8140 : Expr := (Expr.lam e2359 e8138)
private abbrev e13513 : Expr := (Expr.app e8140 e13459)
private abbrev e13514 : Expr := (Expr.app e13513 e13470)
private abbrev e13515 : Expr := (Expr.app e13514 e13510)
private abbrev e13516 : Expr := (Expr.app e13459 e33)
private abbrev e13517 : Expr := (Expr.pi e13490 e13516)
private abbrev e13518 : Expr := (Expr.pi e1 e13517)
private abbrev e13519 : Expr := (Expr.lam e13518 e7)
private abbrev e13520 : Expr := (Expr.lam e13485 e13519)
private abbrev e13521 : Expr := (Expr.app e13520 e13470)
private abbrev e13522 : Expr := (Expr.lam e13518 e13470)
private abbrev e13523 : Expr := (Expr.app e13522 e13510)
private abbrev e13309 : Expr := (Expr.app e13308 e5)
private abbrev e13310 : Expr := (Expr.pi e4354 e13309)
private abbrev e13262 : Expr := (Expr.app e13261 e2308)
private abbrev e13600 : Expr := (Expr.pi e0 e2230)
private abbrev e13601 : Expr := (Expr.pi e118 e1179)
private abbrev e13602 : Expr := (Expr.pi e9 e13601)
private abbrev e13603 : Expr := (Expr.pi e4525 e1179)
private abbrev e13563 : Expr := (Expr.app e2247 e4524)
private abbrev e13564 : Expr := (Expr.app e8843 e4353)
private abbrev e13565 : Expr := (Expr.app e13563 e13564)
private abbrev e13527 : Expr := (Expr.app e2048 e4353)
private abbrev e13566 : Expr := (Expr.app e13527 e4522)
private abbrev e13567 : Expr := (Expr.app e13565 e13566)
private abbrev e13568 : Expr := (Expr.app e13567 e4353)
private abbrev e13569 : Expr := (Expr.app e41 e13568)
private abbrev e13570 : Expr := (Expr.app e13569 e4522)
private abbrev e2320 : Expr := (Expr.const 1136 [])
private abbrev e4498 : Expr := (Expr.app e246 e4353)
private abbrev e4499 : Expr := (Expr.app e117 e4498)
private abbrev e4500 : Expr := (Expr.pi e4499 e9)
private abbrev e4501 : Expr := (Expr.app e98 e4353)
private abbrev e4502 : Expr := (Expr.app e117 e4501)
private abbrev e4503 : Expr := (Expr.app e252 e4353)
private abbrev e4504 : Expr := (Expr.app e255 e4353)
private abbrev e4505 : Expr := (Expr.app e209 e4504)
private abbrev e4506 : Expr := (Expr.app e4505 e133)
private abbrev e4507 : Expr := (Expr.app e4506 e5)
private abbrev e4508 : Expr := (Expr.app e8 e4507)
private abbrev e4509 : Expr := (Expr.pi e4503 e4508)
private abbrev e4510 : Expr := (Expr.app e193 e4504)
private abbrev e4511 : Expr := (Expr.app e264 e4353)
private abbrev e4512 : Expr := (Expr.app e209 e4511)
private abbrev e4513 : Expr := (Expr.app e4512 e128)
private abbrev e4514 : Expr := (Expr.app e4513 e5)
private abbrev e4515 : Expr := (Expr.app e127 e4514)
private abbrev e4516 : Expr := (Expr.pi e4510 e4515)
private abbrev e4517 : Expr := (Expr.pi e4516 e147)
private abbrev e4518 : Expr := (Expr.pi e4509 e4517)
private abbrev e4519 : Expr := (Expr.pi e4502 e4518)
private abbrev e4520 : Expr := (Expr.pi e4500 e4519)
private abbrev e4521 : Expr := (Expr.pi e1 e4520)
private abbrev e13533 : Expr := (Expr.app e2320 e4352)
private abbrev e4526 : Expr := (Expr.pi e4525 e9)
private abbrev e4527 : Expr := (Expr.app e209 e4524)
private abbrev e4528 : Expr := (Expr.app e4527 e133)
private abbrev e4529 : Expr := (Expr.app e4528 e5)
private abbrev e4530 : Expr := (Expr.app e8 e4529)
private abbrev e4531 : Expr := (Expr.pi e4524 e4530)
private abbrev e4533 : Expr := (Expr.app e4527 e128)
private abbrev e4534 : Expr := (Expr.app e4533 e5)
private abbrev e4535 : Expr := (Expr.app e127 e4534)
private abbrev e4536 : Expr := (Expr.pi e4532 e4535)
private abbrev e4537 : Expr := (Expr.pi e4536 e147)
private abbrev e4538 : Expr := (Expr.pi e4531 e4537)
private abbrev e4539 : Expr := (Expr.pi e4525 e4538)
private abbrev e4540 : Expr := (Expr.pi e4526 e4539)
private abbrev e13571 : Expr := (Expr.app e13533 e4522)
private abbrev e4544 : Expr := (Expr.fvar 2 e4525)
private abbrev e13604 : Expr := (Expr.app e13563 e4544)
private abbrev e13605 : Expr := (Expr.app e13604 e13566)
private abbrev e13606 : Expr := (Expr.app e13605 e4353)
private abbrev e13607 : Expr := (Expr.app e41 e13606)
private abbrev e13608 : Expr := (Expr.app e13607 e4522)
private abbrev e13572 : Expr := (Expr.app e13563 e5)
private abbrev e13573 : Expr := (Expr.app e13572 e13566)
private abbrev e13574 : Expr := (Expr.app e13573 e4353)
private abbrev e13575 : Expr := (Expr.app e41 e13574)
private abbrev e13576 : Expr := (Expr.app e13575 e4522)
private abbrev e13577 : Expr := (Expr.lam e4525 e13576)
private abbrev e13609 : Expr := (Expr.app e13577 e4529)
private abbrev e13610 : Expr := (Expr.pi e4524 e13609)
private abbrev e13611 : Expr := (Expr.app e13577 e4534)
private abbrev e13612 : Expr := (Expr.pi e4532 e13611)
private abbrev e13613 : Expr := (Expr.app e13577 e8)
private abbrev e13614 : Expr := (Expr.pi e13612 e13613)
private abbrev e13615 : Expr := (Expr.pi e13610 e13614)
private abbrev e13616 : Expr := (Expr.pi e4525 e13615)
private abbrev e13578 : Expr := (Expr.app e13571 e13577)
private abbrev e13617 : Expr := (Expr.app e13577 e13564)
private abbrev e13618 : Expr := (Expr.pi e13612 e13617)
private abbrev e13619 : Expr := (Expr.pi e13610 e13618)
private abbrev e13579 : Expr := (Expr.app e13578 e13564)
private abbrev e2334 : Expr := (Expr.const 1137 [])
private abbrev e13528 : Expr := (Expr.app e13527 e7)
private abbrev e13620 : Expr := (Expr.app e41 e13528)
private abbrev e13621 : Expr := (Expr.app e13620 e7)
private abbrev e13622 : Expr := (Expr.pi e330 e13621)
private abbrev e13623 : Expr := (Expr.pi e1 e13622)
private abbrev e13545 : Expr := (Expr.app e2334 e4353)
private abbrev e13624 : Expr := (Expr.app e41 e13566)
private abbrev e13625 : Expr := (Expr.app e13624 e4522)
private abbrev e13626 : Expr := (Expr.pi e8782 e13625)
private abbrev e13580 : Expr := (Expr.app e13545 e4522)
private abbrev e13595 : Expr := (Expr.app e13580 e8793)
private abbrev e13627 : Expr := (Expr.pi e4524 e13625)
private abbrev e13596 : Expr := (Expr.lam e4524 e13595)
private abbrev e4558 : Expr := (Expr.fvar 3 e4524)
private abbrev e13628 : Expr := (Expr.fvar 2 e4524)
private abbrev e13629 : Expr := (Expr.app e4528 e13628)
private abbrev e13631 : Expr := (Expr.app e13563 e13629)
private abbrev e13632 : Expr := (Expr.app e13631 e13566)
private abbrev e13633 : Expr := (Expr.app e13632 e4353)
private abbrev e13634 : Expr := (Expr.app e41 e13633)
private abbrev e13635 : Expr := (Expr.app e13634 e4522)
private abbrev e13630 : Expr := (Expr.app e13577 e13629)
private abbrev e13636 : Expr := (Expr.app e4391 e13633)
private abbrev e13637 : Expr := (Expr.app e13636 e4522)
private abbrev e13638 : Expr := (Expr.app e4391 e13566)
private abbrev e13639 : Expr := (Expr.app e13638 e4522)
private abbrev e13640 : Expr := (Expr.app e4396 e13566)
private abbrev e13641 : Expr := (Expr.app e13640 e4522)
private abbrev e13642 : Expr := (Expr.app e4396 e13633)
private abbrev e13643 : Expr := (Expr.app e13642 e4522)
private abbrev e13644 : Expr := (Expr.app e38 e13633)
private abbrev e13645 : Expr := (Expr.app e13644 e4522)
private abbrev e13646 : Expr := (Expr.app e38 e13566)
private abbrev e13647 : Expr := (Expr.app e13646 e4522)
private abbrev e13648 : Expr := (Expr.app e2047 e4353)
private abbrev e13649 : Expr := (Expr.app e13648 e4522)
private abbrev e8221 : Expr := (Expr.app e32 e4353)
private abbrev e13650 : Expr := (Expr.app e2033 e8221)
private abbrev e13651 : Expr := (Expr.app e13650 e4353)
private abbrev e13652 : Expr := (Expr.app e2038 e4353)
private abbrev e13653 : Expr := (Expr.app e13651 e13652)
private abbrev e13654 : Expr := (Expr.lam e330 e13653)
private abbrev e13655 : Expr := (Expr.app e2031 e13654)
private abbrev e13656 : Expr := (Expr.lam e2043 e4353)
private abbrev e13657 : Expr := (Expr.app e13655 e13656)
private abbrev e13658 : Expr := (Expr.lam e1 e13657)
private abbrev e13659 : Expr := (Expr.app e13658 e4522)
private abbrev e10641 : Expr := (Expr.app e2029 e4522)
private abbrev e10642 : Expr := (Expr.app e10640 e10641)
private abbrev e8783 : Expr := (Expr.app e1890 e4522)
private abbrev e10643 : Expr := (Expr.app e8783 e5)
private abbrev e13660 : Expr := (Expr.app e10643 e8221)
private abbrev e13661 : Expr := (Expr.app e13660 e4353)
private abbrev e13662 : Expr := (Expr.app e13661 e13652)
private abbrev e13663 : Expr := (Expr.lam e8782 e13662)
private abbrev e13664 : Expr := (Expr.app e10642 e13663)
private abbrev e13665 : Expr := (Expr.lam e10649 e4353)
private abbrev e13666 : Expr := (Expr.app e13664 e13665)
private abbrev e13667 : Expr := (Expr.app e1711 e132)
private abbrev e13668 : Expr := (Expr.app e13667 e127)
private abbrev e13669 : Expr := (Expr.app e13668 e8)
private abbrev e13670 : Expr := (Expr.app e13669 e2236)
private abbrev e13671 : Expr := (Expr.app e13670 e2239)
private abbrev e13672 : Expr := (Expr.lam e127 e13671)
private abbrev e13673 : Expr := (Expr.lam e8 e13672)
private abbrev e13674 : Expr := (Expr.lam e118 e13673)
private abbrev e13675 : Expr := (Expr.lam e9 e13674)
private abbrev e13676 : Expr := (Expr.lam e0 e13675)
private abbrev e13677 : Expr := (Expr.app e13676 e1)
private abbrev e13678 : Expr := (Expr.app e13677 e4524)
private abbrev e13679 : Expr := (Expr.app e13678 e13629)
private abbrev e13680 : Expr := (Expr.app e13679 e13566)
private abbrev e13681 : Expr := (Expr.app e13680 e4353)
private abbrev e13682 : Expr := (Expr.app e1712 e127)
private abbrev e13683 : Expr := (Expr.app e13682 e8)
private abbrev e13684 : Expr := (Expr.app e13683 e2236)
private abbrev e13685 : Expr := (Expr.app e13684 e2239)
private abbrev e13686 : Expr := (Expr.lam e1 e13685)
private abbrev e13687 : Expr := (Expr.lam e1 e13686)
private abbrev e13688 : Expr := (Expr.lam e118 e13687)
private abbrev e13689 : Expr := (Expr.lam e9 e13688)
private abbrev e13690 : Expr := (Expr.app e13689 e4524)
private abbrev e13691 : Expr := (Expr.app e1712 e4524)
private abbrev e13692 : Expr := (Expr.app e13691 e8)
private abbrev e13693 : Expr := (Expr.lam e4524 e8)
private abbrev e13694 : Expr := (Expr.app e13692 e13693)
private abbrev e13695 : Expr := (Expr.lam e4532 e7)
private abbrev e13696 : Expr := (Expr.app e13694 e13695)
private abbrev e13697 : Expr := (Expr.lam e1 e13696)
private abbrev e13698 : Expr := (Expr.lam e1 e13697)
private abbrev e13699 : Expr := (Expr.lam e4525 e13698)
private abbrev e13700 : Expr := (Expr.app e13699 e13629)
private abbrev e13701 : Expr := (Expr.app e13691 e13629)
private abbrev e13702 : Expr := (Expr.app e13701 e13693)
private abbrev e13703 : Expr := (Expr.app e13702 e13695)
private abbrev e13704 : Expr := (Expr.lam e1 e13703)
private abbrev e13705 : Expr := (Expr.lam e1 e13704)
private abbrev e13706 : Expr := (Expr.app e13705 e13566)
private abbrev e13707 : Expr := (Expr.lam e4524 e13566)
private abbrev e13708 : Expr := (Expr.app e13701 e13707)
private abbrev e13709 : Expr := (Expr.app e13708 e13695)
private abbrev e13710 : Expr := (Expr.lam e1 e13709)
private abbrev e13711 : Expr := (Expr.app e13710 e4353)
private abbrev e13712 : Expr := (Expr.lam e4532 e4353)
private abbrev e13713 : Expr := (Expr.app e13708 e13712)
private abbrev e13714 : Expr := (Expr.app e9704 e4524)
private abbrev e13715 : Expr := (Expr.app e13714 e13629)
private abbrev e13716 : Expr := (Expr.app e13715 e13707)
private abbrev e13717 : Expr := (Expr.app e13716 e13712)
private abbrev e13718 : Expr := (Expr.app e11105 e10641)
private abbrev e13719 : Expr := (Expr.app e13718 e13663)
private abbrev e13720 : Expr := (Expr.app e13719 e13665)
private abbrev e13721 : Expr := (Expr.app e11124 e10641)
private abbrev e13722 : Expr := (Expr.app e11114 e10641)
private abbrev e13723 : Expr := (Expr.app e11113 e13722)
private abbrev e13724 : Expr := (Expr.app e13723 e5)
private abbrev e13725 : Expr := (Expr.app e13724 e7)
private abbrev e13726 : Expr := (Expr.app e11119 e10641)
private abbrev e13727 : Expr := (Expr.app e13725 e13726)
private abbrev e13728 : Expr := (Expr.lam e10696 e13727)
private abbrev e13729 : Expr := (Expr.lam e10695 e13728)
private abbrev e13730 : Expr := (Expr.app e13729 e13663)
private abbrev e13731 : Expr := (Expr.app e13724 e13663)
private abbrev e13732 : Expr := (Expr.app e13731 e13726)
private abbrev e13733 : Expr := (Expr.lam e10696 e13732)
private abbrev e13734 : Expr := (Expr.app e13733 e13665)
private abbrev e13735 : Expr := (Expr.app e13723 e13665)
private abbrev e13736 : Expr := (Expr.app e13735 e13663)
private abbrev e13737 : Expr := (Expr.app e13736 e13726)
private abbrev e13738 : Expr := (Expr.app e9719 e4524)
private abbrev e13739 : Expr := (Expr.pi e4524 e1)
private abbrev e13740 : Expr := (Expr.pi e4532 e1)
private abbrev e4561 : Expr := (Expr.app e202 e4524)
private abbrev e13741 : Expr := (Expr.pi e4561 e1)
private abbrev e13742 : Expr := (Expr.lam e122 e13741)
private abbrev e13743 : Expr := (Expr.app e4584 e13742)
private abbrev e13744 : Expr := (Expr.app e1690 e4524)
private abbrev e13745 : Expr := (Expr.app e13744 e8)
private abbrev e13746 : Expr := (Expr.app e13743 e13745)
private abbrev e13747 : Expr := (Expr.app e13746 e5)
private abbrev e13748 : Expr := (Expr.app e13747 e7)
private abbrev e13749 : Expr := (Expr.app e1702 e4524)
private abbrev e13750 : Expr := (Expr.app e13749 e8)
private abbrev e13751 : Expr := (Expr.app e13748 e13750)
private abbrev e13752 : Expr := (Expr.lam e13740 e13751)
private abbrev e13753 : Expr := (Expr.lam e13739 e13752)
private abbrev e13754 : Expr := (Expr.lam e4525 e13753)
private abbrev e13755 : Expr := (Expr.app e13754 e13629)
private abbrev e13756 : Expr := (Expr.app e13744 e13629)
private abbrev e13757 : Expr := (Expr.app e13743 e13756)
private abbrev e13758 : Expr := (Expr.app e13757 e5)
private abbrev e13759 : Expr := (Expr.app e13758 e7)
private abbrev e13760 : Expr := (Expr.app e13749 e13629)
private abbrev e13761 : Expr := (Expr.app e13759 e13760)
private abbrev e13762 : Expr := (Expr.lam e13740 e13761)
private abbrev e13763 : Expr := (Expr.lam e13739 e13762)
private abbrev e13764 : Expr := (Expr.app e13763 e13707)
private abbrev e13765 : Expr := (Expr.app e13758 e13707)
private abbrev e13766 : Expr := (Expr.app e13765 e13760)
private abbrev e13767 : Expr := (Expr.lam e13740 e13766)
private abbrev e13768 : Expr := (Expr.app e13767 e13712)
private abbrev e13769 : Expr := (Expr.app e13757 e13712)
private abbrev e13770 : Expr := (Expr.app e13769 e13707)
private abbrev e13771 : Expr := (Expr.app e13770 e13760)
private abbrev e13772 : Expr := (Expr.app e4650 e13742)
private abbrev e13773 : Expr := (Expr.app e13772 e13756)
private abbrev e13774 : Expr := (Expr.app e13773 e13712)
private abbrev e13775 : Expr := (Expr.app e13774 e13707)
private abbrev e13776 : Expr := (Expr.app e13775 e13760)
private abbrev e13777 : Expr := (Expr.app e11183 e13722)
private abbrev e13778 : Expr := (Expr.app e13777 e13665)
private abbrev e13779 : Expr := (Expr.app e13778 e13663)
private abbrev e13780 : Expr := (Expr.app e13779 e13726)
private abbrev e13781 : Expr := (Expr.app e11196 e13722)
private abbrev e13782 : Expr := (Expr.app e11192 e13722)
private abbrev e13783 : Expr := (Expr.lam e11189 e13782)
private abbrev e13784 : Expr := (Expr.lam e11188 e13783)
private abbrev e13785 : Expr := (Expr.app e13784 e13665)
private abbrev e13786 : Expr := (Expr.app e11190 e13665)
private abbrev e13787 : Expr := (Expr.app e13786 e5)
private abbrev e13788 : Expr := (Expr.app e13787 e13722)
private abbrev e13789 : Expr := (Expr.lam e11189 e13788)
private abbrev e13790 : Expr := (Expr.app e13789 e13663)
private abbrev e13791 : Expr := (Expr.app e13786 e13663)
private abbrev e13792 : Expr := (Expr.app e13791 e13722)
private abbrev e13793 : Expr := (Expr.app e13792 e13726)
private abbrev e13794 : Expr := (Expr.app e13742 e128)
private abbrev e13795 : Expr := (Expr.app e13742 e133)
private abbrev e13796 : Expr := (Expr.app e1592 e13742)
private abbrev e13797 : Expr := (Expr.app e13796 e7)
private abbrev e13798 : Expr := (Expr.app e13797 e5)
private abbrev e13799 : Expr := (Expr.app e13798 e8)
private abbrev e13800 : Expr := (Expr.lam e13795 e13799)
private abbrev e13801 : Expr := (Expr.lam e13794 e13800)
private abbrev e13802 : Expr := (Expr.lam e122 e13801)
private abbrev e13803 : Expr := (Expr.app e13802 e13756)
private abbrev e13804 : Expr := (Expr.app e13798 e13756)
private abbrev e13805 : Expr := (Expr.lam e13795 e13804)
private abbrev e13806 : Expr := (Expr.lam e13794 e13805)
private abbrev e13807 : Expr := (Expr.app e13806 e13712)
private abbrev e13808 : Expr := (Expr.app e13796 e13712)
private abbrev e13809 : Expr := (Expr.app e13808 e5)
private abbrev e13810 : Expr := (Expr.app e13809 e13756)
private abbrev e13811 : Expr := (Expr.lam e13795 e13810)
private abbrev e13812 : Expr := (Expr.app e13811 e13707)
private abbrev e13813 : Expr := (Expr.app e13808 e13707)
private abbrev e13814 : Expr := (Expr.app e13813 e13756)
private abbrev e13815 : Expr := (Expr.app e1689 e4524)
private abbrev e13816 : Expr := (Expr.app e13815 e13629)
private abbrev e13817 : Expr := (Expr.lam e4525 e1687)
private abbrev e13818 : Expr := (Expr.app e13817 e13629)
private abbrev e13819 : Expr := (Expr.proj 162 0 e13629)
private abbrev e152 : Expr := (Expr.app e5 e128)
private abbrev e153 : Expr := (Expr.app e7 e133)
private abbrev e4676 : Expr := (Expr.lam e153 e5)
private abbrev e4677 : Expr := (Expr.lam e152 e4676)
private abbrev e4679 : Expr := (Expr.lam e4642 e4677)
private abbrev e13820 : Expr := (Expr.app e4679 e13742)
private abbrev e13821 : Expr := (Expr.app e13820 e13712)
private abbrev e13822 : Expr := (Expr.app e13821 e13707)
private abbrev e13823 : Expr := (Expr.lam e13795 e5)
private abbrev e13824 : Expr := (Expr.lam e13794 e13823)
private abbrev e13825 : Expr := (Expr.app e13824 e13712)
private abbrev e13826 : Expr := (Expr.app e13823 e13707)
private abbrev e13827 : Expr := (Expr.app e13707 e13760)
private abbrev e13828 : Expr := (Expr.app e11209 e10641)
private abbrev e13829 : Expr := (Expr.app e11211 e10641)
private abbrev e13830 : Expr := (Expr.proj 162 0 e10641)
private abbrev e13831 : Expr := (Expr.app e2027 e74)
private abbrev e13832 : Expr := (Expr.app e13831 e4522)
private abbrev e4371 : Expr := (Expr.app e32 e74)
private abbrev e13833 : Expr := (Expr.app e1808 e4371)
private abbrev e13834 : Expr := (Expr.app e13833 e5)
private abbrev e13835 : Expr := (Expr.lam e1 e13834)
private abbrev e13836 : Expr := (Expr.app e13835 e4522)
private abbrev e13837 : Expr := (Expr.app e13833 e4522)
private abbrev e13838 : Expr := (Expr.app e1807 e4371)
private abbrev e13839 : Expr := (Expr.app e13838 e4522)
private abbrev e4372 : Expr := (Expr.app e97 e4371)
private abbrev e13840 : Expr := (Expr.app e4372 e5)
private abbrev e13841 : Expr := (Expr.app e209 e13840)
private abbrev e13842 : Expr := (Expr.app e1794 e4371)
private abbrev e13843 : Expr := (Expr.app e13842 e5)
private abbrev e13844 : Expr := (Expr.app e13841 e13843)
private abbrev e13845 : Expr := (Expr.app e1802 e4371)
private abbrev e13846 : Expr := (Expr.app e13845 e5)
private abbrev e13847 : Expr := (Expr.app e13844 e13846)
private abbrev e13848 : Expr := (Expr.lam e1 e13847)
private abbrev e13849 : Expr := (Expr.app e13848 e4522)
private abbrev e13850 : Expr := (Expr.app e4372 e4522)
private abbrev e13851 : Expr := (Expr.app e209 e13850)
private abbrev e13852 : Expr := (Expr.app e13842 e4522)
private abbrev e13853 : Expr := (Expr.app e13851 e13852)
private abbrev e13854 : Expr := (Expr.app e13845 e4522)
private abbrev e13855 : Expr := (Expr.app e13853 e13854)
private abbrev e13856 : Expr := (Expr.app e1793 e4371)
private abbrev e13857 : Expr := (Expr.app e13856 e4522)
private abbrev e13858 : Expr := (Expr.app e1719 e4371)
private abbrev e13859 : Expr := (Expr.app e13858 e1789)
private abbrev e13860 : Expr := (Expr.app e13859 e5)
private abbrev e13861 : Expr := (Expr.lam e1 e13860)
private abbrev e13862 : Expr := (Expr.app e13861 e4522)
private abbrev e13863 : Expr := (Expr.app e13859 e4522)
private abbrev e13864 : Expr := (Expr.app e13068 e4371)
private abbrev e13865 : Expr := (Expr.app e13864 e1789)
private abbrev e13866 : Expr := (Expr.app e13865 e4522)
private abbrev e13867 : Expr := (Expr.app e13080 e4371)
private abbrev e13868 : Expr := (Expr.app e13075 e4371)
private abbrev e13869 : Expr := (Expr.app e13868 e5)
private abbrev e13870 : Expr := (Expr.proj 7 0 e13869)
private abbrev e13871 : Expr := (Expr.lam e13074 e13870)
private abbrev e13872 : Expr := (Expr.app e13871 e1789)
private abbrev e13873 : Expr := (Expr.app e13868 e1789)
private abbrev e13874 : Expr := (Expr.proj 7 0 e13873)
private abbrev e13875 : Expr := (Expr.app e13090 e4371)
private abbrev e13876 : Expr := (Expr.app e13875 e1789)
private abbrev e13877 : Expr := (Expr.app e13116 e4371)
private abbrev e13878 : Expr := (Expr.app e13113 e4371)
private abbrev e13879 : Expr := (Expr.lam e13074 e13878)
private abbrev e13880 : Expr := (Expr.app e13879 e1789)
private abbrev e13121 : Expr := (Expr.app e1789 e612)
private abbrev e13122 : Expr := (Expr.app e13121 e7836)
private abbrev e13123 : Expr := (Expr.app e13100 e13122)
private abbrev e13124 : Expr := (Expr.app e13123 e7836)
private abbrev e13125 : Expr := (Expr.app e13097 e13124)
private abbrev e13126 : Expr := (Expr.app e1789 e33)
private abbrev e13127 : Expr := (Expr.app e13126 e5)
private abbrev e13128 : Expr := (Expr.app e13108 e13127)
private abbrev e13129 : Expr := (Expr.app e13128 e5)
private abbrev e13130 : Expr := (Expr.lam e13095 e13129)
private abbrev e13131 : Expr := (Expr.lam e1 e13130)
private abbrev e13132 : Expr := (Expr.app e13125 e13131)
private abbrev e13881 : Expr := (Expr.app e13132 e4371)
private abbrev e521 : Expr := (Expr.app e7 e5)
private abbrev e7912 : Expr := (Expr.app e7911 e8)
private abbrev e7913 : Expr := (Expr.app e7912 e7)
private abbrev e7914 : Expr := (Expr.app e7913 e5)
private abbrev e7915 : Expr := (Expr.app e521 e7914)
private abbrev e7916 : Expr := (Expr.lam e1 e7915)
private abbrev e7917 : Expr := (Expr.lam e629 e7916)
private abbrev e7918 : Expr := (Expr.lam e626 e7917)
private abbrev e7919 : Expr := (Expr.lam e2359 e7918)
private abbrev e13882 : Expr := (Expr.app e7919 e13096)
private abbrev e13883 : Expr := (Expr.app e13882 e13124)
private abbrev e13884 : Expr := (Expr.app e13883 e13131)
private abbrev e13885 : Expr := (Expr.app e13884 e56)
private abbrev e13886 : Expr := (Expr.app e13096 e612)
private abbrev e13887 : Expr := (Expr.app e13096 e5)
private abbrev e13888 : Expr := (Expr.app e13096 e33)
private abbrev e13889 : Expr := (Expr.pi e13887 e13888)
private abbrev e13890 : Expr := (Expr.pi e1 e13889)
private abbrev e13891 : Expr := (Expr.app e13097 e8)
private abbrev e13892 : Expr := (Expr.app e13891 e7)
private abbrev e13893 : Expr := (Expr.app e13892 e5)
private abbrev e13894 : Expr := (Expr.app e521 e13893)
private abbrev e13895 : Expr := (Expr.lam e1 e13894)
private abbrev e13896 : Expr := (Expr.lam e13890 e13895)
private abbrev e13897 : Expr := (Expr.lam e13886 e13896)
private abbrev e13898 : Expr := (Expr.app e13897 e13124)
private abbrev e13899 : Expr := (Expr.app e13125 e7)
private abbrev e13900 : Expr := (Expr.app e13899 e5)
private abbrev e13901 : Expr := (Expr.app e521 e13900)
private abbrev e13902 : Expr := (Expr.lam e1 e13901)
private abbrev e13903 : Expr := (Expr.lam e13890 e13902)
private abbrev e13904 : Expr := (Expr.app e13903 e13131)
private abbrev e13905 : Expr := (Expr.app e13131 e5)
private abbrev e13906 : Expr := (Expr.app e13132 e5)
private abbrev e13907 : Expr := (Expr.app e13905 e13906)
private abbrev e13908 : Expr := (Expr.lam e1 e13907)
private abbrev e13909 : Expr := (Expr.app e13908 e56)
private abbrev e13910 : Expr := (Expr.app e13131 e56)
private abbrev e13911 : Expr := (Expr.app e13132 e56)
private abbrev e13912 : Expr := (Expr.app e13910 e13911)
private abbrev e13913 : Expr := (Expr.app e1718 e56)
private abbrev e13914 : Expr := (Expr.app e7826 e13913)
private abbrev e13915 : Expr := (Expr.app e1721 e56)
private abbrev e13916 : Expr := (Expr.app e13914 e13915)
private abbrev e13917 : Expr := (Expr.app e1718 e7910)
private abbrev e13918 : Expr := (Expr.app e7833 e13917)
private abbrev e13919 : Expr := (Expr.app e13918 e13916)
private abbrev e13920 : Expr := (Expr.app e1789 e7910)
private abbrev e13921 : Expr := (Expr.app e13920 e5)
private abbrev e13922 : Expr := (Expr.app e13919 e13921)
private abbrev e13923 : Expr := (Expr.app e13922 e5)
private abbrev e13924 : Expr := (Expr.lam e13916 e13923)
private abbrev e13925 : Expr := (Expr.app e13924 e13911)
private abbrev e13926 : Expr := (Expr.app e13920 e13911)
private abbrev e13927 : Expr := (Expr.app e13919 e13926)
private abbrev e13928 : Expr := (Expr.app e13927 e13911)
private abbrev e13929 : Expr := (Expr.app e13926 e4522)
private abbrev e13930 : Expr := (Expr.app e1788 e7910)
private abbrev e13931 : Expr := (Expr.app e13930 e13911)
private abbrev e13932 : Expr := (Expr.app e13931 e4522)
private abbrev e13933 : Expr := (Expr.app e1721 e7910)
private abbrev e13934 : Expr := (Expr.app e1768 e7910)
private abbrev e13935 : Expr := (Expr.app e13934 e5)
private abbrev e13936 : Expr := (Expr.app e13935 e1773)
private abbrev e13937 : Expr := (Expr.app e13936 e1777)
private abbrev e13938 : Expr := (Expr.app e13937 e1783)
private abbrev e13939 : Expr := (Expr.app e13938 e7)
private abbrev e13940 : Expr := (Expr.lam e1 e13939)
private abbrev e13941 : Expr := (Expr.lam e13933 e13940)
private abbrev e13942 : Expr := (Expr.app e13941 e13911)
private abbrev e13943 : Expr := (Expr.app e13938 e13911)
private abbrev e13944 : Expr := (Expr.lam e1 e13943)
private abbrev e13945 : Expr := (Expr.app e13944 e4522)
private abbrev e13946 : Expr := (Expr.app e13934 e4522)
private abbrev e13947 : Expr := (Expr.app e13946 e1773)
private abbrev e13948 : Expr := (Expr.app e13947 e1777)
private abbrev e13949 : Expr := (Expr.app e13948 e1783)
private abbrev e13950 : Expr := (Expr.app e13949 e13911)
private abbrev e13951 : Expr := (Expr.app e7988 e1744)
private abbrev e13952 : Expr := (Expr.app e13951 e132)
private abbrev e13953 : Expr := (Expr.app e13952 e1530)
private abbrev e13954 : Expr := (Expr.app e7988 e1749)
private abbrev e13955 : Expr := (Expr.app e13954 e132)
private abbrev e13956 : Expr := (Expr.app e13955 e228)
private abbrev e13957 : Expr := (Expr.app e13956 e1753)
private abbrev e13958 : Expr := (Expr.lam e1 e13957)
private abbrev e13959 : Expr := (Expr.app e13953 e13958)
private abbrev e13960 : Expr := (Expr.lam e1734 e13959)
private abbrev e13961 : Expr := (Expr.lam e1730 e13960)
private abbrev e13962 : Expr := (Expr.lam e1727 e13961)
private abbrev e13963 : Expr := (Expr.lam e1 e13962)
private abbrev e13964 : Expr := (Expr.lam e1 e13963)
private abbrev e13965 : Expr := (Expr.lam e7987 e13964)
private abbrev e13966 : Expr := (Expr.app e13965 e1767)
private abbrev e13967 : Expr := (Expr.app e13966 e7910)
private abbrev e13968 : Expr := (Expr.app e13967 e4522)
private abbrev e13969 : Expr := (Expr.app e13968 e1773)
private abbrev e13970 : Expr := (Expr.app e13969 e1777)
private abbrev e13971 : Expr := (Expr.app e13970 e1783)
private abbrev e13972 : Expr := (Expr.app e13971 e13911)
private abbrev e13973 : Expr := (Expr.app e1767 e612)
private abbrev e13974 : Expr := (Expr.app e13973 e5)
private abbrev e13975 : Expr := (Expr.pi e1 e13974)
private abbrev e13976 : Expr := (Expr.app e1767 e76)
private abbrev e13977 : Expr := (Expr.app e13976 e612)
private abbrev e13978 : Expr := (Expr.pi e1 e13977)
private abbrev e13979 : Expr := (Expr.app e1767 e33)
private abbrev e13980 : Expr := (Expr.app e13979 e76)
private abbrev e13981 : Expr := (Expr.pi e1 e13980)
private abbrev e13982 : Expr := (Expr.pi e1 e13981)
private abbrev e13983 : Expr := (Expr.app e1767 e5)
private abbrev e13984 : Expr := (Expr.app e13983 e132)
private abbrev e13985 : Expr := (Expr.lam e1 e13984)
private abbrev e13986 : Expr := (Expr.app e7988 e13985)
private abbrev e13987 : Expr := (Expr.app e13986 e132)
private abbrev e13988 : Expr := (Expr.app e13987 e1530)
private abbrev e13989 : Expr := (Expr.app e13979 e5)
private abbrev e13990 : Expr := (Expr.lam e1 e13989)
private abbrev e13991 : Expr := (Expr.app e7988 e13990)
private abbrev e13992 : Expr := (Expr.app e13991 e132)
private abbrev e13993 : Expr := (Expr.app e13992 e228)
private abbrev e13994 : Expr := (Expr.app e13993 e1753)
private abbrev e13995 : Expr := (Expr.lam e1 e13994)
private abbrev e13996 : Expr := (Expr.app e13988 e13995)
private abbrev e13997 : Expr := (Expr.lam e13982 e13996)
private abbrev e13998 : Expr := (Expr.lam e13978 e13997)
private abbrev e13999 : Expr := (Expr.lam e13975 e13998)
private abbrev e14000 : Expr := (Expr.lam e1 e13999)
private abbrev e14001 : Expr := (Expr.lam e1 e14000)
private abbrev e14002 : Expr := (Expr.app e14001 e7910)
private abbrev e14003 : Expr := (Expr.app e13986 e7910)
private abbrev e14004 : Expr := (Expr.app e14003 e1530)
private abbrev e14005 : Expr := (Expr.app e14004 e13995)
private abbrev e14006 : Expr := (Expr.lam e13982 e14005)
private abbrev e14007 : Expr := (Expr.lam e13978 e14006)
private abbrev e14008 : Expr := (Expr.lam e13975 e14007)
private abbrev e14009 : Expr := (Expr.lam e1 e14008)
private abbrev e14010 : Expr := (Expr.app e14009 e4522)
private abbrev e14011 : Expr := (Expr.app e13983 e4522)
private abbrev e14012 : Expr := (Expr.lam e1 e14011)
private abbrev e14013 : Expr := (Expr.app e7988 e14012)
private abbrev e14014 : Expr := (Expr.app e14013 e7910)
private abbrev e14015 : Expr := (Expr.app e8 e4522)
private abbrev e14016 : Expr := (Expr.app e14014 e14015)
private abbrev e14017 : Expr := (Expr.app e13991 e4522)
private abbrev e14018 : Expr := (Expr.app e14017 e228)
private abbrev e14019 : Expr := (Expr.app e14018 e1753)
private abbrev e14020 : Expr := (Expr.lam e1 e14019)
private abbrev e14021 : Expr := (Expr.app e14016 e14020)
private abbrev e14022 : Expr := (Expr.lam e13982 e14021)
private abbrev e14023 : Expr := (Expr.lam e13978 e14022)
private abbrev e14024 : Expr := (Expr.lam e13975 e14023)
private abbrev e14025 : Expr := (Expr.app e14024 e1773)
private abbrev e14026 : Expr := (Expr.app e1773 e4522)
private abbrev e14027 : Expr := (Expr.app e14014 e14026)
private abbrev e14028 : Expr := (Expr.app e14027 e14020)
private abbrev e14029 : Expr := (Expr.lam e13982 e14028)
private abbrev e14030 : Expr := (Expr.lam e13978 e14029)
private abbrev e14031 : Expr := (Expr.app e14030 e1777)
private abbrev e14032 : Expr := (Expr.app e1777 e5)
private abbrev e14033 : Expr := (Expr.app e14017 e14032)
private abbrev e14034 : Expr := (Expr.app e14033 e1753)
private abbrev e14035 : Expr := (Expr.lam e1 e14034)
private abbrev e14036 : Expr := (Expr.app e14027 e14035)
private abbrev e14037 : Expr := (Expr.lam e13982 e14036)
private abbrev e14038 : Expr := (Expr.app e14037 e1783)
private abbrev e14039 : Expr := (Expr.app e1783 e7)
private abbrev e14040 : Expr := (Expr.app e14039 e5)
private abbrev e14041 : Expr := (Expr.lam e1 e14040)
private abbrev e14042 : Expr := (Expr.app e14033 e14041)
private abbrev e14043 : Expr := (Expr.lam e1 e14042)
private abbrev e14044 : Expr := (Expr.app e14027 e14043)
private abbrev e14045 : Expr := (Expr.app e14044 e13911)
private abbrev e14046 : Expr := (Expr.app e8059 e14012)
private abbrev e14047 : Expr := (Expr.app e14046 e7910)
private abbrev e14048 : Expr := (Expr.app e14047 e14026)
private abbrev e14049 : Expr := (Expr.app e14048 e14043)
private abbrev e14050 : Expr := (Expr.app e14049 e13911)
private abbrev e14051 : Expr := (Expr.app e14012 e612)
private abbrev e14052 : Expr := (Expr.app e14012 e76)
private abbrev e14053 : Expr := (Expr.pi e1 e14052)
private abbrev e14054 : Expr := (Expr.app e7825 e14012)
private abbrev e14055 : Expr := (Expr.app e14054 e7)
private abbrev e14056 : Expr := (Expr.app e14012 e5)
private abbrev e14057 : Expr := (Expr.lam e14056 e216)
private abbrev e14058 : Expr := (Expr.lam e1 e14057)
private abbrev e14059 : Expr := (Expr.app e14055 e14058)
private abbrev e14060 : Expr := (Expr.app e14059 e8)
private abbrev e14061 : Expr := (Expr.lam e14053 e14060)
private abbrev e14062 : Expr := (Expr.lam e14051 e14061)
private abbrev e14063 : Expr := (Expr.lam e1 e14062)
private abbrev e14064 : Expr := (Expr.app e14063 e7910)
private abbrev e14065 : Expr := (Expr.app e14059 e7910)
private abbrev e14066 : Expr := (Expr.lam e14053 e14065)
private abbrev e14067 : Expr := (Expr.lam e14051 e14066)
private abbrev e14068 : Expr := (Expr.app e14067 e14026)
private abbrev e14069 : Expr := (Expr.app e14054 e14026)
private abbrev e14070 : Expr := (Expr.app e14069 e14058)
private abbrev e14071 : Expr := (Expr.app e14070 e7910)
private abbrev e14072 : Expr := (Expr.lam e14053 e14071)
private abbrev e14073 : Expr := (Expr.app e14072 e14043)
private abbrev e14074 : Expr := (Expr.app e14043 e7)
private abbrev e14075 : Expr := (Expr.lam e14056 e14074)
private abbrev e14076 : Expr := (Expr.lam e1 e14075)
private abbrev e14077 : Expr := (Expr.app e14069 e14076)
private abbrev e14078 : Expr := (Expr.app e14077 e7910)
private abbrev e14079 : Expr := (Expr.app e7919 e14012)
private abbrev e14080 : Expr := (Expr.app e14079 e14026)
private abbrev e14081 : Expr := (Expr.app e14080 e14076)
private abbrev e14082 : Expr := (Expr.app e14081 e56)
private abbrev e14083 : Expr := (Expr.app e14012 e33)
private abbrev e14084 : Expr := (Expr.pi e14056 e14083)
private abbrev e14085 : Expr := (Expr.pi e1 e14084)
private abbrev e14086 : Expr := (Expr.app e14054 e8)
private abbrev e14087 : Expr := (Expr.app e14086 e7)
private abbrev e14088 : Expr := (Expr.app e14087 e5)
private abbrev e14089 : Expr := (Expr.app e521 e14088)
private abbrev e14090 : Expr := (Expr.lam e1 e14089)
private abbrev e14091 : Expr := (Expr.lam e14085 e14090)
private abbrev e14092 : Expr := (Expr.lam e14051 e14091)
private abbrev e14093 : Expr := (Expr.app e14092 e14026)
private abbrev e14094 : Expr := (Expr.app e14069 e7)
private abbrev e14095 : Expr := (Expr.app e14094 e5)
private abbrev e14096 : Expr := (Expr.app e521 e14095)
private abbrev e14097 : Expr := (Expr.lam e1 e14096)
private abbrev e14098 : Expr := (Expr.lam e14085 e14097)
private abbrev e14099 : Expr := (Expr.app e14098 e14076)
private abbrev e14100 : Expr := (Expr.app e14076 e5)
private abbrev e14101 : Expr := (Expr.app e14077 e5)
private abbrev e14102 : Expr := (Expr.app e14100 e14101)
private abbrev e14103 : Expr := (Expr.lam e1 e14102)
private abbrev e14104 : Expr := (Expr.app e14103 e56)
private abbrev e14105 : Expr := (Expr.app e14076 e56)
private abbrev e14106 : Expr := (Expr.app e14077 e56)
private abbrev e14107 : Expr := (Expr.app e14105 e14106)
private abbrev e14108 : Expr := (Expr.app e14012 e56)
private abbrev e14109 : Expr := (Expr.app e14043 e56)
private abbrev e14110 : Expr := (Expr.lam e14108 e14109)
private abbrev e14111 : Expr := (Expr.app e14110 e14106)
private abbrev e14112 : Expr := (Expr.app e1767 e7910)
private abbrev e14113 : Expr := (Expr.app e14112 e5)
private abbrev e14114 : Expr := (Expr.lam e1 e14113)
private abbrev e14115 : Expr := (Expr.app e7988 e14114)
private abbrev e14116 : Expr := (Expr.app e14115 e4522)
private abbrev e14117 : Expr := (Expr.app e1777 e56)
private abbrev e14118 : Expr := (Expr.app e14116 e14117)
private abbrev e14119 : Expr := (Expr.app e1783 e56)
private abbrev e14120 : Expr := (Expr.app e14119 e5)
private abbrev e14121 : Expr := (Expr.lam e1 e14120)
private abbrev e14122 : Expr := (Expr.app e14118 e14121)
private abbrev e14123 : Expr := (Expr.app e14122 e13911)
private abbrev e14124 : Expr := (Expr.app e8059 e14114)
private abbrev e14125 : Expr := (Expr.app e14124 e4522)
private abbrev e14126 : Expr := (Expr.app e14125 e14117)
private abbrev e14127 : Expr := (Expr.app e14126 e14121)
private abbrev e14128 : Expr := (Expr.app e14127 e13911)
private abbrev e14129 : Expr := (Expr.app e14114 e612)
private abbrev e14130 : Expr := (Expr.app e14114 e76)
private abbrev e14131 : Expr := (Expr.pi e1 e14130)
private abbrev e14132 : Expr := (Expr.app e7825 e14114)
private abbrev e14133 : Expr := (Expr.app e14132 e7)
private abbrev e14134 : Expr := (Expr.app e14114 e5)
private abbrev e14135 : Expr := (Expr.lam e14134 e216)
private abbrev e14136 : Expr := (Expr.lam e1 e14135)
private abbrev e14137 : Expr := (Expr.app e14133 e14136)
private abbrev e14138 : Expr := (Expr.app e14137 e8)
private abbrev e14139 : Expr := (Expr.lam e14131 e14138)
private abbrev e14140 : Expr := (Expr.lam e14129 e14139)
private abbrev e14141 : Expr := (Expr.lam e1 e14140)
private abbrev e14142 : Expr := (Expr.app e14141 e4522)
private abbrev e14143 : Expr := (Expr.app e14137 e4522)
private abbrev e14144 : Expr := (Expr.lam e14131 e14143)
private abbrev e14145 : Expr := (Expr.lam e14129 e14144)
private abbrev e14146 : Expr := (Expr.app e14145 e14117)
private abbrev e14147 : Expr := (Expr.app e14132 e14117)
private abbrev e14148 : Expr := (Expr.app e14147 e14136)
private abbrev e14149 : Expr := (Expr.app e14148 e4522)
private abbrev e14150 : Expr := (Expr.lam e14131 e14149)
private abbrev e14151 : Expr := (Expr.app e14150 e14121)
private abbrev e14152 : Expr := (Expr.app e14121 e7)
private abbrev e14153 : Expr := (Expr.lam e14134 e14152)
private abbrev e14154 : Expr := (Expr.lam e1 e14153)
private abbrev e14155 : Expr := (Expr.app e14147 e14154)
private abbrev e14156 : Expr := (Expr.app e14155 e4522)
private abbrev e14157 : Expr := (Expr.app e14156 e13911)
private abbrev e14158 : Expr := (Expr.pi e10655 e122)
private abbrev e13597 : Expr := (Expr.app e13579 e13596)
private abbrev e14166 : Expr := (Expr.pi e4532 e4525)
private abbrev e13584 : Expr := (Expr.app e2000 e4524)
private abbrev e14159 : Expr := (Expr.fvar 2 e4532)
private abbrev e14160 : Expr := (Expr.app e13584 e14159)
private abbrev e14161 : Expr := (Expr.app e13563 e14160)
private abbrev e14162 : Expr := (Expr.app e14161 e13566)
private abbrev e14163 : Expr := (Expr.app e14162 e4353)
private abbrev e14167 : Expr := (Expr.app e4523 e14163)
private abbrev e14168 : Expr := (Expr.app e193 e14167)
private abbrev e14169 : Expr := (Expr.app e41 e14163)
private abbrev e14170 : Expr := (Expr.app e14169 e4522)
private abbrev e14171 : Expr := (Expr.pi e14168 e14170)
private abbrev e14164 : Expr := (Expr.app e8899 e14163)
private abbrev e14172 : Expr := (Expr.app e4566 e14163)
private abbrev e14173 : Expr := (Expr.app e4579 e14163)
private abbrev e14174 : Expr := (Expr.app e4581 e14163)
private abbrev e14175 : Expr := (Expr.app e13678 e14160)
private abbrev e14176 : Expr := (Expr.app e14175 e13566)
private abbrev e14177 : Expr := (Expr.app e14176 e4353)
private abbrev e14178 : Expr := (Expr.app e13699 e14160)
private abbrev e14179 : Expr := (Expr.app e13691 e14160)
private abbrev e14180 : Expr := (Expr.app e14179 e13693)
private abbrev e14181 : Expr := (Expr.app e14180 e13695)
private abbrev e14182 : Expr := (Expr.lam e1 e14181)
private abbrev e14183 : Expr := (Expr.lam e1 e14182)
private abbrev e14184 : Expr := (Expr.app e14183 e13566)
private abbrev e14185 : Expr := (Expr.app e14179 e13707)
private abbrev e14186 : Expr := (Expr.app e14185 e13695)
private abbrev e14187 : Expr := (Expr.lam e1 e14186)
private abbrev e14188 : Expr := (Expr.app e14187 e4353)
private abbrev e14189 : Expr := (Expr.app e14185 e13712)
private abbrev e14190 : Expr := (Expr.app e13714 e14160)
private abbrev e14191 : Expr := (Expr.app e14190 e13707)
private abbrev e14192 : Expr := (Expr.app e14191 e13712)
private abbrev e14193 : Expr := (Expr.app e13754 e14160)
private abbrev e14194 : Expr := (Expr.app e13744 e14160)
private abbrev e14195 : Expr := (Expr.app e13743 e14194)
private abbrev e14196 : Expr := (Expr.app e14195 e5)
private abbrev e14197 : Expr := (Expr.app e14196 e7)
private abbrev e14198 : Expr := (Expr.app e13749 e14160)
private abbrev e14199 : Expr := (Expr.app e14197 e14198)
private abbrev e14200 : Expr := (Expr.lam e13740 e14199)
private abbrev e14201 : Expr := (Expr.lam e13739 e14200)
private abbrev e14202 : Expr := (Expr.app e14201 e13707)
private abbrev e14203 : Expr := (Expr.app e14196 e13707)
private abbrev e14204 : Expr := (Expr.app e14203 e14198)
private abbrev e14205 : Expr := (Expr.lam e13740 e14204)
private abbrev e14206 : Expr := (Expr.app e14205 e13712)
private abbrev e14207 : Expr := (Expr.app e14195 e13712)
private abbrev e14208 : Expr := (Expr.app e14207 e13707)
private abbrev e14209 : Expr := (Expr.app e14208 e14198)
private abbrev e14210 : Expr := (Expr.app e13772 e14194)
private abbrev e14211 : Expr := (Expr.app e14210 e13712)
private abbrev e14212 : Expr := (Expr.app e14211 e13707)
private abbrev e14213 : Expr := (Expr.app e14212 e14198)
private abbrev e14214 : Expr := (Expr.app e13802 e14194)
private abbrev e14215 : Expr := (Expr.app e13798 e14194)
private abbrev e14216 : Expr := (Expr.lam e13795 e14215)
private abbrev e14217 : Expr := (Expr.lam e13794 e14216)
private abbrev e14218 : Expr := (Expr.app e14217 e13712)
private abbrev e14219 : Expr := (Expr.app e13809 e14194)
private abbrev e14220 : Expr := (Expr.lam e13795 e14219)
private abbrev e14221 : Expr := (Expr.app e14220 e13707)
private abbrev e14222 : Expr := (Expr.app e13813 e14194)
private abbrev e14223 : Expr := (Expr.app e13815 e14160)
private abbrev e14224 : Expr := (Expr.app e13817 e14160)
private abbrev e14225 : Expr := (Expr.proj 162 0 e14160)
private abbrev e14226 : Expr := (Expr.app e1486 e4524)
private abbrev e14227 : Expr := (Expr.app e14226 e14159)
private abbrev e14228 : Expr := (Expr.lam e4532 e4534)
private abbrev e14229 : Expr := (Expr.app e14228 e14159)
private abbrev e14230 : Expr := (Expr.app e4533 e14159)
private abbrev e4739 : Expr := (Expr.lam e153 e7)
private abbrev e4740 : Expr := (Expr.lam e152 e4739)
private abbrev e4742 : Expr := (Expr.lam e4642 e4740)
private abbrev e14231 : Expr := (Expr.app e4742 e13742)
private abbrev e14232 : Expr := (Expr.app e14231 e13712)
private abbrev e14233 : Expr := (Expr.app e14232 e13707)
private abbrev e14234 : Expr := (Expr.lam e13795 e7)
private abbrev e14235 : Expr := (Expr.lam e13794 e14234)
private abbrev e14236 : Expr := (Expr.app e14235 e13712)
private abbrev e14237 : Expr := (Expr.lam e13795 e13712)
private abbrev e14238 : Expr := (Expr.app e14237 e13707)
private abbrev e14239 : Expr := (Expr.app e13712 e14198)
private abbrev e14165 : Expr := (Expr.app e14164 e14159)
private abbrev e13585 : Expr := (Expr.app e13584 e5)
private abbrev e13586 : Expr := (Expr.app e13563 e13585)
private abbrev e13587 : Expr := (Expr.app e13586 e13566)
private abbrev e13588 : Expr := (Expr.app e13587 e4353)
private abbrev e14240 : Expr := (Expr.app e41 e13588)
private abbrev e14241 : Expr := (Expr.app e14240 e4522)
private abbrev e14242 : Expr := (Expr.pi e4532 e14241)
private abbrev e13589 : Expr := (Expr.app e8899 e13588)
private abbrev e13590 : Expr := (Expr.app e13589 e5)
private abbrev e13591 : Expr := (Expr.lam e4532 e13590)
private abbrev e14244 : Expr := (Expr.app e13563 e14230)
private abbrev e14245 : Expr := (Expr.app e14244 e13566)
private abbrev e14246 : Expr := (Expr.app e14245 e4353)
private abbrev e14247 : Expr := (Expr.app e41 e14246)
private abbrev e14248 : Expr := (Expr.app e14247 e4522)
private abbrev e14243 : Expr := (Expr.app e13577 e14230)
private abbrev e14249 : Expr := (Expr.app e4391 e14246)
private abbrev e14250 : Expr := (Expr.app e14249 e4522)
private abbrev e14251 : Expr := (Expr.app e4391 e14163)
private abbrev e14252 : Expr := (Expr.app e14251 e4522)
private abbrev e14253 : Expr := (Expr.app e4396 e14163)
private abbrev e14254 : Expr := (Expr.app e14253 e4522)
private abbrev e14255 : Expr := (Expr.app e4396 e14246)
private abbrev e14256 : Expr := (Expr.app e14255 e4522)
private abbrev e14257 : Expr := (Expr.app e38 e14246)
private abbrev e14258 : Expr := (Expr.app e14257 e4522)
private abbrev e14259 : Expr := (Expr.app e38 e14163)
private abbrev e14260 : Expr := (Expr.app e14259 e4522)
private abbrev e13598 : Expr := (Expr.app e13597 e13591)
private abbrev e13599 : Expr := (Expr.letE e13570 e13598 e5)
private abbrev e14261 : Expr := (Expr.pi e8782 e13617)
private abbrev e13581 : Expr := (Expr.app e13580 e7)
private abbrev e13582 : Expr := (Expr.lam e4524 e13581)
private abbrev e13583 : Expr := (Expr.app e13579 e13582)
private abbrev e13592 : Expr := (Expr.app e13583 e13591)
private abbrev e13593 : Expr := (Expr.letE e13570 e13592 e5)
private abbrev e13594 : Expr := (Expr.lam e8782 e13593)
private abbrev e13535 : Expr := (Expr.app e2247 e4503)
private abbrev e13536 : Expr := (Expr.app e13535 e5)
private abbrev e13537 : Expr := (Expr.app e13527 e8)
private abbrev e13538 : Expr := (Expr.app e13536 e13537)
private abbrev e13539 : Expr := (Expr.app e13538 e4353)
private abbrev e13540 : Expr := (Expr.app e41 e13539)
private abbrev e13541 : Expr := (Expr.app e13540 e8)
private abbrev e13542 : Expr := (Expr.lam e4502 e13541)
private abbrev e2311 : Expr := (Expr.app e1808 e7)
private abbrev e13525 : Expr := (Expr.app e2311 e4353)
private abbrev e14262 : Expr := (Expr.app e13542 e13525)
private abbrev e14263 : Expr := (Expr.pi e330 e14262)
private abbrev e14264 : Expr := (Expr.pi e1 e14263)
private abbrev e13524 : Expr := (Expr.app e2247 e4501)
private abbrev e13526 : Expr := (Expr.app e13524 e13525)
private abbrev e13529 : Expr := (Expr.app e13526 e13528)
private abbrev e13530 : Expr := (Expr.app e13529 e4353)
private abbrev e13531 : Expr := (Expr.app e41 e13530)
private abbrev e13532 : Expr := (Expr.app e13531 e7)
private abbrev e13534 : Expr := (Expr.app e13533 e7)
private abbrev e13543 : Expr := (Expr.app e13534 e13542)
private abbrev e13544 : Expr := (Expr.app e13543 e13525)
private abbrev e13546 : Expr := (Expr.app e13545 e8)
private abbrev e13547 : Expr := (Expr.app e13546 e7)
private abbrev e13548 : Expr := (Expr.lam e4501 e13547)
private abbrev e13549 : Expr := (Expr.app e13544 e13548)
private abbrev e13550 : Expr := (Expr.app e193 e4501)
private abbrev e2341 : Expr := (Expr.app e1998 e8)
private abbrev e13551 : Expr := (Expr.app e2000 e4503)
private abbrev e13552 : Expr := (Expr.app e13551 e5)
private abbrev e13553 : Expr := (Expr.app e13535 e13552)
private abbrev e13554 : Expr := (Expr.app e13553 e13537)
private abbrev e13555 : Expr := (Expr.app e13554 e4353)
private abbrev e13556 : Expr := (Expr.app e2341 e13555)
private abbrev e13557 : Expr := (Expr.app e13556 e5)
private abbrev e13558 : Expr := (Expr.lam e13550 e13557)
private abbrev e13559 : Expr := (Expr.app e13549 e13558)
private abbrev e13560 : Expr := (Expr.letE e13532 e13559 e5)
private abbrev e13561 : Expr := (Expr.lam e330 e13560)
private abbrev e13562 : Expr := (Expr.lam e1 e13561)
private abbrev e2323 : Expr := (Expr.app e2247 e254)
private abbrev e2324 : Expr := (Expr.app e2323 e5)
private abbrev e2325 : Expr := (Expr.app e2048 e253)
private abbrev e2326 : Expr := (Expr.app e2325 e8)
private abbrev e2327 : Expr := (Expr.app e2324 e2326)
private abbrev e2328 : Expr := (Expr.app e2327 e253)
private abbrev e2329 : Expr := (Expr.app e41 e2328)
private abbrev e2330 : Expr := (Expr.app e2329 e8)
private abbrev e2331 : Expr := (Expr.lam e251 e2330)
private abbrev e2312 : Expr := (Expr.app e2311 e100)
private abbrev e14265 : Expr := (Expr.app e2331 e2312)
private abbrev e14266 : Expr := (Expr.pi e330 e14265)
private abbrev e14267 : Expr := (Expr.pi e1 e14266)
private abbrev e14268 : Expr := (Expr.pi e1 e14267)
private abbrev e2310 : Expr := (Expr.app e2247 e250)
private abbrev e2313 : Expr := (Expr.app e2310 e2312)
private abbrev e2314 : Expr := (Expr.app e2048 e100)
private abbrev e2315 : Expr := (Expr.app e2314 e7)
private abbrev e2316 : Expr := (Expr.app e2313 e2315)
private abbrev e2317 : Expr := (Expr.app e2316 e100)
private abbrev e2318 : Expr := (Expr.app e41 e2317)
private abbrev e2319 : Expr := (Expr.app e2318 e7)
private abbrev e2321 : Expr := (Expr.app e2320 e8)
private abbrev e2322 : Expr := (Expr.app e2321 e7)
private abbrev e2332 : Expr := (Expr.app e2322 e2331)
private abbrev e2333 : Expr := (Expr.app e2332 e2312)
private abbrev e2335 : Expr := (Expr.app e2334 e253)
private abbrev e2336 : Expr := (Expr.app e2335 e8)
private abbrev e2337 : Expr := (Expr.app e2336 e7)
private abbrev e2338 : Expr := (Expr.lam e250 e2337)
private abbrev e2339 : Expr := (Expr.app e2333 e2338)
private abbrev e2340 : Expr := (Expr.app e193 e250)
private abbrev e2342 : Expr := (Expr.app e2000 e254)
private abbrev e2343 : Expr := (Expr.app e2342 e5)
private abbrev e2344 : Expr := (Expr.app e2323 e2343)
private abbrev e2345 : Expr := (Expr.app e2344 e2326)
private abbrev e2346 : Expr := (Expr.app e2345 e253)
private abbrev e2347 : Expr := (Expr.app e2341 e2346)
private abbrev e2348 : Expr := (Expr.app e2347 e5)
private abbrev e2349 : Expr := (Expr.lam e2340 e2348)
private abbrev e2350 : Expr := (Expr.app e2339 e2349)
private abbrev e2351 : Expr := (Expr.letE e2319 e2350 e5)
private abbrev e2352 : Expr := (Expr.lam e330 e2351)
private abbrev e2353 : Expr := (Expr.lam e1 e2352)
private abbrev e2354 : Expr := (Expr.lam e1 e2353)
private abbrev e14278 : Expr := (Expr.app e2268 e4353)
private abbrev e14279 : Expr := (Expr.app e14278 e7)
private abbrev e14280 : Expr := (Expr.app e41 e14279)
private abbrev e14281 : Expr := (Expr.app e14280 e7)
private abbrev e14282 : Expr := (Expr.lam e330 e14281)
private abbrev e14283 : Expr := (Expr.lam e1 e14282)
private abbrev e14269 : Expr := (Expr.app e2300 e4353)
private abbrev e14284 : Expr := (Expr.app e14283 e4522)
private abbrev e14274 : Expr := (Expr.app e14269 e4522)
private abbrev e14285 : Expr := (Expr.app e14278 e4522)
private abbrev e14286 : Expr := (Expr.app e41 e14285)
private abbrev e14287 : Expr := (Expr.app e14286 e4522)
private abbrev e14288 : Expr := (Expr.lam e8782 e14287)
private abbrev e14289 : Expr := (Expr.app e14288 e8793)
private abbrev e14277 : Expr := (Expr.app e14274 e8793)
private abbrev e14290 : Expr := (Expr.app e4391 e14285)
private abbrev e14291 : Expr := (Expr.app e14290 e4522)
private abbrev e14292 : Expr := (Expr.app e4391 e13568)
private abbrev e14293 : Expr := (Expr.app e14292 e4522)
private abbrev e14294 : Expr := (Expr.app e4396 e13568)
private abbrev e14295 : Expr := (Expr.app e14294 e4522)
private abbrev e14296 : Expr := (Expr.app e4396 e14285)
private abbrev e14297 : Expr := (Expr.app e14296 e4522)
private abbrev e14298 : Expr := (Expr.app e38 e14285)
private abbrev e14299 : Expr := (Expr.app e14298 e4522)
private abbrev e14300 : Expr := (Expr.app e38 e13568)
private abbrev e14301 : Expr := (Expr.app e14300 e4522)
private abbrev e14302 : Expr := (Expr.app e13337 e4353)
private abbrev e14303 : Expr := (Expr.app e14302 e4522)
private abbrev e14304 : Expr := (Expr.app e13349 e4353)
private abbrev e14305 : Expr := (Expr.app e14304 e4522)
private abbrev e14306 : Expr := (Expr.app e13384 e4353)
private abbrev e14307 : Expr := (Expr.app e13380 e4353)
private abbrev e14308 : Expr := (Expr.app e14307 e5)
private abbrev e14309 : Expr := (Expr.lam e1 e14308)
private abbrev e14310 : Expr := (Expr.app e14309 e4522)
private abbrev e14311 : Expr := (Expr.app e14307 e4522)
private abbrev e14312 : Expr := (Expr.app e13395 e4353)
private abbrev e14313 : Expr := (Expr.app e14312 e4522)
private abbrev e14314 : Expr := (Expr.app e13400 e4353)
private abbrev e14315 : Expr := (Expr.app e14314 e4522)
private abbrev e14316 : Expr := (Expr.app e2264 e4353)
private abbrev e14317 : Expr := (Expr.app e14316 e4522)
private abbrev e14320 : Expr := (Expr.app e2222 e4353)
private abbrev e14321 : Expr := (Expr.app e14320 e5)
private abbrev e14322 : Expr := (Expr.app e14321 e2225)
private abbrev e14323 : Expr := (Expr.app e14322 e2260)
private abbrev e14324 : Expr := (Expr.lam e1 e14323)
private abbrev e14318 : Expr := (Expr.app e2263 e4353)
private abbrev e14325 : Expr := (Expr.app e14324 e4522)
private abbrev e14319 : Expr := (Expr.app e14318 e4522)
private abbrev e14326 : Expr := (Expr.app e14320 e4522)
private abbrev e14327 : Expr := (Expr.app e14326 e2225)
private abbrev e14328 : Expr := (Expr.app e14327 e2260)
private abbrev e14329 : Expr := (Expr.app e13425 e4353)
private abbrev e14330 : Expr := (Expr.app e14329 e4522)
private abbrev e14331 : Expr := (Expr.app e14330 e2225)
private abbrev e14332 : Expr := (Expr.app e14331 e2260)
private abbrev e14333 : Expr := (Expr.app e13449 e4353)
private abbrev e14334 : Expr := (Expr.app e13442 e4353)
private abbrev e14335 : Expr := (Expr.app e14334 e175)
private abbrev e14336 : Expr := (Expr.app e14335 e2212)
private abbrev e14337 : Expr := (Expr.lam e13438 e14336)
private abbrev e14338 : Expr := (Expr.lam e13432 e14337)
private abbrev e14339 : Expr := (Expr.lam e1 e14338)
private abbrev e14340 : Expr := (Expr.app e14339 e4522)
private abbrev e14341 : Expr := (Expr.app e13439 e4522)
private abbrev e14342 : Expr := (Expr.lam e1 e14341)
private abbrev e14343 : Expr := (Expr.app e7988 e14342)
private abbrev e14344 : Expr := (Expr.app e14343 e4353)
private abbrev e14345 : Expr := (Expr.app e7 e4522)
private abbrev e14346 : Expr := (Expr.app e14344 e14345)
private abbrev e14347 : Expr := (Expr.app e2210 e4522)
private abbrev e14348 : Expr := (Expr.lam e1 e14347)
private abbrev e14349 : Expr := (Expr.app e14346 e14348)
private abbrev e14350 : Expr := (Expr.lam e13438 e14349)
private abbrev e14351 : Expr := (Expr.lam e13432 e14350)
private abbrev e14352 : Expr := (Expr.app e14351 e2225)
private abbrev e14353 : Expr := (Expr.app e2225 e4522)
private abbrev e14354 : Expr := (Expr.app e14344 e14353)
private abbrev e14355 : Expr := (Expr.app e14354 e14348)
private abbrev e14356 : Expr := (Expr.lam e13438 e14355)
private abbrev e14357 : Expr := (Expr.app e14356 e2260)
private abbrev e14358 : Expr := (Expr.app e13477 e4522)
private abbrev e14359 : Expr := (Expr.lam e1 e14358)
private abbrev e14360 : Expr := (Expr.app e14354 e14359)
private abbrev e14361 : Expr := (Expr.app e8059 e14342)
private abbrev e14362 : Expr := (Expr.app e14361 e4353)
private abbrev e14363 : Expr := (Expr.app e14362 e14353)
private abbrev e14364 : Expr := (Expr.app e14363 e14359)
private abbrev e14365 : Expr := (Expr.app e14342 e612)
private abbrev e14366 : Expr := (Expr.app e14342 e76)
private abbrev e14367 : Expr := (Expr.pi e1 e14366)
private abbrev e14368 : Expr := (Expr.app e7825 e14342)
private abbrev e14369 : Expr := (Expr.app e14368 e7)
private abbrev e14370 : Expr := (Expr.app e14342 e5)
private abbrev e14371 : Expr := (Expr.lam e14370 e216)
private abbrev e14372 : Expr := (Expr.lam e1 e14371)
private abbrev e14373 : Expr := (Expr.app e14369 e14372)
private abbrev e14374 : Expr := (Expr.app e14373 e8)
private abbrev e14375 : Expr := (Expr.lam e14367 e14374)
private abbrev e14376 : Expr := (Expr.lam e14365 e14375)
private abbrev e14377 : Expr := (Expr.lam e1 e14376)
private abbrev e14378 : Expr := (Expr.app e14377 e4353)
private abbrev e14379 : Expr := (Expr.app e14373 e4353)
private abbrev e14380 : Expr := (Expr.lam e14367 e14379)
private abbrev e14381 : Expr := (Expr.lam e14365 e14380)
private abbrev e14382 : Expr := (Expr.app e14381 e14353)
private abbrev e14383 : Expr := (Expr.app e14368 e14353)
private abbrev e14384 : Expr := (Expr.app e14383 e14372)
private abbrev e14385 : Expr := (Expr.app e14384 e4353)
private abbrev e14386 : Expr := (Expr.lam e14367 e14385)
private abbrev e14387 : Expr := (Expr.app e14386 e14359)
private abbrev e14388 : Expr := (Expr.app e14359 e7)
private abbrev e14389 : Expr := (Expr.lam e14370 e14388)
private abbrev e14390 : Expr := (Expr.lam e1 e14389)
private abbrev e14391 : Expr := (Expr.app e14383 e14390)
private abbrev e14392 : Expr := (Expr.app e14391 e4353)
private abbrev e14393 : Expr := (Expr.app e7919 e14342)
private abbrev e14394 : Expr := (Expr.app e14393 e14353)
private abbrev e14395 : Expr := (Expr.app e14394 e14390)
private abbrev e14396 : Expr := (Expr.app e14395 e4352)
private abbrev e14397 : Expr := (Expr.app e14342 e33)
private abbrev e14398 : Expr := (Expr.pi e14370 e14397)
private abbrev e14399 : Expr := (Expr.pi e1 e14398)
private abbrev e14400 : Expr := (Expr.app e14368 e8)
private abbrev e14401 : Expr := (Expr.app e14400 e7)
private abbrev e14402 : Expr := (Expr.app e14401 e5)
private abbrev e14403 : Expr := (Expr.app e521 e14402)
private abbrev e14404 : Expr := (Expr.lam e1 e14403)
private abbrev e14405 : Expr := (Expr.lam e14399 e14404)
private abbrev e14406 : Expr := (Expr.lam e14365 e14405)
private abbrev e14407 : Expr := (Expr.app e14406 e14353)
private abbrev e14408 : Expr := (Expr.app e14383 e7)
private abbrev e14409 : Expr := (Expr.app e14408 e5)
private abbrev e14410 : Expr := (Expr.app e521 e14409)
private abbrev e14411 : Expr := (Expr.lam e1 e14410)
private abbrev e14412 : Expr := (Expr.lam e14399 e14411)
private abbrev e14413 : Expr := (Expr.app e14412 e14390)
private abbrev e14414 : Expr := (Expr.app e14390 e5)
private abbrev e14415 : Expr := (Expr.app e14391 e5)
private abbrev e14416 : Expr := (Expr.app e14414 e14415)
private abbrev e14417 : Expr := (Expr.lam e1 e14416)
private abbrev e14418 : Expr := (Expr.app e14417 e4352)
private abbrev e14419 : Expr := (Expr.app e14390 e4352)
private abbrev e14420 : Expr := (Expr.app e14391 e4352)
private abbrev e14421 : Expr := (Expr.app e14419 e14420)
private abbrev e14422 : Expr := (Expr.app e14342 e4352)
private abbrev e14423 : Expr := (Expr.app e14359 e4352)
private abbrev e14424 : Expr := (Expr.lam e14422 e14423)
private abbrev e14425 : Expr := (Expr.app e14424 e14420)
private abbrev e14426 : Expr := (Expr.app e2260 e4353)
private abbrev e14427 : Expr := (Expr.app e14426 e4352)
private abbrev e14428 : Expr := (Expr.app e1636 e4353)
private abbrev e14429 : Expr := (Expr.app e14427 e14428)
private abbrev e14430 : Expr := (Expr.app e14429 e4522)
private abbrev e7335 : Expr := (Expr.app e737 e4353)
private abbrev e14431 : Expr := (Expr.app e7335 e76)
private abbrev e14432 : Expr := (Expr.app e2247 e4498)
private abbrev e14433 : Expr := (Expr.app e2250 e4353)
private abbrev e14434 : Expr := (Expr.app e14432 e14433)
private abbrev e14435 : Expr := (Expr.app e13527 e5)
private abbrev e14436 : Expr := (Expr.app e14434 e14435)
private abbrev e14437 : Expr := (Expr.app e14436 e4353)
private abbrev e14438 : Expr := (Expr.lam e1 e14437)
private abbrev e14439 : Expr := (Expr.lam e14431 e14438)
private abbrev e14440 : Expr := (Expr.lam e1 e14439)
private abbrev e14441 : Expr := (Expr.app e14440 e4352)
private abbrev e7633 : Expr := (Expr.app e7335 e4353)
private abbrev e14442 : Expr := (Expr.lam e7633 e14438)
private abbrev e14443 : Expr := (Expr.app e14442 e14428)
private abbrev e14444 : Expr := (Expr.app e14438 e4522)
private abbrev e14275 : Expr := (Expr.app e14274 e5)
private abbrev e14276 : Expr := (Expr.pi e8782 e14275)
private abbrev e14270 : Expr := (Expr.app e14269 e7)
private abbrev e14271 : Expr := (Expr.app e14270 e5)
private abbrev e14272 : Expr := (Expr.pi e330 e14271)
private abbrev e14273 : Expr := (Expr.pi e1 e14272)
private abbrev e13263 : Expr := (Expr.app e13262 e2354)
private abbrev e14445 : Expr := (Expr.app e13294 e5)
private abbrev e14446 : Expr := (Expr.pi e8782 e14445)
private abbrev e13257 : Expr := (Expr.app e13256 e5)
private abbrev e13258 : Expr := (Expr.app e13257 e2308)
private abbrev e13259 : Expr := (Expr.app e13258 e2354)
private abbrev e13260 : Expr := (Expr.lam e8782 e13259)
private abbrev e14447 : Expr := (Expr.app e13287 e7)
private abbrev e14448 : Expr := (Expr.app e14447 e5)
private abbrev e14449 : Expr := (Expr.pi e330 e14448)
private abbrev e14450 : Expr := (Expr.pi e1 e14449)
private abbrev e13250 : Expr := (Expr.app e13249 e7)
private abbrev e13251 : Expr := (Expr.app e13250 e5)
private abbrev e13252 : Expr := (Expr.app e13251 e2308)
private abbrev e13253 : Expr := (Expr.app e13252 e2354)
private abbrev e13254 : Expr := (Expr.lam e330 e13253)
private abbrev e13255 : Expr := (Expr.lam e1 e13254)
private abbrev e14451 : Expr := (Expr.app e2300 e8)
private abbrev e14452 : Expr := (Expr.app e14451 e7)
private abbrev e14453 : Expr := (Expr.app e14452 e5)
private abbrev e14454 : Expr := (Expr.pi e330 e14453)
private abbrev e14455 : Expr := (Expr.pi e1 e14454)
private abbrev e14456 : Expr := (Expr.pi e1 e14455)
private abbrev e2302 : Expr := (Expr.app e2301 e8)
private abbrev e2303 : Expr := (Expr.app e2302 e7)
private abbrev e2304 : Expr := (Expr.app e2303 e5)
private abbrev e2309 : Expr := (Expr.app e2304 e2308)
private abbrev e2355 : Expr := (Expr.app e2309 e2354)
private abbrev e2356 : Expr := (Expr.lam e330 e2355)
private abbrev e2357 : Expr := (Expr.lam e1 e2356)
private abbrev e2358 : Expr := (Expr.lam e1 e2357)
private abbrev e14457 : Expr := (Expr.app e13265 e4522)
private abbrev e14458 : Expr := (Expr.app e13266 e8793)

structure Reads (G : Context) : Prop where
  c0 : G.1.constType 1100 0 e78 0
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 79 1 e13 0
  c4 : G.1.constType 80 0 e20 0
  c8 : G.1.constType 2 0 e31 0
  c9 : G.1.constType 31 1 e49 0
  c11 : G.1.constType 32 0 e61 0
  c14 : G.1.constType 74 1 e82 0
  c16 : G.1.constType 75 0 e89 0
  c20 : G.1.constType 162 0 e116 0
  c26 : G.1.constType 157 1 e151 0
  c28 : G.1.constType 155 0 e123 0
  c32 : G.1.constType 1136 0 e277 0
  c52 : G.1.constType 11 1 e625 0
  c71 : G.1.constType 81 1 e1103 0
  c80 : G.1.constType 14 1 e1187 0
  c81 : G.1.constType 13 1 e1193 0
  c90 : G.1.constType 1132 0 e1468 0
  c91 : G.1.constType 1110 0 e1482 0
  c105 : G.1.constType 166 1 e1681 0
  c106 : G.1.constType 165 0 e1686 0
  c108 : G.1.constType 177 0 e1716 0
  c109 : G.1.constType 21 0 e1599 0
  c110 : G.1.constType 20 0 e1724 0
  c111 : G.1.constType 19 1 e1741 0
  c119 : G.1.constType 1137 0 e2055 0
  c120 : G.1.constType 136 0 e1179 0
  c121 : G.1.constType 178 0 e2023 0
  c124 : G.1.constType 308 3 e2123 0
  c126 : G.1.constType 309 1 e2140 0
  c129 : G.1.constType 303 1 e2153 0
  c130 : G.1.constType 304 0 e2170 0
  c132 : G.1.constType 138 0 e1179 0
  c133 : G.1.constType 137 1 e2202 0
  c135 : G.1.constType 132 1 e2231 0
  c136 : G.1.constType 1139 0 e2296 0
  v2 : G.1.constValue 79 e16 0
  v4 : G.1.constValue 80 e39 0
  v9 : G.1.constValue 31 e53 0
  v11 : G.1.constValue 32 e71 0
  v14 : G.1.constValue 74 e85 0
  v16 : G.1.constValue 75 e95 0
  v26 : G.1.constValue 157 e167 0
  v52 : G.1.constValue 11 e644 0
  v71 : G.1.constValue 81 e1104 0
  v80 : G.1.constValue 14 e1243 0
  v81 : G.1.constValue 13 e1235 0
  v91 : G.1.constValue 1110 e1486 0
  v105 : G.1.constValue 166 e1710 0
  v106 : G.1.constValue 165 e1689 0
  v108 : G.1.constValue 177 e1807 0
  v109 : G.1.constValue 21 e1793 0
  v110 : G.1.constValue 20 e1788 0
  v111 : G.1.constValue 19 e1762 0
  v120 : G.1.constValue 136 e2047 0
  v121 : G.1.constValue 178 e2027 0
  v124 : G.1.constValue 308 e2128 0
  v126 : G.1.constValue 309 e2166 0
  v129 : G.1.constValue 303 e2156 0
  v130 : G.1.constValue 304 e2265 0
  v132 : G.1.constValue 138 e2263 0
  v133 : G.1.constValue 137 e2218 0
  v135 : G.1.constValue 132 e2245 0
  plain2 : G.1.natOpClass 79 = 0
  elim2 : G.1.eliminator 79 = false
  plain4 : G.1.natOpClass 80 = 0
  elim4 : G.1.eliminator 80 = false
  plain6 : G.1.natOpClass 70 = 0
  elim6 : G.1.eliminator 70 = false
  plain7 : G.1.natOpClass 65 = 0
  elim7 : G.1.eliminator 65 = false
  plain9 : G.1.natOpClass 31 = 0
  elim9 : G.1.eliminator 31 = false
  plain11 : G.1.natOpClass 32 = 0
  elim11 : G.1.eliminator 32 = false
  plain14 : G.1.natOpClass 74 = 0
  elim14 : G.1.eliminator 74 = false
  plain16 : G.1.natOpClass 75 = 0
  elim16 : G.1.eliminator 75 = false
  plain26 : G.1.natOpClass 157 = 0
  elim26 : G.1.eliminator 157 = false
  plain28 : G.1.natOpClass 155 = 0
  elim28 : G.1.eliminator 155 = false
  plain30 : G.1.natOpClass 163 = 0
  elim30 : G.1.eliminator 163 = false
  plain52 : G.1.natOpClass 11 = 0
  elim52 : G.1.eliminator 11 = false
  plain71 : G.1.natOpClass 81 = 0
  elim71 : G.1.eliminator 81 = false
  plain80 : G.1.natOpClass 14 = 0
  elim80 : G.1.eliminator 14 = false
  plain81 : G.1.natOpClass 13 = 0
  elim81 : G.1.eliminator 13 = false
  plain91 : G.1.natOpClass 1110 = 0
  elim91 : G.1.eliminator 1110 = false
  plain105 : G.1.natOpClass 166 = 0
  elim105 : G.1.eliminator 166 = false
  plain106 : G.1.natOpClass 165 = 0
  elim106 : G.1.eliminator 165 = false
  plain108 : G.1.natOpClass 177 = 0
  elim108 : G.1.eliminator 177 = false
  plain110 : G.1.natOpClass 20 = 0
  elim110 : G.1.eliminator 20 = false
  plain111 : G.1.natOpClass 19 = 0
  elim111 : G.1.eliminator 19 = false
  plain120 : G.1.natOpClass 136 = 0
  elim120 : G.1.eliminator 136 = false
  plain121 : G.1.natOpClass 178 = 0
  elim121 : G.1.eliminator 178 = false
  plain124 : G.1.natOpClass 308 = 0
  elim124 : G.1.eliminator 308 = false
  plain126 : G.1.natOpClass 309 = 0
  elim126 : G.1.eliminator 309 = false
  plain129 : G.1.natOpClass 303 = 0
  elim129 : G.1.eliminator 303 = false
  plain130 : G.1.natOpClass 304 = 0
  elim130 : G.1.eliminator 304 = false
  plain133 : G.1.natOpClass 137 = 0
  elim133 : G.1.eliminator 137 = false
  plain135 : G.1.natOpClass 132 = 0
  elim135 : G.1.eliminator 132 = false
  bool : NatReflectsReduction.BoolColumns G
  decidable : DecidableClass.Slots G
  hmod : NatWitnessHMod.Slots G
  le : NatWitnessLE.Slots G
  lt : NatWitnessLT.Slots G
  mod : NatWitnessMod.Slots G
  ofnat : NatWitnessOfNat.Slots G
  pprod : WitnessPProd.Slots G
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true
  literals : NaturalLiteral.NatColumns G.1
  recf : NatAddGo.RecFacts G
  zerof : NatAddGo.ZeroFacts G
  class6 : G.1.natOpClass 70 = 0
  class7 : G.1.natOpClass 65 = 0
  class8 : G.1.natOpClass 2 = 15
  class27 : G.1.natOpClass 18 = 0
  class28 : G.1.natOpClass 155 = 0
  class109 : G.1.natOpClass 21 = 9
  class132 : G.1.natOpClass 138 = 5
  class135 : G.1.natOpClass 132 = 0
  recKind27 : G.1.kind 18 = .recursorSlot
  recPrivate27 : G.1.slotPrivate 18 = false
  recData27 : G.1.recData 18 3 0 0
  recKind53 : G.1.kind 3 = .recursorSlot
  recPrivate53 : G.1.slotPrivate 3 = false
  recData53 : G.1.recData 3 3 0 0
  isInd1 : G.2.isInd 0 = true
  indPrivate1 : G.1.slotPrivate 0 = false
  indData1 : G.2.indData 0 0 0 2 1
  isInd21 : G.2.isInd 15 = true
  indPrivate21 : G.1.slotPrivate 15 = false
  indData21 : G.2.indData 15 0 0 2 0
  elimSucc : G.1.eliminator 2 = false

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

private theorem h45 (s : Reads G) : Core.Check G.1 G.2 e54 e4363 :=
  baseFull (.check_const 31 1 0 [Level.zero] e49 e4363 rfl s.c9 (by lv) ⟨by decide, by decide⟩)

private theorem h53 (s : Reads G) : Core.Check G.1 G.2 e55 e4365 :=
  baseFull (.check_app e54 e1 e4363 e0 e4362 e0 e4365 (h45 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4362 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54 (s : Reads G) : Core.Check G.1 G.2 e56 e1 :=
  baseFull (.check_nat 0 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h61 (s : Reads G) : Core.Check G.1 G.2 e57 e4367 :=
  baseFull (.check_app e55 e56 e4365 e1 e4364 e1 e4367 (h53 s) (.inl rfl) (h54 s) (fun h => (h rfl).elim) (by exact plugCorrect [e56] rfl e4364 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h63 (s : Reads G) : Core.Check G.1 G.2 e72 e61 :=
  baseFull (.check_const 32 0 0 [] e61 e61 rfl s.c11 (by lv) ⟨by decide, by decide⟩)

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e73 e4366 :=
  baseFull (.check_app e72 e56 e61 e1 e60 e1 e4366 (h63 s) (.inl rfl) (h54 s) (fun h => (h rfl).elim) (by exact plugCorrect [e56] rfl e60 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h66 (s : Reads G) : Core.Check G.1 G.2 e74 e1 :=
  baseFull (.check_app e57 e73 e4367 e4366 e1 e4366 e1 (h61 s) (.inl rfl) (h64 s) (fun h => (h rfl).elim) (by exact plugCorrect [e73] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h68 (s : Reads G) : Core.Check G.1 G.2 e75 e28 :=
  baseFull (.check_app e41 e74 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h66 s) (fun h => (h rfl).elim) (by exact plugCorrect [e74] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h70 (s : Reads G) : Core.Check G.1 G.2 e32 e31 :=
  baseFull (.check_const 2 0 0 [] e31 e31 rfl s.c8 (by lv) ⟨by decide, by decide⟩)

private theorem h71 (s : Reads G) : Core.Check G.1 G.2 e4352 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h73 (s : Reads G) : Core.Check G.1 G.2 e4353 e1 :=
  baseFull (.check_app e32 e4352 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h75 (s : Reads G) : Core.Check G.1 G.2 e4354 e9 :=
  baseFull (.check_app e75 e4353 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h129 (s : Reads G) : Core.Red G.1 G.2 e86 e4383 :=
  baseFull (.red_delta 74 1 0 [Level.zero] e85 e82 e4383 rfl s.plain14 s.elim14 s.v14 s.c14 (by lv) ⟨by decide, by decide⟩)

private theorem h130 (s : Reads G) : Core.Red G.1 G.2 e87 e4384 :=
  baseFull (.red_app e86 e4383 e1 (h129 s) ⟨by decide, by decide⟩)

private theorem h131 (s : Reads G) : Core.Red G.1 G.2 e97 e4385 :=
  baseFull (.red_app e87 e4384 e96 (h130 s) ⟨by decide, by decide⟩)

private theorem h137 (s : Reads G) : Core.Red G.1 G.2 e17 e4389 :=
  baseFull (.red_delta 79 1 0 [Level.zero] e16 e13 e4389 rfl s.plain2 s.elim2 s.v2 s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h138 (s : Reads G) : Core.Red G.1 G.2 e18 e4390 :=
  baseFull (.red_app e17 e4389 e1 (h137 s) ⟨by decide, by decide⟩)

private theorem h139 (s : Reads G) : Core.Red G.1 G.2 e41 e4391 :=
  baseFull (.red_app e18 e4390 e40 (h138 s) ⟨by decide, by decide⟩)

private theorem h140 (s : Reads G) : Core.Red G.1 G.2 e75 e4392 :=
  baseFull (.red_app e41 e4391 e74 (h139 s) ⟨by decide, by decide⟩)

private theorem h141 (s : Reads G) : Core.Red G.1 G.2 e4354 e4393 :=
  baseFull (.red_app e75 e4392 e4353 (h140 s) ⟨by decide, by decide⟩)

private theorem h144 (s : Reads G) : Core.Red G.1 G.2 e4390 e4394 :=
  baseFull (.red_beta e0 e4388 e1 e4394 (by exact plugCorrect [e1] rfl e4388 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h145 (s : Reads G) : Core.Red G.1 G.2 e4391 e4395 :=
  baseFull (.red_app e4390 e4394 e40 (h144 s) ⟨by decide, by decide⟩)

private theorem h149 (s : Reads G) : Core.Red G.1 G.2 e4395 e4396 :=
  baseFull (.red_beta e20 e14 e40 e4396 (by exact plugCorrect [e40] rfl e14 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h150 (s : Reads G) : Core.Red G.1 G.2 e4391 e4396 :=
  baseFull (.red_trans e4391 e4395 e4396 (h145 s) (h149 s) ⟨by decide, by decide⟩)

private theorem h151 (s : Reads G) : Core.Red G.1 G.2 e4392 e4397 :=
  baseFull (.red_app e4391 e4396 e74 (h150 s) ⟨by decide, by decide⟩)

private theorem h152 (s : Reads G) : Core.Red G.1 G.2 e4393 e4398 :=
  baseFull (.red_app e4392 e4397 e4353 (h151 s) ⟨by decide, by decide⟩)

private theorem h157 (s : Reads G) : Core.Red G.1 G.2 e4384 e4399 :=
  baseFull (.red_beta e0 e4382 e1 e4399 (by exact plugCorrect [e1] rfl e4382 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h158 (s : Reads G) : Core.Red G.1 G.2 e4385 e4400 :=
  baseFull (.red_app e4384 e4399 e96 (h157 s) ⟨by decide, by decide⟩)

private theorem h162 (s : Reads G) : Core.Red G.1 G.2 e4400 e4401 :=
  baseFull (.red_beta e89 e83 e96 e4401 (by exact plugCorrect [e96] rfl e83 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h163 (s : Reads G) : Core.Red G.1 G.2 e4385 e4401 :=
  baseFull (.red_trans e4385 e4400 e4401 (h158 s) (h162 s) ⟨by decide, by decide⟩)

private theorem h167 (s : Reads G) : Core.Red G.1 G.2 e96 e95 :=
  baseFull (.red_delta 75 0 0 [] e95 e89 e95 rfl s.plain16 s.elim16 s.v16 s.c16 (by lv) ⟨by decide, by decide⟩)

private theorem h173 (s : Reads G) : Core.Red G.1 G.2 e4401 e30 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 71 0 e96 e95 e30 (.inr (h167 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨72,1,1,0,0,[Level.zero],[e1,e30],s.le.fields,by decide,s.le.parent,IotaWitness.spine 72 [Level.zero] [e1,e30],getOfLookup rfl,⟨rfl,⟨0,s.le.data⟩,rfl,s.le.universes.symm⟩⟩

private theorem h177 (s : Reads G) : Core.Red G.1 G.2 e40 e39 :=
  baseFull (.red_delta 80 0 0 [] e39 e20 e39 rfl s.plain4 s.elim4 s.v4 s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h183 (s : Reads G) : Core.Red G.1 G.2 e4396 e38 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 76 0 e40 e39 e38 (.inr (h177 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨77,1,1,0,0,[Level.zero],[e1,e38],s.lt.fields,by decide,s.lt.parent,IotaWitness.spine 77 [Level.zero] [e1,e38],getOfLookup rfl,⟨rfl,⟨0,s.lt.data⟩,rfl,s.lt.universes.symm⟩⟩

private theorem h184 (s : Reads G) : Core.Red G.1 G.2 e4397 e4406 :=
  baseFull (.red_app e4396 e38 e74 (h183 s) ⟨by decide, by decide⟩)

private theorem h185 (s : Reads G) : Core.Red G.1 G.2 e4398 e4407 :=
  baseFull (.red_app e4397 e4406 e4353 (h184 s) ⟨by decide, by decide⟩)

private theorem h251 (s : Reads G) : Core.Check G.1 G.2 e117 e116 :=
  baseFull (.check_const 162 0 0 [] e116 e116 rfl s.c20 (by lv) ⟨by decide, by decide⟩)

private theorem h652 (s : Reads G) : Core.Check G.1 G.2 e86 e4542 :=
  baseFull (.check_const 74 1 0 [Level.zero] e82 e4542 rfl s.c14 (by lv) ⟨by decide, by decide⟩)

private theorem h654 (s : Reads G) : Core.Check G.1 G.2 e87 e4543 :=
  baseFull (.check_app e86 e1 e4542 e0 e4541 e0 e4543 (h652 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4541 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h656 (s : Reads G) : Core.Check G.1 G.2 e96 e89 :=
  baseFull (.check_const 75 0 0 [] e89 e89 rfl s.c16 (by lv) ⟨by decide, by decide⟩)

private theorem h658 (s : Reads G) : Core.Check G.1 G.2 e97 e29 :=
  baseFull (.check_app e87 e96 e4543 e89 e29 e89 e29 (h654 s) (.inl rfl) (h656 s) (fun h => (h rfl).elim) (by exact plugCorrect [e96] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h659 (s : Reads G) : Core.Check G.1 G.2 e4522 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h661 (s : Reads G) : Core.Check G.1 G.2 e4523 e28 :=
  baseFull (.check_app e97 e4522 e29 e1 e28 e1 e28 (h658 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h662 (s : Reads G) : Core.Check G.1 G.2 e4524 e9 :=
  baseFull (.check_app e4523 e4353 e28 e1 e9 e1 e9 (h661 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h664 (s : Reads G) : Core.Check G.1 G.2 e4525 e0 :=
  baseFull (.check_app e117 e4524 e116 e9 e0 e9 e0 (h251 s) (.inl rfl) (h662 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4524] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h724 (s : Reads G) : Core.Red G.1 G.2 e4523 e4566 :=
  baseFull (.red_app e97 e4385 e4522 (h131 s) ⟨by decide, by decide⟩)

private theorem h725 (s : Reads G) : Core.Red G.1 G.2 e4524 e4567 :=
  baseFull (.red_app e4523 e4566 e4353 (h724 s) ⟨by decide, by decide⟩)

private theorem h752 (s : Reads G) : Core.Red G.1 G.2 e4566 e4579 :=
  baseFull (.red_app e4385 e4401 e4522 (h163 s) ⟨by decide, by decide⟩)

private theorem h753 (s : Reads G) : Core.Red G.1 G.2 e4567 e4580 :=
  baseFull (.red_app e4566 e4579 e4353 (h752 s) ⟨by decide, by decide⟩)

private theorem h754 (s : Reads G) : Core.Red G.1 G.2 e4579 e4581 :=
  baseFull (.red_app e4401 e30 e4522 (h173 s) ⟨by decide, by decide⟩)

private theorem h755 (s : Reads G) : Core.Red G.1 G.2 e4580 e4582 :=
  baseFull (.red_app e4579 e4581 e4353 (h754 s) ⟨by decide, by decide⟩)

private theorem h898 (s : Reads G) : Core.Red G.1 G.2 e4584 e4650 :=
  baseFull (.red_delta 157 1 0 [(Level.succ Level.zero)] e167 e151 e4650 rfl s.plain26 s.elim26 s.v26 s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h1028 (s : Reads G) : Core.Check G.1 G.2 e193 e123 :=
  baseFull (.check_const 155 0 0 [] e123 e123 rfl s.c28 (by lv) ⟨by decide, by decide⟩)

private theorem h1030 (s : Reads G) : Core.Check G.1 G.2 e4532 e9 :=
  baseFull (.check_app e193 e4524 e123 e9 e9 e9 e9 (h1028 s) (.inl rfl) (h662 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4524] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8559 (s : Reads G) : Core.Red G.1 G.2 e54 e7288 :=
  baseFull (.red_delta 31 1 0 [Level.zero] e53 e49 e7288 rfl s.plain9 s.elim9 s.v9 s.c9 (by lv) ⟨by decide, by decide⟩)

private theorem h8560 (s : Reads G) : Core.Red G.1 G.2 e55 e7289 :=
  baseFull (.red_app e54 e7288 e1 (h8559 s) ⟨by decide, by decide⟩)

private theorem h8561 (s : Reads G) : Core.Red G.1 G.2 e57 e7290 :=
  baseFull (.red_app e55 e7289 e56 (h8560 s) ⟨by decide, by decide⟩)

private theorem h8562 (s : Reads G) : Core.Red G.1 G.2 e74 e7291 :=
  baseFull (.red_app e57 e7290 e73 (h8561 s) ⟨by decide, by decide⟩)

private theorem h8566 (s : Reads G) : Core.Red G.1 G.2 e7289 e7293 :=
  baseFull (.red_beta e0 e7287 e1 e7293 (by exact plugCorrect [e1] rfl e7287 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8567 (s : Reads G) : Core.Red G.1 G.2 e7290 e7294 :=
  baseFull (.red_app e7289 e7293 e56 (h8566 s) ⟨by decide, by decide⟩)

private theorem h8570 (s : Reads G) : Core.Red G.1 G.2 e7294 e7295 :=
  baseFull (.red_beta e1 e7292 e56 e7295 (by exact plugCorrect [e56] rfl e7292 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8571 (s : Reads G) : Core.Red G.1 G.2 e7290 e7295 :=
  baseFull (.red_trans e7290 e7294 e7295 (h8567 s) (h8570 s) ⟨by decide, by decide⟩)

private theorem h8572 (s : Reads G) : Core.Red G.1 G.2 e7291 e7296 :=
  baseFull (.red_app e7290 e7295 e73 (h8571 s) ⟨by decide, by decide⟩)

private theorem h8576 (s : Reads G) : Core.Red G.1 G.2 e7296 e7297 :=
  baseFull (.red_beta e4366 e50 e73 e7297 (by exact plugCorrect [e73] rfl e50 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8577 (s : Reads G) : Core.Red G.1 G.2 e7291 e7297 :=
  baseFull (.red_trans e7291 e7296 e7297 (h8572 s) (h8576 s) ⟨by decide, by decide⟩)

private theorem h8579 (s : Reads G) : Core.Red G.1 G.2 e72 e71 :=
  baseFull (.red_delta 32 0 0 [] e71 e61 e71 rfl s.plain11 s.elim11 s.v11 s.c11 (by lv) ⟨by decide, by decide⟩)

private theorem h8580 (s : Reads G) : Core.Red G.1 G.2 e73 e7298 :=
  baseFull (.red_app e72 e71 e56 (h8579 s) ⟨by decide, by decide⟩)

private theorem h8584 (s : Reads G) : Core.Red G.1 G.2 e7298 e7300 :=
  baseFull (.red_beta e1 e70 e56 e7300 (by exact plugCorrect [e56] rfl e70 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8585 (s : Reads G) : Core.Red G.1 G.2 e73 e7300 :=
  baseFull (.red_trans e73 e7298 e7300 (h8580 s) (h8584 s) ⟨by decide, by decide⟩)

private theorem h8592 (s : Reads G) : Core.Red G.1 G.2 e7297 e56 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 28 0 e73 e7300 e56 (.inr (h8585 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨29,2,1,0,0,[Level.zero],[e1,e56,e56],s.ofnat.fields,by decide,s.ofnat.parent,IotaWitness.spine 29 [Level.zero] [e1,e56,e56],getOfLookup rfl,⟨rfl,⟨0,s.ofnat.data⟩,rfl,s.ofnat.universes.symm⟩⟩

private theorem h8593 (s : Reads G) : Core.Red G.1 G.2 e56 e612 :=
  NaturalLiteral.zeroLaw s.literals

private theorem h9167 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4352 true :=
  baseFull (.stuck_fvar e4352 e1 0 [] (by decide) (Spine.spine_head e4352 (fun _ _ h => nomatch h)))

private theorem h9168 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4353 false :=
  baseFull (.stuck_succ 2 e4352 e4352 true (by decide) s.class8 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h9167 s))

private theorem h9169 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e4353 e4352 :=
  baseFull (.nat_safe_stuck e32 e4352 (h9168 s) ⟨by decide, by decide⟩)

private theorem h9584 (s : Reads G) : Core.Red G.1 G.2 e7651 e7673 :=
  baseFull (.red_delta 81 1 0 [(Level.succ (Level.succ Level.zero))] e1104 e1103 e7673 rfl s.plain71 s.elim71 s.v71 s.c71 (by lv) ⟨by decide, by decide⟩)

private theorem h9585 (s : Reads G) : Core.Red G.1 G.2 e7652 e7674 :=
  baseFull (.red_app e7651 e7673 e0 (h9584 s) ⟨by decide, by decide⟩)

private theorem h9588 (s : Reads G) : Core.Red G.1 G.2 e7674 e0 :=
  baseFull (.red_beta e7509 e5 e0 e0 (by exact plugCorrect [e0] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9591 (s : Reads G) : Core.DefEq G.1 G.2 e7674 e0 true :=
  baseFull (.defeq_red e7674 e0 e0 true true false (h9588 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e0 [] (Spine.spine_head e0 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9592 (s : Reads G) : Core.DefEq G.1 G.2 e7652 e0 true :=
  baseFull (.defeq_red e7652 e7674 e0 true true true (h9585 s) (fun _ => h9591 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9593 (s : Reads G) : Core.DefEq G.1 G.2 e0 e7652 true :=
  baseFull (.defeq_symm e0 e7652 true true (h9592 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9855 (s : Reads G) : Core.Red G.1 G.2 e1244 e7802 :=
  baseFull (.red_delta 14 1 0 [(Level.succ Level.zero)] e1243 e1187 e7802 rfl s.plain80 s.elim80 s.v80 s.c80 (by lv) ⟨by decide, by decide⟩)

private theorem h9945 (s : Reads G) : Core.Red G.1 G.2 e7795 e7855 :=
  baseFull (.red_delta 13 1 0 [(Level.succ Level.zero)] e1235 e1193 e7855 rfl s.plain81 s.elim81 s.v81 s.c81 (by lv) ⟨by decide, by decide⟩)

private theorem h10056 (s : Reads G) : Core.Red G.1 G.2 e1315 e7910 :=
  NaturalLiteral.succLawOne s.literals

private theorem h10086 (s : Reads G) : Core.Red G.1 G.2 e7910 e1315 :=
  baseFull (.red_nat_succ_lit NaturalLiteral.oneLiteral NaturalLiteral.zeroLiteral NaturalLiteral.oneLiteral 2 0 e31 e56 e56 NaturalLiteral.boundedOne false (fun h => nomatch h) (by intro h; first | rfl | cases h) false (fun h => nomatch h) (by intro h; first | rfl | cases h) rfl rfl (by decide) (.nat_add_snoc 0 false false .nat_add_nil (by decide)) s.literals.succ s.literals.succType ⟨1,0,_,s.literals.zero,s.literals.zeroType⟩ ⟨by decide, by decide⟩)

private theorem h10087 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e7910 e1315 :=
  baseFull (.nat_safe_red e7910 e1315 (h10086 s) ⟨by decide, by decide⟩)

private theorem h10384 (s : Reads G) : Core.Red G.1 G.2 e7988 e8059 :=
  baseFull (.red_delta 11 1 0 [(Level.succ Level.zero)] e644 e625 e8059 rfl s.plain52 s.elim52 s.v52 s.c52 (by lv) ⟨by decide, by decide⟩)

private theorem h11526 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4522 true :=
  baseFull (.stuck_fvar e4522 e1 1 [] (by decide) (Spine.spine_head e4522 (fun _ _ h => nomatch h)))

private theorem h12419 (s : Reads G) : Core.Check G.1 G.2 e8782 e9 :=
  baseFull (.check_app e75 e4522 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12465 (s : Reads G) : Core.Check G.1 G.2 e8793 e8782 :=
  baseFull (.check_fvar 2 e8782 ⟨by decide, by decide⟩)

private theorem h13264 (s : Reads G) : Core.Check G.1 G.2 e1808 e1716 :=
  baseFull (.check_const 177 0 0 [] e1716 e1716 rfl s.c108 (by lv) ⟨by decide, by decide⟩)

private theorem h13267 (s : Reads G) : Core.Check G.1 G.2 e8843 e9199 :=
  baseFull (.check_app e1808 e4522 e1716 e1 e1715 e1 e9199 (h13264 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1715 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14161 (s : Reads G) : Core.Red G.1 G.2 e1690 e1689 :=
  baseFull (.red_delta 165 0 0 [] e1689 e1686 e1689 rfl s.plain106 s.elim106 s.v106 s.c106 (by lv) ⟨by decide, by decide⟩)

private theorem h14424 (s : Reads G) : Core.Red G.1 G.2 e1711 e9703 :=
  baseFull (.red_delta 166 1 0 [(Level.succ Level.zero)] e1710 e1681 e9703 rfl s.plain105 s.elim105 s.v105 s.c105 (by lv) ⟨by decide, by decide⟩)

private theorem h14425 (s : Reads G) : Core.Red G.1 G.2 e1712 e9704 :=
  baseFull (.red_app e1711 e9703 e1 (h14424 s) ⟨by decide, by decide⟩)

private theorem h14448 (s : Reads G) : Core.Red G.1 G.2 e9704 e9719 :=
  baseFull (.red_beta e0 e9702 e1 e9719 (by exact plugCorrect [e1] rfl e9702 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14818 (s : Reads G) : Core.Check G.1 G.2 e1998 e1468 :=
  baseFull (.check_const 1132 0 0 [] e1468 e1468 rfl s.c90 (by lv) ⟨by decide, by decide⟩)

private theorem h14825 (s : Reads G) : Core.Check G.1 G.2 e8899 e9850 :=
  baseFull (.check_app e1998 e4522 e1468 e1 e1467 e1 e9850 (h14818 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1467 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14827 (s : Reads G) : Core.Check G.1 G.2 e2000 e1482 :=
  baseFull (.check_const 1110 0 0 [] e1482 e1482 rfl s.c91 (by lv) ⟨by decide, by decide⟩)

private theorem h14925 (s : Reads G) : Core.Red G.1 G.2 e2000 e1486 :=
  baseFull (.red_delta 1110 0 0 [] e1486 e1482 e1486 rfl s.plain91 s.elim91 s.v91 s.c91 (by lv) ⟨by decide, by decide⟩)

private theorem h16971 (s : Reads G) : Core.Check G.1 G.2 e2048 e1179 :=
  baseFull (.check_const 136 0 0 [] e1179 e1179 rfl s.c120 (by lv) ⟨by decide, by decide⟩)

private theorem h17976 (s : Reads G) : Core.Red G.1 G.2 e10640 e11105 :=
  baseFull (.red_app e1712 e9704 e8782 (h14425 s) ⟨by decide, by decide⟩)

private theorem h17980 (s : Reads G) : Core.Red G.1 G.2 e11105 e11109 :=
  baseFull (.red_app e9704 e9719 e8782 (h14448 s) ⟨by decide, by decide⟩)

private theorem h18007 (s : Reads G) : Core.Red G.1 G.2 e11109 e11124 :=
  baseFull (.red_beta e9 e9718 e8782 e11124 (by exact plugCorrect [e8782] rfl e9718 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18008 (s : Reads G) : Core.Red G.1 G.2 e11105 e11124 :=
  baseFull (.red_trans e11105 e11109 e11124 (h17980 s) (h18007 s) ⟨by decide, by decide⟩)

private theorem h18138 (s : Reads G) : Core.Red G.1 G.2 e11113 e11183 :=
  baseFull (.red_app e4584 e4650 e11112 (h898 s) ⟨by decide, by decide⟩)

private theorem h18163 (s : Reads G) : Core.Red G.1 G.2 e11183 e11196 :=
  baseFull (.red_beta e4642 e4649 e11112 e11196 (by exact plugCorrect [e11112] rfl e4649 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18194 (s : Reads G) : Core.Red G.1 G.2 e11114 e11209 :=
  baseFull (.red_app e1690 e1689 e8782 (h14161 s) ⟨by decide, by decide⟩)

private theorem h18198 (s : Reads G) : Core.Red G.1 G.2 e11209 e11211 :=
  baseFull (.red_beta e9 e1688 e8782 e11211 (by exact plugCorrect [e8782] rfl e1688 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22640 (s : Reads G) : Core.Red G.1 G.2 e1808 e1807 :=
  baseFull (.red_delta 177 0 0 [] e1807 e1716 e1807 rfl s.plain108 s.elim108 s.v108 s.c108 (by lv) ⟨by decide, by decide⟩)

private theorem h22689 (s : Reads G) : Core.Red G.1 G.2 e1719 e13068 :=
  baseFull (.red_app e1244 e7802 e1718 (h9855 s) ⟨by decide, by decide⟩)

private theorem h22714 (s : Reads G) : Core.Red G.1 G.2 e13068 e13080 :=
  baseFull (.red_beta e2359 e7801 e1718 e13080 (by exact plugCorrect [e1718] rfl e7801 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22738 (s : Reads G) : Core.Red G.1 G.2 e13075 e13090 :=
  baseFull (.red_app e7795 e7855 e1718 (h9945 s) ⟨by decide, by decide⟩)

private theorem h22788 (s : Reads G) : Core.Red G.1 G.2 e13090 e13116 :=
  baseFull (.red_beta e2359 e7854 e1718 e13116 (by exact plugCorrect [e1718] rfl e7854 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22823 (s : Reads G) : Core.Infer G.1 G.2 e4522 e1 :=
  baseFull (.infer_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h22835 (s : Reads G) : Core.Infer G.1 G.2 e1690 e1686 :=
  baseFull (.infer_const 165 0 0 [] e1686 e1686 rfl s.c106 (by lv) ⟨by decide, by decide⟩)

private theorem h23182 (s : Reads G) : Core.Red G.1 G.2 e2048 e2047 :=
  baseFull (.red_delta 136 0 0 [] e2047 e1179 e2047 rfl s.plain120 s.elim120 s.v120 s.c120 (by lv) ⟨by decide, by decide⟩)

private theorem h23270 (s : Reads G) : Core.Check G.1 G.2 e2129 e13229 :=
  baseFull (.check_const 308 3 0 [Level.zero,Level.zero,Level.zero] e2123 e13229 rfl s.c124 (by lv) ⟨by decide, by decide⟩)

private theorem h23278 (s : Reads G) : Core.Check G.1 G.2 e2130 e13235 :=
  baseFull (.check_app e2129 e1 e13229 e0 e13228 e0 e13235 (h23270 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e13228 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23284 (s : Reads G) : Core.Check G.1 G.2 e2131 e13239 :=
  baseFull (.check_app e2130 e1 e13235 e0 e13234 e0 e13239 (h23278 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e13234 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23288 (s : Reads G) : Core.Check G.1 G.2 e2132 e13241 :=
  baseFull (.check_app e2131 e1 e13239 e7652 e13238 e0 e13241 (h23284 s) (.inl rfl) (h1 s) (fun _ => h9593 s) (by exact plugCorrect [e1] rfl e13238 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23297 (s : Reads G) : Core.Check G.1 G.2 e2167 e13247 :=
  baseFull (.check_const 309 1 0 [Level.zero] e2140 e13247 rfl s.c126 (by lv) ⟨by decide, by decide⟩)

private theorem h23305 (s : Reads G) : Core.Check G.1 G.2 e2168 e13248 :=
  baseFull (.check_app e2167 e1 e13247 e0 e13246 e0 e13248 (h23297 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e13246 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23307 (s : Reads G) : Core.Check G.1 G.2 e2266 e2170 :=
  baseFull (.check_const 304 0 0 [] e2170 e2170 rfl s.c130 (by lv) ⟨by decide, by decide⟩)

private theorem h23309 (s : Reads G) : Core.Check G.1 G.2 e2267 e13240 :=
  baseFull (.check_app e2168 e2266 e13248 e2170 e13240 e2170 e13240 (h23305 s) (.inl rfl) (h23307 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2266] rfl e13240 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23311 (s : Reads G) : Core.Check G.1 G.2 e2268 e1179 :=
  baseFull (.check_app e2132 e2267 e13241 e13240 e1179 e13240 e1179 (h23288 s) (.inl rfl) (h23309 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2267] rfl e1179 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23312 (s : Reads G) : Core.Check G.1 G.2 e13212 e31 :=
  baseFull (.check_app e2268 e4352 e1179 e1 e31 e1 e31 (h23311 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e31 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23313 (s : Reads G) : Core.Check G.1 G.2 e13218 e1 :=
  baseFull (.check_app e13212 e4522 e31 e1 e1 e1 e1 (h23312 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23315 (s : Reads G) : Core.Check G.1 G.2 e13219 e28 :=
  baseFull (.check_app e41 e13218 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h23313 s) (fun h => (h rfl).elim) (by exact plugCorrect [e13218] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23316 (s : Reads G) : Core.Check G.1 G.2 e13220 e9 :=
  baseFull (.check_app e13219 e4522 e28 e1 e9 e1 e9 (h23315 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23317 (s : Reads G) : Core.Check G.1 G.2 e13221 e9 :=
  baseFull (.check_pi e8782 e13220 e13220 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8793] rfl e13220 0 (by decide)) (h12419 s) (.inl rfl) (h23316 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h23318 (s : Reads G) : Core.Check G.1 G.2 e13217 e9 :=
  baseFull (.check_pi e1 e13216 e13221 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e13216 0 (by decide)) (h1 s) (.inl rfl) (h23317 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h23319 (s : Reads G) : Core.Check G.1 G.2 e2275 e9 :=
  baseFull (.check_pi e1 e2274 e13217 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e2274 0 (by decide)) (h1 s) (.inl rfl) (h23318 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h23345 (s : Reads G) : Core.Check G.1 G.2 e2297 e2296 :=
  baseFull (.check_const 1139 0 0 [] e2296 e2296 rfl s.c136 (by lv) ⟨by decide, by decide⟩)

private theorem h23350 (s : Reads G) : Core.Check G.1 G.2 e13266 e13267 :=
  baseFull (.check_lam e8782 e13220 e13220 e9 e9 e9 2 Level.zero (by decide) (by exact plugCorrect [e8793] rfl e13220 0 (by decide)) (h12419 s) (.inl rfl) (h23316 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h23352 (s : Reads G) : Core.Check G.1 G.2 e13265 e2277 :=
  baseFull (.check_lam e1 e13264 e13266 e13267 e2276 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e13264 0 (by decide)) (h1 s) (.inl rfl) (h23350 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h23354 (s : Reads G) : Core.Check G.1 G.2 e2300 e2278 :=
  baseFull (.check_lam e1 e2299 e13265 e2277 e2277 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e2299 0 (by decide)) (h1 s) (.inl rfl) (h23352 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h23394 (s : Reads G) : Core.Check G.1 G.2 e2301 e13286 :=
  baseFull (.check_app e2297 e2300 e2296 e2278 e2295 e2278 e13286 (h23345 s) (.inl rfl) (h23354 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2300] rfl e2295 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23405 (s : Reads G) : Core.Check G.1 G.2 e13249 e13293 :=
  baseFull (.check_app e2301 e4352 e13286 e1 e13285 e1 e13293 (h23394 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e13285 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23414 (s : Reads G) : Core.Check G.1 G.2 e13256 e13298 :=
  baseFull (.check_app e13249 e4522 e13293 e1 e13292 e1 e13298 (h23405 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e13292 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23421 (s : Reads G) : Core.Check G.1 G.2 e13261 e13301 :=
  baseFull (.check_app e13256 e8793 e13298 e8782 e13297 e8782 e13301 (h23414 s) (.inl rfl) (h12465 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8793] rfl e13297 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23427 (s : Reads G) : Core.Check G.1 G.2 e2305 e78 :=
  baseFull (.check_const 1100 0 0 [] e78 e78 rfl s.c0 (by lv) ⟨by decide, by decide⟩)

private theorem h23428 (s : Reads G) : Core.Check G.1 G.2 e13302 e4354 :=
  baseFull (.check_app e2305 e4352 e78 e1 e77 e1 e4354 (h23427 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e77 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23430 (s : Reads G) : Core.Check G.1 G.2 e13303 e13305 :=
  baseFull (.check_lam e4354 e13302 e13302 e4354 e4354 e9 1 Level.zero (by decide) (by exact plugCorrect [e13304] rfl e13302 0 (by decide)) (h75 s) (.inl rfl) (h23428 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h23434 (s : Reads G) : Core.Check G.1 G.2 e2308 e13307 :=
  baseFull (.check_lam e1 e2307 e13303 e13305 e13306 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e2307 0 (by decide)) (h1 s) (.inl rfl) (h23430 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h23456 (s : Reads G) : Core.Red G.1 G.2 e13268 e13317 :=
  baseFull (.red_beta e1 e2299 e74 e13317 (by exact plugCorrect [e74] rfl e2299 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23457 (s : Reads G) : Core.Red G.1 G.2 e13308 e13318 :=
  baseFull (.red_app e13268 e13317 e4353 (h23456 s) ⟨by decide, by decide⟩)

private theorem h23466 (s : Reads G) : Core.Red G.1 G.2 e13318 e13322 :=
  baseFull (.red_beta e1 e13316 e4353 e13322 (by exact plugCorrect [e4353] rfl e13316 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23467 (s : Reads G) : Core.Red G.1 G.2 e13308 e13322 :=
  baseFull (.red_trans e13308 e13318 e13322 (h23457 s) (h23466 s) ⟨by decide, by decide⟩)

private theorem h23468 (s : Reads G) : Core.Red G.1 G.2 e13311 e13323 :=
  baseFull (.red_app e13308 e13322 e13304 (h23467 s) ⟨by decide, by decide⟩)

private theorem h23470 (s : Reads G) : Core.Red G.1 G.2 e13323 e13321 :=
  baseFull (.red_beta e4354 e13321 e13304 e13321 (by exact plugCorrect [e13304] rfl e13321 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23471 (s : Reads G) : Core.Red G.1 G.2 e13311 e13321 :=
  baseFull (.red_trans e13311 e13323 e13321 (h23468 s) (h23470 s) ⟨by decide, by decide⟩)

private theorem h23472 (s : Reads G) : Core.Red G.1 G.2 e13320 e13324 :=
  baseFull (.red_app e41 e4391 e13319 (h139 s) ⟨by decide, by decide⟩)

private theorem h23473 (s : Reads G) : Core.Red G.1 G.2 e13321 e13325 :=
  baseFull (.red_app e13320 e13324 e4353 (h23472 s) ⟨by decide, by decide⟩)

private theorem h23474 (s : Reads G) : Core.Red G.1 G.2 e13324 e13326 :=
  baseFull (.red_app e4391 e4396 e13319 (h150 s) ⟨by decide, by decide⟩)

private theorem h23475 (s : Reads G) : Core.Red G.1 G.2 e13325 e13327 :=
  baseFull (.red_app e13324 e13326 e4353 (h23474 s) ⟨by decide, by decide⟩)

private theorem h23476 (s : Reads G) : Core.Red G.1 G.2 e13326 e13328 :=
  baseFull (.red_app e4396 e38 e13319 (h183 s) ⟨by decide, by decide⟩)

private theorem h23477 (s : Reads G) : Core.Red G.1 G.2 e13327 e13329 :=
  baseFull (.red_app e13326 e13328 e4353 (h23476 s) ⟨by decide, by decide⟩)

private theorem h23483 (s : Reads G) : Core.Red G.1 G.2 e2129 e13333 :=
  baseFull (.red_delta 308 3 0 [Level.zero,Level.zero,Level.zero] e2128 e2123 e13333 rfl s.plain124 s.elim124 s.v124 s.c124 (by lv) ⟨by decide, by decide⟩)

private theorem h23484 (s : Reads G) : Core.Red G.1 G.2 e2130 e13334 :=
  baseFull (.red_app e2129 e13333 e1 (h23483 s) ⟨by decide, by decide⟩)

private theorem h23485 (s : Reads G) : Core.Red G.1 G.2 e2131 e13335 :=
  baseFull (.red_app e2130 e13334 e1 (h23484 s) ⟨by decide, by decide⟩)

private theorem h23486 (s : Reads G) : Core.Red G.1 G.2 e2132 e13336 :=
  baseFull (.red_app e2131 e13335 e1 (h23485 s) ⟨by decide, by decide⟩)

private theorem h23487 (s : Reads G) : Core.Red G.1 G.2 e2268 e13337 :=
  baseFull (.red_app e2132 e13336 e2267 (h23486 s) ⟨by decide, by decide⟩)

private theorem h23488 (s : Reads G) : Core.Red G.1 G.2 e13312 e13338 :=
  baseFull (.red_app e2268 e13337 e74 (h23487 s) ⟨by decide, by decide⟩)

private theorem h23489 (s : Reads G) : Core.Red G.1 G.2 e13319 e13339 :=
  baseFull (.red_app e13312 e13338 e4353 (h23488 s) ⟨by decide, by decide⟩)

private theorem h23494 (s : Reads G) : Core.Red G.1 G.2 e13334 e13342 :=
  baseFull (.red_beta e0 e13332 e1 e13342 (by exact plugCorrect [e1] rfl e13332 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23495 (s : Reads G) : Core.Red G.1 G.2 e13335 e13343 :=
  baseFull (.red_app e13334 e13342 e1 (h23494 s) ⟨by decide, by decide⟩)

private theorem h23499 (s : Reads G) : Core.Red G.1 G.2 e13343 e13345 :=
  baseFull (.red_beta e0 e13341 e1 e13345 (by exact plugCorrect [e1] rfl e13341 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23500 (s : Reads G) : Core.Red G.1 G.2 e13335 e13345 :=
  baseFull (.red_trans e13335 e13343 e13345 (h23495 s) (h23499 s) ⟨by decide, by decide⟩)

private theorem h23501 (s : Reads G) : Core.Red G.1 G.2 e13336 e13346 :=
  baseFull (.red_app e13335 e13345 e1 (h23500 s) ⟨by decide, by decide⟩)

private theorem h23504 (s : Reads G) : Core.Red G.1 G.2 e13346 e13347 :=
  baseFull (.red_beta e7652 e13344 e1 e13347 (by exact plugCorrect [e1] rfl e13344 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23505 (s : Reads G) : Core.Red G.1 G.2 e13336 e13347 :=
  baseFull (.red_trans e13336 e13346 e13347 (h23501 s) (h23504 s) ⟨by decide, by decide⟩)

private theorem h23506 (s : Reads G) : Core.Red G.1 G.2 e13337 e13348 :=
  baseFull (.red_app e13336 e13347 e2267 (h23505 s) ⟨by decide, by decide⟩)

private theorem h23510 (s : Reads G) : Core.Red G.1 G.2 e13348 e13349 :=
  baseFull (.red_beta e13240 e2124 e2267 e13349 (by exact plugCorrect [e2267] rfl e2124 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23511 (s : Reads G) : Core.Red G.1 G.2 e13337 e13349 :=
  baseFull (.red_trans e13337 e13348 e13349 (h23506 s) (h23510 s) ⟨by decide, by decide⟩)

private theorem h23512 (s : Reads G) : Core.Red G.1 G.2 e13338 e13350 :=
  baseFull (.red_app e13337 e13349 e74 (h23511 s) ⟨by decide, by decide⟩)

private theorem h23513 (s : Reads G) : Core.Red G.1 G.2 e13339 e13351 :=
  baseFull (.red_app e13338 e13350 e4353 (h23512 s) ⟨by decide, by decide⟩)

private theorem h23528 (s : Reads G) : Core.Red G.1 G.2 e2167 e13365 :=
  baseFull (.red_delta 309 1 0 [Level.zero] e2166 e2140 e13365 rfl s.plain126 s.elim126 s.v126 s.c126 (by lv) ⟨by decide, by decide⟩)

private theorem h23529 (s : Reads G) : Core.Red G.1 G.2 e2168 e13366 :=
  baseFull (.red_app e2167 e13365 e1 (h23528 s) ⟨by decide, by decide⟩)

private theorem h23530 (s : Reads G) : Core.Red G.1 G.2 e2267 e13367 :=
  baseFull (.red_app e2168 e13366 e2266 (h23529 s) ⟨by decide, by decide⟩)

private theorem h23544 (s : Reads G) : Core.Red G.1 G.2 e13366 e13378 :=
  baseFull (.red_beta e0 e13364 e1 e13378 (by exact plugCorrect [e1] rfl e13364 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23545 (s : Reads G) : Core.Red G.1 G.2 e13367 e13379 :=
  baseFull (.red_app e13366 e13378 e2266 (h23544 s) ⟨by decide, by decide⟩)

private theorem h23560 (s : Reads G) : Core.Red G.1 G.2 e13379 e13385 :=
  baseFull (.red_beta e2170 e13377 e2266 e13385 (by exact plugCorrect [e2266] rfl e13377 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23561 (s : Reads G) : Core.Red G.1 G.2 e13367 e13385 :=
  baseFull (.red_trans e13367 e13379 e13385 (h23545 s) (h23560 s) ⟨by decide, by decide⟩)

private theorem h23562 (s : Reads G) : Core.Red G.1 G.2 e2267 e13385 :=
  baseFull (.red_trans e2267 e13367 e13385 (h23530 s) (h23561 s) ⟨by decide, by decide⟩)

private theorem h23570 (s : Reads G) : Core.Red G.1 G.2 e13349 e13384 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 305 0 e2267 e13385 e13384 (.inr (h23562 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨306,3,1,0,0,[Level.zero,Level.zero,Level.zero],[e1,e1,e1,e13384],s.hmod.fields,by decide,s.hmod.parent,IotaWitness.spine 306 [Level.zero,Level.zero,Level.zero] [e1,e1,e1,e13384],getOfLookup rfl,⟨rfl,⟨0,s.hmod.data⟩,rfl,s.hmod.universes.symm⟩⟩

private theorem h23571 (s : Reads G) : Core.Red G.1 G.2 e13350 e13386 :=
  baseFull (.red_app e13349 e13384 e74 (h23570 s) ⟨by decide, by decide⟩)

private theorem h23576 (s : Reads G) : Core.Red G.1 G.2 e13386 e13389 :=
  baseFull (.red_beta e1 e13383 e74 e13389 (by exact plugCorrect [e74] rfl e13383 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23577 (s : Reads G) : Core.Red G.1 G.2 e13350 e13389 :=
  baseFull (.red_trans e13350 e13386 e13389 (h23571 s) (h23576 s) ⟨by decide, by decide⟩)

private theorem h23578 (s : Reads G) : Core.Red G.1 G.2 e13351 e13390 :=
  baseFull (.red_app e13350 e13389 e4353 (h23577 s) ⟨by decide, by decide⟩)

private theorem h23581 (s : Reads G) : Core.Red G.1 G.2 e13390 e13391 :=
  baseFull (.red_beta e1 e13388 e4353 e13391 (by exact plugCorrect [e4353] rfl e13388 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23582 (s : Reads G) : Core.Red G.1 G.2 e13351 e13391 :=
  baseFull (.red_trans e13351 e13390 e13391 (h23578 s) (h23581 s) ⟨by decide, by decide⟩)

private theorem h23586 (s : Reads G) : Core.Red G.1 G.2 e13356 e13393 :=
  baseFull (.red_delta 303 1 0 [Level.zero] e2156 e2153 e13393 rfl s.plain129 s.elim129 s.v129 s.c129 (by lv) ⟨by decide, by decide⟩)

private theorem h23587 (s : Reads G) : Core.Red G.1 G.2 e13371 e13394 :=
  baseFull (.red_app e13356 e13393 e1 (h23586 s) ⟨by decide, by decide⟩)

private theorem h23588 (s : Reads G) : Core.Red G.1 G.2 e13380 e13395 :=
  baseFull (.red_app e13371 e13394 e2266 (h23587 s) ⟨by decide, by decide⟩)

private theorem h23589 (s : Reads G) : Core.Red G.1 G.2 e13387 e13396 :=
  baseFull (.red_app e13380 e13395 e74 (h23588 s) ⟨by decide, by decide⟩)

private theorem h23590 (s : Reads G) : Core.Red G.1 G.2 e13391 e13397 :=
  baseFull (.red_app e13387 e13396 e4353 (h23589 s) ⟨by decide, by decide⟩)

private theorem h23593 (s : Reads G) : Core.Red G.1 G.2 e13394 e13398 :=
  baseFull (.red_beta e0 e13392 e1 e13398 (by exact plugCorrect [e1] rfl e13392 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23594 (s : Reads G) : Core.Red G.1 G.2 e13395 e13399 :=
  baseFull (.red_app e13394 e13398 e2266 (h23593 s) ⟨by decide, by decide⟩)

private theorem h23597 (s : Reads G) : Core.Red G.1 G.2 e13399 e13400 :=
  baseFull (.red_beta e2170 e2154 e2266 e13400 (by exact plugCorrect [e2266] rfl e2154 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23598 (s : Reads G) : Core.Red G.1 G.2 e13395 e13400 :=
  baseFull (.red_trans e13395 e13399 e13400 (h23594 s) (h23597 s) ⟨by decide, by decide⟩)

private theorem h23599 (s : Reads G) : Core.Red G.1 G.2 e13396 e13401 :=
  baseFull (.red_app e13395 e13400 e74 (h23598 s) ⟨by decide, by decide⟩)

private theorem h23600 (s : Reads G) : Core.Red G.1 G.2 e13397 e13402 :=
  baseFull (.red_app e13396 e13401 e4353 (h23599 s) ⟨by decide, by decide⟩)

private theorem h23602 (s : Reads G) : Core.Red G.1 G.2 e2266 e2265 :=
  baseFull (.red_delta 304 0 0 [] e2265 e2170 e2265 rfl s.plain130 s.elim130 s.v130 s.c130 (by lv) ⟨by decide, by decide⟩)

private theorem h23608 (s : Reads G) : Core.Red G.1 G.2 e13400 e2264 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 300 0 e2266 e2265 e2264 (.inr (h23602 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨301,1,1,0,0,[Level.zero],[e1,e2264],s.mod.fields,by decide,s.mod.parent,IotaWitness.spine 301 [Level.zero] [e1,e2264],getOfLookup rfl,⟨rfl,⟨0,s.mod.data⟩,rfl,s.mod.universes.symm⟩⟩

private theorem h23609 (s : Reads G) : Core.Red G.1 G.2 e13401 e13403 :=
  baseFull (.red_app e13400 e2264 e74 (h23608 s) ⟨by decide, by decide⟩)

private theorem h23610 (s : Reads G) : Core.Red G.1 G.2 e13402 e13404 :=
  baseFull (.red_app e13401 e13403 e4353 (h23609 s) ⟨by decide, by decide⟩)

private theorem h23626 (s : Reads G) : Core.Red G.1 G.2 e13405 e13411 :=
  baseFull (.red_beta e1 e2262 e74 e13411 (by exact plugCorrect [e74] rfl e2262 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23627 (s : Reads G) : Core.Red G.1 G.2 e13406 e13412 :=
  baseFull (.red_app e13405 e13411 e4353 (h23626 s) ⟨by decide, by decide⟩)

private theorem h23634 (s : Reads G) : Core.Red G.1 G.2 e13412 e13415 :=
  baseFull (.red_beta e1 e13410 e4353 e13415 (by exact plugCorrect [e4353] rfl e13410 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23635 (s : Reads G) : Core.Red G.1 G.2 e13406 e13415 :=
  baseFull (.red_trans e13406 e13412 e13415 (h23627 s) (h23634 s) ⟨by decide, by decide⟩)

private theorem h23649 (s : Reads G) : Core.Red G.1 G.2 e2219 e13424 :=
  baseFull (.red_delta 137 1 0 [(Level.succ Level.zero)] e2218 e2202 e13424 rfl s.plain133 s.elim133 s.v133 s.c133 (by lv) ⟨by decide, by decide⟩)

private theorem h23650 (s : Reads G) : Core.Red G.1 G.2 e2222 e13425 :=
  baseFull (.red_app e2219 e13424 e2221 (h23649 s) ⟨by decide, by decide⟩)

private theorem h23651 (s : Reads G) : Core.Red G.1 G.2 e13407 e13426 :=
  baseFull (.red_app e2222 e13425 e74 (h23650 s) ⟨by decide, by decide⟩)

private theorem h23652 (s : Reads G) : Core.Red G.1 G.2 e13413 e13427 :=
  baseFull (.red_app e13407 e13426 e4353 (h23651 s) ⟨by decide, by decide⟩)

private theorem h23653 (s : Reads G) : Core.Red G.1 G.2 e13414 e13428 :=
  baseFull (.red_app e13413 e13427 e2225 (h23652 s) ⟨by decide, by decide⟩)

private theorem h23654 (s : Reads G) : Core.Red G.1 G.2 e13415 e13429 :=
  baseFull (.red_app e13414 e13428 e2260 (h23653 s) ⟨by decide, by decide⟩)

private theorem h23696 (s : Reads G) : Core.Red G.1 G.2 e13425 e13449 :=
  baseFull (.red_beta e7987 e13423 e2221 e13449 (by exact plugCorrect [e2221] rfl e13423 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23697 (s : Reads G) : Core.Red G.1 G.2 e13426 e13450 :=
  baseFull (.red_app e13425 e13449 e74 (h23696 s) ⟨by decide, by decide⟩)

private theorem h23710 (s : Reads G) : Core.Red G.1 G.2 e13450 e13456 :=
  baseFull (.red_beta e1 e13448 e74 e13456 (by exact plugCorrect [e74] rfl e13448 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23711 (s : Reads G) : Core.Red G.1 G.2 e13426 e13456 :=
  baseFull (.red_trans e13426 e13450 e13456 (h23697 s) (h23710 s) ⟨by decide, by decide⟩)

private theorem h23712 (s : Reads G) : Core.Red G.1 G.2 e13427 e13457 :=
  baseFull (.red_app e13426 e13456 e4353 (h23711 s) ⟨by decide, by decide⟩)

private theorem h23730 (s : Reads G) : Core.Red G.1 G.2 e13457 e13468 :=
  baseFull (.red_beta e1 e13455 e4353 e13468 (by exact plugCorrect [e4353] rfl e13455 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23731 (s : Reads G) : Core.Red G.1 G.2 e13427 e13468 :=
  baseFull (.red_trans e13427 e13457 e13468 (h23712 s) (h23730 s) ⟨by decide, by decide⟩)

private theorem h23732 (s : Reads G) : Core.Red G.1 G.2 e13428 e13469 :=
  baseFull (.red_app e13427 e13468 e2225 (h23731 s) ⟨by decide, by decide⟩)

private theorem h23743 (s : Reads G) : Core.Red G.1 G.2 e13469 e13473 :=
  baseFull (.red_beta e13432 e13467 e2225 e13473 (by exact plugCorrect [e2225] rfl e13467 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23744 (s : Reads G) : Core.Red G.1 G.2 e13428 e13473 :=
  baseFull (.red_trans e13428 e13469 e13473 (h23732 s) (h23743 s) ⟨by decide, by decide⟩)

private theorem h23745 (s : Reads G) : Core.Red G.1 G.2 e13429 e13474 :=
  baseFull (.red_app e13428 e13473 e2260 (h23744 s) ⟨by decide, by decide⟩)

private theorem h23760 (s : Reads G) : Core.Red G.1 G.2 e13474 e13480 :=
  baseFull (.red_beta e13438 e13472 e2260 e13480 (by exact plugCorrect [e2260] rfl e13472 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23761 (s : Reads G) : Core.Red G.1 G.2 e13429 e13480 :=
  baseFull (.red_trans e13429 e13474 e13480 (h23745 s) (h23760 s) ⟨by decide, by decide⟩)

private theorem h23762 (s : Reads G) : Core.Red G.1 G.2 e13460 e13481 :=
  baseFull (.red_app e7988 e8059 e13459 (h10384 s) ⟨by decide, by decide⟩)

private theorem h23763 (s : Reads G) : Core.Red G.1 G.2 e13461 e13482 :=
  baseFull (.red_app e13460 e13481 e74 (h23762 s) ⟨by decide, by decide⟩)

private theorem h23764 (s : Reads G) : Core.Red G.1 G.2 e13471 e13483 :=
  baseFull (.red_app e13461 e13482 e13470 (h23763 s) ⟨by decide, by decide⟩)

private theorem h23765 (s : Reads G) : Core.Red G.1 G.2 e13480 e13484 :=
  baseFull (.red_app e13471 e13483 e13479 (h23764 s) ⟨by decide, by decide⟩)

private theorem h23793 (s : Reads G) : Core.Red G.1 G.2 e13481 e13497 :=
  baseFull (.red_beta e2359 e8058 e13459 e13497 (by exact plugCorrect [e13459] rfl e8058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23794 (s : Reads G) : Core.Red G.1 G.2 e13482 e13498 :=
  baseFull (.red_app e13481 e13497 e74 (h23793 s) ⟨by decide, by decide⟩)

private theorem h23801 (s : Reads G) : Core.Red G.1 G.2 e13498 e13501 :=
  baseFull (.red_beta e1 e13496 e74 e13501 (by exact plugCorrect [e74] rfl e13496 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23802 (s : Reads G) : Core.Red G.1 G.2 e13482 e13501 :=
  baseFull (.red_trans e13482 e13498 e13501 (h23794 s) (h23801 s) ⟨by decide, by decide⟩)

private theorem h23803 (s : Reads G) : Core.Red G.1 G.2 e13483 e13502 :=
  baseFull (.red_app e13482 e13501 e13470 (h23802 s) ⟨by decide, by decide⟩)

private theorem h23814 (s : Reads G) : Core.Red G.1 G.2 e13502 e13506 :=
  baseFull (.red_beta e13485 e13500 e13470 e13506 (by exact plugCorrect [e13470] rfl e13500 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23815 (s : Reads G) : Core.Red G.1 G.2 e13483 e13506 :=
  baseFull (.red_trans e13483 e13502 e13506 (h23803 s) (h23814 s) ⟨by decide, by decide⟩)

private theorem h23816 (s : Reads G) : Core.Red G.1 G.2 e13484 e13507 :=
  baseFull (.red_app e13483 e13506 e13479 (h23815 s) ⟨by decide, by decide⟩)

private theorem h23829 (s : Reads G) : Core.Red G.1 G.2 e13507 e13512 :=
  baseFull (.red_beta e13487 e13505 e13479 e13512 (by exact plugCorrect [e13479] rfl e13505 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23830 (s : Reads G) : Core.Red G.1 G.2 e7296 e56 :=
  baseFull (.red_trans e7296 e7297 e56 (h8576 s) (h8592 s) ⟨by decide, by decide⟩)

private theorem h23831 (s : Reads G) : Core.Red G.1 G.2 e7291 e56 :=
  baseFull (.red_trans e7291 e7296 e56 (h8572 s) (h23830 s) ⟨by decide, by decide⟩)

private theorem h23832 (s : Reads G) : Core.Red G.1 G.2 e74 e56 :=
  baseFull (.red_trans e74 e7291 e56 (h8562 s) (h23831 s) ⟨by decide, by decide⟩)

private theorem h23833 (s : Reads G) : Core.Red G.1 G.2 e74 e612 :=
  baseFull (.red_trans e74 e56 e612 (h23832 s) (h8593 s) ⟨by decide, by decide⟩)

private theorem h23844 (s : Reads G) : Core.Red G.1 G.2 e13512 e13515 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e13459) (z := e13470) (s := e13510) (mj := e74) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inr (h23833 s))

private theorem h23859 (s : Reads G) : Core.Red G.1 G.2 e13513 e13520 :=
  baseFull (.red_beta e2359 e8138 e13459 e13520 (by exact plugCorrect [e13459] rfl e8138 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23860 (s : Reads G) : Core.Red G.1 G.2 e13514 e13521 :=
  baseFull (.red_app e13513 e13520 e13470 (h23859 s) ⟨by decide, by decide⟩)

private theorem h23863 (s : Reads G) : Core.Red G.1 G.2 e13521 e13522 :=
  baseFull (.red_beta e13485 e13519 e13470 e13522 (by exact plugCorrect [e13470] rfl e13519 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23864 (s : Reads G) : Core.Red G.1 G.2 e13514 e13522 :=
  baseFull (.red_trans e13514 e13521 e13522 (h23860 s) (h23863 s) ⟨by decide, by decide⟩)

private theorem h23865 (s : Reads G) : Core.Red G.1 G.2 e13515 e13523 :=
  baseFull (.red_app e13514 e13522 e13510 (h23864 s) ⟨by decide, by decide⟩)

private theorem h23867 (s : Reads G) : Core.Red G.1 G.2 e13523 e13470 :=
  baseFull (.red_beta e13518 e13470 e13510 e13470 (by exact plugCorrect [e13510] rfl e13470 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23869 (s : Reads G) : Core.Red G.1 G.2 e13470 e74 :=
  baseFull (.red_beta e1 e74 e4353 e74 (by exact plugCorrect [e4353] rfl e74 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23870 (s : Reads G) : Core.Red G.1 G.2 e13523 e74 :=
  baseFull (.red_trans e13523 e13470 e74 (h23867 s) (h23869 s) ⟨by decide, by decide⟩)

private theorem h23871 (s : Reads G) : Core.Red G.1 G.2 e13515 e74 :=
  baseFull (.red_trans e13515 e13523 e74 (h23865 s) (h23870 s) ⟨by decide, by decide⟩)

private theorem h23872 (s : Reads G) : Core.Red G.1 G.2 e13512 e74 :=
  baseFull (.red_trans e13512 e13515 e74 (h23844 s) (h23871 s) ⟨by decide, by decide⟩)

private theorem h23873 (s : Reads G) : Core.Red G.1 G.2 e13507 e74 :=
  baseFull (.red_trans e13507 e13512 e74 (h23829 s) (h23872 s) ⟨by decide, by decide⟩)

private theorem h23874 (s : Reads G) : Core.Red G.1 G.2 e13484 e74 :=
  baseFull (.red_trans e13484 e13507 e74 (h23816 s) (h23873 s) ⟨by decide, by decide⟩)

private theorem h23877 (s : Reads G) : Core.DefEq G.1 G.2 e7297 e56 true :=
  baseFull (.defeq_red e7297 e56 e56 true true false (h8592 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e56 [] (Spine.spine_head e56 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23878 (s : Reads G) : Core.DefEq G.1 G.2 e7291 e56 true :=
  baseFull (.defeq_red e7291 e7297 e56 true true true (h8577 s) (fun _ => h23877 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23879 (s : Reads G) : Core.DefEq G.1 G.2 e74 e56 true :=
  baseFull (.defeq_red e74 e7291 e56 true true true (h8562 s) (fun _ => h23878 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23880 (s : Reads G) : Core.DefEq G.1 G.2 e13484 e56 true :=
  baseFull (.defeq_red e13484 e74 e56 true true true (h23874 s) (fun _ => h23879 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23881 (s : Reads G) : Core.DefEq G.1 G.2 e13480 e56 true :=
  baseFull (.defeq_red e13480 e13484 e56 true true true (h23765 s) (fun _ => h23880 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23882 (s : Reads G) : Core.DefEq G.1 G.2 e13429 e56 true :=
  baseFull (.defeq_red e13429 e13480 e56 true true true (h23761 s) (fun _ => h23881 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23883 (s : Reads G) : Core.DefEq G.1 G.2 e13415 e56 true :=
  baseFull (.defeq_red e13415 e13429 e56 true true true (h23654 s) (fun _ => h23882 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23884 (s : Reads G) : Core.DefEq G.1 G.2 e13406 e56 true :=
  baseFull (.defeq_red e13406 e13415 e56 true true true (h23635 s) (fun _ => h23883 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23885 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e56 2 :=
  baseFull (.normal_shape e56 2 (.inr rfl) (.shape_other _ e56 [] (Spine.spine_head e56 (fun _ _ h => nomatch h)) (by trivial)))

private theorem h23886 (s : Reads G) : Core.DefEq G.1 G.2 e13404 e56 false :=
  baseFull (.defeq_delta_nat 138 0 e2263 e1179 e13404 e56 e56 e56 [e74,e4353] false false (by rw [s.class132]; decide) (by rw [s.class132]; decide) s.v132 s.c132 (by lv) rfl (by decide) (fun _ => relax (h23884 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class109, s.class27, s.class6, s.class8, s.class7, s.class28, s.class135, s.class132,Expr.fvb]) (fun _ => h23885 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h23887 (s : Reads G) : Core.DefEq G.1 G.2 e13402 e56 false :=
  baseFull (.defeq_red e13402 e13404 e56 false false true (h23610 s) (fun _ => h23886 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23888 (s : Reads G) : Core.DefEq G.1 G.2 e13397 e56 false :=
  baseFull (.defeq_red e13397 e13402 e56 false false true (h23600 s) (fun _ => h23887 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23889 (s : Reads G) : Core.DefEq G.1 G.2 e13391 e56 false :=
  baseFull (.defeq_red e13391 e13397 e56 false false true (h23590 s) (fun _ => h23888 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23890 (s : Reads G) : Core.DefEq G.1 G.2 e13351 e56 false :=
  baseFull (.defeq_red e13351 e13391 e56 false false true (h23582 s) (fun _ => h23889 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23891 (s : Reads G) : Core.DefEq G.1 G.2 e56 e13351 false :=
  baseFull (.defeq_symm e56 e13351 false false (h23890 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23892 (s : Reads G) : Core.DefEq G.1 G.2 e7297 e13351 false :=
  baseFull (.defeq_red e7297 e56 e13351 false false true (h8592 s) (fun _ => h23891 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23893 (s : Reads G) : Core.DefEq G.1 G.2 e7291 e13351 false :=
  baseFull (.defeq_red e7291 e7297 e13351 false false true (h8577 s) (fun _ => h23892 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23894 (s : Reads G) : Core.DefEq G.1 G.2 e13351 e7291 false :=
  baseFull (.defeq_symm e13351 e7291 false false (h23893 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23895 (s : Reads G) : Core.DefEq G.1 G.2 e13339 e7291 false :=
  baseFull (.defeq_red e13339 e13351 e7291 false false true (h23513 s) (fun _ => h23894 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23896 (s : Reads G) : Core.DefEq G.1 G.2 e13319 e7291 false :=
  baseFull (.defeq_red e13319 e13339 e7291 false false true (h23489 s) (fun _ => h23895 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23897 (s : Reads G) : Core.DefEq G.1 G.2 e7291 e13319 false :=
  baseFull (.defeq_symm e7291 e13319 false false (h23896 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23898 (s : Reads G) : Core.DefEq G.1 G.2 e74 e13319 false :=
  baseFull (.defeq_red e74 e7291 e13319 false false true (h8562 s) (fun _ => h23897 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23902 (s : Reads G) : Core.DefEq G.1 G.2 e4406 e13328 false :=
  baseFull (.defeq_app e38 e74 e38 e13319 false false (fun h => (h rfl).elim) (fun _ => h23898 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e74]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e13319]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h23907 (s : Reads G) : Core.DefEq G.1 G.2 e4407 e13329 false :=
  baseFull (.defeq_app e4406 e4353 e13328 e4353 false false (fun _ => h23902 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e74,e4353]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e13319,e4353]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h23908 (s : Reads G) : Core.DefEq G.1 G.2 e4398 e13329 false :=
  baseFull (.defeq_red e4398 e4407 e13329 false false true (h185 s) (fun _ => h23907 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23909 (s : Reads G) : Core.DefEq G.1 G.2 e13329 e4398 false :=
  baseFull (.defeq_symm e13329 e4398 false false (h23908 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23910 (s : Reads G) : Core.DefEq G.1 G.2 e13327 e4398 false :=
  baseFull (.defeq_red e13327 e13329 e4398 false false true (h23477 s) (fun _ => h23909 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23911 (s : Reads G) : Core.DefEq G.1 G.2 e13325 e4398 false :=
  baseFull (.defeq_red e13325 e13327 e4398 false false true (h23475 s) (fun _ => h23910 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23912 (s : Reads G) : Core.DefEq G.1 G.2 e4398 e13325 false :=
  baseFull (.defeq_symm e4398 e13325 false false (h23911 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23913 (s : Reads G) : Core.DefEq G.1 G.2 e4393 e13325 false :=
  baseFull (.defeq_red e4393 e4398 e13325 false false true (h152 s) (fun _ => h23912 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23914 (s : Reads G) : Core.DefEq G.1 G.2 e4354 e13325 false :=
  baseFull (.defeq_red e4354 e4393 e13325 false false true (h141 s) (fun _ => h23913 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23915 (s : Reads G) : Core.DefEq G.1 G.2 e13325 e4354 false :=
  baseFull (.defeq_symm e13325 e4354 false false (h23914 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23916 (s : Reads G) : Core.DefEq G.1 G.2 e13321 e4354 false :=
  baseFull (.defeq_red e13321 e13325 e4354 false false true (h23473 s) (fun _ => h23915 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23917 (s : Reads G) : Core.DefEq G.1 G.2 e13311 e4354 false :=
  baseFull (.defeq_red e13311 e13321 e4354 false false true (h23471 s) (fun _ => h23916 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23918 (s : Reads G) : Core.DefEq G.1 G.2 e4354 e13311 false :=
  baseFull (.defeq_symm e4354 e13311 false false (h23917 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h23919 (s : Reads G) : Core.DefEq G.1 G.2 e13305 e13310 false :=
  baseFull (.defeq_pi e4354 e4354 e4354 e13309 e4354 e13311 1 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e13304] rfl e4354 0 (by decide)) (by exact plugCorrect [e13304] rfl e13309 0 (by decide)) (fun _ => h23918 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h23920 (s : Reads G) : Core.DefEq G.1 G.2 e13307 e13272 false :=
  baseFull (.defeq_pi e1 e1 e13306 e13271 e13305 e13310 0 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e13306 0 (by decide)) (by exact plugCorrect [e4352] rfl e13271 0 (by decide)) (fun _ => h23919 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h23922 (s : Reads G) : Core.Check G.1 G.2 e13262 e13300 :=
  baseFull (.check_app_open e13261 e2308 e13301 e13272 e13300 e13307 e13300 (h23421 s) (.inl rfl) (h23434 s) (fun _ => h23920 s) trivial (by exact plugCorrect [e2308] rfl e13300 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24029 (s : Reads G) : Core.Check G.1 G.2 e2246 e13600 :=
  baseFull (.check_const 132 1 0 [(Level.succ Level.zero)] e2231 e13600 rfl s.c135 (by lv) ⟨by decide, by decide⟩)

private theorem h24034 (s : Reads G) : Core.Check G.1 G.2 e2247 e13602 :=
  baseFull (.check_app e2246 e1 e13600 e0 e2230 e0 e13602 (h24029 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e2230 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24037 (s : Reads G) : Core.Check G.1 G.2 e13563 e13603 :=
  baseFull (.check_app e2247 e4524 e13602 e9 e13601 e9 e13603 (h24034 s) (.inl rfl) (h662 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4524] rfl e13601 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24042 (s : Reads G) : Core.Check G.1 G.2 e13564 e4525 :=
  baseFull (.check_app e8843 e4353 e9199 e1 e9198 e1 e4525 (h13267 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e9198 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24044 (s : Reads G) : Core.Check G.1 G.2 e13565 e1179 :=
  baseFull (.check_app e13563 e13564 e13603 e4525 e1179 e4525 e1179 (h24037 s) (.inl rfl) (h24042 s) (fun h => (h rfl).elim) (by exact plugCorrect [e13564] rfl e1179 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24046 (s : Reads G) : Core.Check G.1 G.2 e13527 e31 :=
  baseFull (.check_app e2048 e4353 e1179 e1 e31 e1 e31 (h16971 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e31 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24047 (s : Reads G) : Core.Check G.1 G.2 e13566 e1 :=
  baseFull (.check_app e13527 e4522 e31 e1 e1 e1 e1 (h24046 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24049 (s : Reads G) : Core.Check G.1 G.2 e13567 e31 :=
  baseFull (.check_app e13565 e13566 e1179 e1 e31 e1 e31 (h24044 s) (.inl rfl) (h24047 s) (fun h => (h rfl).elim) (by exact plugCorrect [e13566] rfl e31 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24050 (s : Reads G) : Core.Check G.1 G.2 e13568 e1 :=
  baseFull (.check_app e13567 e4353 e31 e1 e1 e1 e1 (h24049 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24052 (s : Reads G) : Core.Check G.1 G.2 e13569 e28 :=
  baseFull (.check_app e41 e13568 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h24050 s) (fun h => (h rfl).elim) (by exact plugCorrect [e13568] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24053 (s : Reads G) : Core.Check G.1 G.2 e13570 e9 :=
  baseFull (.check_app e13569 e4522 e28 e1 e9 e1 e9 (h24052 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24055 (s : Reads G) : Core.Check G.1 G.2 e2320 e277 :=
  baseFull (.check_const 1136 0 0 [] e277 e277 rfl s.c32 (by lv) ⟨by decide, by decide⟩)

private theorem h24056 (s : Reads G) : Core.Check G.1 G.2 e13533 e4521 :=
  baseFull (.check_app e2320 e4352 e277 e1 e276 e1 e4521 (h24055 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e276 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24057 (s : Reads G) : Core.Check G.1 G.2 e13571 e4540 :=
  baseFull (.check_app e13533 e4522 e4521 e1 e4520 e1 e4540 (h24056 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e4520 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24070 (s : Reads G) : Core.Check G.1 G.2 e4544 e4525 :=
  baseFull (.check_fvar 2 e4525 ⟨by decide, by decide⟩)

private theorem h24072 (s : Reads G) : Core.Check G.1 G.2 e13604 e1179 :=
  baseFull (.check_app e13563 e4544 e13603 e4525 e1179 e4525 e1179 (h24037 s) (.inl rfl) (h24070 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4544] rfl e1179 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24073 (s : Reads G) : Core.Check G.1 G.2 e13605 e31 :=
  baseFull (.check_app e13604 e13566 e1179 e1 e31 e1 e31 (h24072 s) (.inl rfl) (h24047 s) (fun h => (h rfl).elim) (by exact plugCorrect [e13566] rfl e31 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24074 (s : Reads G) : Core.Check G.1 G.2 e13606 e1 :=
  baseFull (.check_app e13605 e4353 e31 e1 e1 e1 e1 (h24073 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24076 (s : Reads G) : Core.Check G.1 G.2 e13607 e28 :=
  baseFull (.check_app e41 e13606 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h24074 s) (fun h => (h rfl).elim) (by exact plugCorrect [e13606] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24077 (s : Reads G) : Core.Check G.1 G.2 e13608 e9 :=
  baseFull (.check_app e13607 e4522 e28 e1 e9 e1 e9 (h24076 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24079 (s : Reads G) : Core.Check G.1 G.2 e13577 e4526 :=
  baseFull (.check_lam e4525 e13576 e13608 e9 e9 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4544] rfl e13576 0 (by decide)) (h664 s) (.inl rfl) (h24077 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h24097 (s : Reads G) : Core.Check G.1 G.2 e13578 e13616 :=
  baseFull (.check_app e13571 e13577 e4540 e4526 e4539 e4526 e13616 (h24057 s) (.inl rfl) (h24079 s) (fun h => (h rfl).elim) (by exact plugCorrect [e13577] rfl e4539 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24106 (s : Reads G) : Core.Check G.1 G.2 e13579 e13619 :=
  baseFull (.check_app e13578 e13564 e13616 e4525 e13615 e4525 e13619 (h24097 s) (.inl rfl) (h24042 s) (fun h => (h rfl).elim) (by exact plugCorrect [e13564] rfl e13615 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24109 (s : Reads G) : Core.Check G.1 G.2 e2334 e2055 :=
  baseFull (.check_const 1137 0 0 [] e2055 e2055 rfl s.c119 (by lv) ⟨by decide, by decide⟩)

private theorem h24118 (s : Reads G) : Core.Check G.1 G.2 e13545 e13623 :=
  baseFull (.check_app e2334 e4353 e2055 e1 e2054 e1 e13623 (h24109 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e2054 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24122 (s : Reads G) : Core.Check G.1 G.2 e13580 e13626 :=
  baseFull (.check_app e13545 e4522 e13623 e1 e13622 e1 e13626 (h24118 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e13622 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24124 (s : Reads G) : Core.Check G.1 G.2 e13595 e13625 :=
  baseFull (.check_app e13580 e8793 e13626 e8782 e13625 e8782 e13625 (h24122 s) (.inl rfl) (h12465 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8793] rfl e13625 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24126 (s : Reads G) : Core.Check G.1 G.2 e13596 e13627 :=
  baseFull (.check_lam e4524 e13595 e13595 e13625 e13625 e9 3 Level.zero (by decide) (by exact plugCorrect [e4558] rfl e13595 0 (by decide)) (h662 s) (.inl rfl) (h24124 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h24146 (s : Reads G) : Core.Red G.1 G.2 e13630 e13635 :=
  baseFull (.red_beta e4525 e13576 e13629 e13635 (by exact plugCorrect [e13629] rfl e13576 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24147 (s : Reads G) : Core.Red G.1 G.2 e13634 e13636 :=
  baseFull (.red_app e41 e4391 e13633 (h139 s) ⟨by decide, by decide⟩)

private theorem h24148 (s : Reads G) : Core.Red G.1 G.2 e13635 e13637 :=
  baseFull (.red_app e13634 e13636 e4522 (h24147 s) ⟨by decide, by decide⟩)

private theorem h24149 (s : Reads G) : Core.Red G.1 G.2 e13624 e13638 :=
  baseFull (.red_app e41 e4391 e13566 (h139 s) ⟨by decide, by decide⟩)

private theorem h24150 (s : Reads G) : Core.Red G.1 G.2 e13625 e13639 :=
  baseFull (.red_app e13624 e13638 e4522 (h24149 s) ⟨by decide, by decide⟩)

private theorem h24151 (s : Reads G) : Core.Red G.1 G.2 e13638 e13640 :=
  baseFull (.red_app e4391 e4396 e13566 (h150 s) ⟨by decide, by decide⟩)

private theorem h24152 (s : Reads G) : Core.Red G.1 G.2 e13639 e13641 :=
  baseFull (.red_app e13638 e13640 e4522 (h24151 s) ⟨by decide, by decide⟩)

private theorem h24153 (s : Reads G) : Core.Red G.1 G.2 e13636 e13642 :=
  baseFull (.red_app e4391 e4396 e13633 (h150 s) ⟨by decide, by decide⟩)

private theorem h24154 (s : Reads G) : Core.Red G.1 G.2 e13637 e13643 :=
  baseFull (.red_app e13636 e13642 e4522 (h24153 s) ⟨by decide, by decide⟩)

private theorem h24155 (s : Reads G) : Core.Red G.1 G.2 e13642 e13644 :=
  baseFull (.red_app e4396 e38 e13633 (h183 s) ⟨by decide, by decide⟩)

private theorem h24156 (s : Reads G) : Core.Red G.1 G.2 e13643 e13645 :=
  baseFull (.red_app e13642 e13644 e4522 (h24155 s) ⟨by decide, by decide⟩)

private theorem h24157 (s : Reads G) : Core.Red G.1 G.2 e13640 e13646 :=
  baseFull (.red_app e4396 e38 e13566 (h183 s) ⟨by decide, by decide⟩)

private theorem h24158 (s : Reads G) : Core.Red G.1 G.2 e13641 e13647 :=
  baseFull (.red_app e13640 e13646 e4522 (h24157 s) ⟨by decide, by decide⟩)

private theorem h24159 (s : Reads G) : Core.Red G.1 G.2 e13527 e13648 :=
  baseFull (.red_app e2048 e2047 e4353 (h23182 s) ⟨by decide, by decide⟩)

private theorem h24160 (s : Reads G) : Core.Red G.1 G.2 e13566 e13649 :=
  baseFull (.red_app e13527 e13648 e4522 (h24159 s) ⟨by decide, by decide⟩)

private theorem h24176 (s : Reads G) : Core.Red G.1 G.2 e13648 e13658 :=
  baseFull (.red_beta e1 e2046 e4353 e13658 (by exact plugCorrect [e4353] rfl e2046 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24177 (s : Reads G) : Core.Red G.1 G.2 e13649 e13659 :=
  baseFull (.red_app e13648 e13658 e4522 (h24176 s) ⟨by decide, by decide⟩)

private theorem h24187 (s : Reads G) : Core.Red G.1 G.2 e13659 e13666 :=
  baseFull (.red_beta e1 e13657 e4522 e13666 (by exact plugCorrect [e4522] rfl e13657 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24188 (s : Reads G) : Core.Red G.1 G.2 e13649 e13666 :=
  baseFull (.red_trans e13649 e13659 e13666 (h24177 s) (h24187 s) ⟨by decide, by decide⟩)

private theorem h24202 (s : Reads G) : Core.Red G.1 G.2 e2246 e13676 :=
  baseFull (.red_delta 132 1 0 [(Level.succ Level.zero)] e2245 e2231 e13676 rfl s.plain135 s.elim135 s.v135 s.c135 (by lv) ⟨by decide, by decide⟩)

private theorem h24203 (s : Reads G) : Core.Red G.1 G.2 e2247 e13677 :=
  baseFull (.red_app e2246 e13676 e1 (h24202 s) ⟨by decide, by decide⟩)

private theorem h24204 (s : Reads G) : Core.Red G.1 G.2 e13563 e13678 :=
  baseFull (.red_app e2247 e13677 e4524 (h24203 s) ⟨by decide, by decide⟩)

private theorem h24205 (s : Reads G) : Core.Red G.1 G.2 e13631 e13679 :=
  baseFull (.red_app e13563 e13678 e13629 (h24204 s) ⟨by decide, by decide⟩)

private theorem h24206 (s : Reads G) : Core.Red G.1 G.2 e13632 e13680 :=
  baseFull (.red_app e13631 e13679 e13566 (h24205 s) ⟨by decide, by decide⟩)

private theorem h24207 (s : Reads G) : Core.Red G.1 G.2 e13633 e13681 :=
  baseFull (.red_app e13632 e13680 e4353 (h24206 s) ⟨by decide, by decide⟩)

private theorem h24221 (s : Reads G) : Core.Red G.1 G.2 e13677 e13689 :=
  baseFull (.red_beta e0 e13675 e1 e13689 (by exact plugCorrect [e1] rfl e13675 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24222 (s : Reads G) : Core.Red G.1 G.2 e13678 e13690 :=
  baseFull (.red_app e13677 e13689 e4524 (h24221 s) ⟨by decide, by decide⟩)

private theorem h24239 (s : Reads G) : Core.Red G.1 G.2 e13690 e13699 :=
  baseFull (.red_beta e9 e13688 e4524 e13699 (by exact plugCorrect [e4524] rfl e13688 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24240 (s : Reads G) : Core.Red G.1 G.2 e13678 e13699 :=
  baseFull (.red_trans e13678 e13690 e13699 (h24222 s) (h24239 s) ⟨by decide, by decide⟩)

private theorem h24241 (s : Reads G) : Core.Red G.1 G.2 e13679 e13700 :=
  baseFull (.red_app e13678 e13699 e13629 (h24240 s) ⟨by decide, by decide⟩)

private theorem h24253 (s : Reads G) : Core.Red G.1 G.2 e13700 e13705 :=
  baseFull (.red_beta e4525 e13698 e13629 e13705 (by exact plugCorrect [e13629] rfl e13698 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24254 (s : Reads G) : Core.Red G.1 G.2 e13679 e13705 :=
  baseFull (.red_trans e13679 e13700 e13705 (h24241 s) (h24253 s) ⟨by decide, by decide⟩)

private theorem h24255 (s : Reads G) : Core.Red G.1 G.2 e13680 e13706 :=
  baseFull (.red_app e13679 e13705 e13566 (h24254 s) ⟨by decide, by decide⟩)

private theorem h24266 (s : Reads G) : Core.Red G.1 G.2 e13706 e13710 :=
  baseFull (.red_beta e1 e13704 e13566 e13710 (by exact plugCorrect [e13566] rfl e13704 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24267 (s : Reads G) : Core.Red G.1 G.2 e13680 e13710 :=
  baseFull (.red_trans e13680 e13706 e13710 (h24255 s) (h24266 s) ⟨by decide, by decide⟩)

private theorem h24268 (s : Reads G) : Core.Red G.1 G.2 e13681 e13711 :=
  baseFull (.red_app e13680 e13710 e4353 (h24267 s) ⟨by decide, by decide⟩)

private theorem h24273 (s : Reads G) : Core.Red G.1 G.2 e13711 e13713 :=
  baseFull (.red_beta e1 e13709 e4353 e13713 (by exact plugCorrect [e4353] rfl e13709 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24274 (s : Reads G) : Core.Red G.1 G.2 e13681 e13713 :=
  baseFull (.red_trans e13681 e13711 e13713 (h24268 s) (h24273 s) ⟨by decide, by decide⟩)

private theorem h24275 (s : Reads G) : Core.Red G.1 G.2 e13691 e13714 :=
  baseFull (.red_app e1712 e9704 e4524 (h14425 s) ⟨by decide, by decide⟩)

private theorem h24276 (s : Reads G) : Core.Red G.1 G.2 e13701 e13715 :=
  baseFull (.red_app e13691 e13714 e13629 (h24275 s) ⟨by decide, by decide⟩)

private theorem h24277 (s : Reads G) : Core.Red G.1 G.2 e13708 e13716 :=
  baseFull (.red_app e13701 e13715 e13707 (h24276 s) ⟨by decide, by decide⟩)

private theorem h24278 (s : Reads G) : Core.Red G.1 G.2 e13713 e13717 :=
  baseFull (.red_app e13708 e13716 e13712 (h24277 s) ⟨by decide, by decide⟩)

private theorem h24279 (s : Reads G) : Core.Red G.1 G.2 e10642 e13718 :=
  baseFull (.red_app e10640 e11105 e10641 (h17976 s) ⟨by decide, by decide⟩)

private theorem h24280 (s : Reads G) : Core.Red G.1 G.2 e13664 e13719 :=
  baseFull (.red_app e10642 e13718 e13663 (h24279 s) ⟨by decide, by decide⟩)

private theorem h24281 (s : Reads G) : Core.Red G.1 G.2 e13666 e13720 :=
  baseFull (.red_app e13664 e13719 e13665 (h24280 s) ⟨by decide, by decide⟩)

private theorem h24282 (s : Reads G) : Core.Red G.1 G.2 e13718 e13721 :=
  baseFull (.red_app e11105 e11124 e10641 (h18008 s) ⟨by decide, by decide⟩)

private theorem h24298 (s : Reads G) : Core.Red G.1 G.2 e13721 e13729 :=
  baseFull (.red_beta e10655 e11123 e10641 e13729 (by exact plugCorrect [e10641] rfl e11123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24299 (s : Reads G) : Core.Red G.1 G.2 e13718 e13729 :=
  baseFull (.red_trans e13718 e13721 e13729 (h24282 s) (h24298 s) ⟨by decide, by decide⟩)

private theorem h24300 (s : Reads G) : Core.Red G.1 G.2 e13719 e13730 :=
  baseFull (.red_app e13718 e13729 e13663 (h24299 s) ⟨by decide, by decide⟩)

private theorem h24309 (s : Reads G) : Core.Red G.1 G.2 e13730 e13733 :=
  baseFull (.red_beta e10695 e13728 e13663 e13733 (by exact plugCorrect [e13663] rfl e13728 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24310 (s : Reads G) : Core.Red G.1 G.2 e13719 e13733 :=
  baseFull (.red_trans e13719 e13730 e13733 (h24300 s) (h24309 s) ⟨by decide, by decide⟩)

private theorem h24311 (s : Reads G) : Core.Red G.1 G.2 e13720 e13734 :=
  baseFull (.red_app e13719 e13733 e13665 (h24310 s) ⟨by decide, by decide⟩)

private theorem h24320 (s : Reads G) : Core.Red G.1 G.2 e13734 e13737 :=
  baseFull (.red_beta e10696 e13732 e13665 e13737 (by exact plugCorrect [e13665] rfl e13732 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24321 (s : Reads G) : Core.Red G.1 G.2 e13720 e13737 :=
  baseFull (.red_trans e13720 e13734 e13737 (h24311 s) (h24320 s) ⟨by decide, by decide⟩)

private theorem h24322 (s : Reads G) : Core.Red G.1 G.2 e13714 e13738 :=
  baseFull (.red_app e9704 e9719 e4524 (h14448 s) ⟨by decide, by decide⟩)

private theorem h24351 (s : Reads G) : Core.Red G.1 G.2 e13738 e13754 :=
  baseFull (.red_beta e9 e9718 e4524 e13754 (by exact plugCorrect [e4524] rfl e9718 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24352 (s : Reads G) : Core.Red G.1 G.2 e13714 e13754 :=
  baseFull (.red_trans e13714 e13738 e13754 (h24322 s) (h24351 s) ⟨by decide, by decide⟩)

private theorem h24353 (s : Reads G) : Core.Red G.1 G.2 e13715 e13755 :=
  baseFull (.red_app e13714 e13754 e13629 (h24352 s) ⟨by decide, by decide⟩)

private theorem h24369 (s : Reads G) : Core.Red G.1 G.2 e13755 e13763 :=
  baseFull (.red_beta e4525 e13753 e13629 e13763 (by exact plugCorrect [e13629] rfl e13753 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24370 (s : Reads G) : Core.Red G.1 G.2 e13715 e13763 :=
  baseFull (.red_trans e13715 e13755 e13763 (h24353 s) (h24369 s) ⟨by decide, by decide⟩)

private theorem h24371 (s : Reads G) : Core.Red G.1 G.2 e13716 e13764 :=
  baseFull (.red_app e13715 e13763 e13707 (h24370 s) ⟨by decide, by decide⟩)

private theorem h24380 (s : Reads G) : Core.Red G.1 G.2 e13764 e13767 :=
  baseFull (.red_beta e13739 e13762 e13707 e13767 (by exact plugCorrect [e13707] rfl e13762 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24381 (s : Reads G) : Core.Red G.1 G.2 e13716 e13767 :=
  baseFull (.red_trans e13716 e13764 e13767 (h24371 s) (h24380 s) ⟨by decide, by decide⟩)

private theorem h24382 (s : Reads G) : Core.Red G.1 G.2 e13717 e13768 :=
  baseFull (.red_app e13716 e13767 e13712 (h24381 s) ⟨by decide, by decide⟩)

private theorem h24391 (s : Reads G) : Core.Red G.1 G.2 e13768 e13771 :=
  baseFull (.red_beta e13740 e13766 e13712 e13771 (by exact plugCorrect [e13712] rfl e13766 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24392 (s : Reads G) : Core.Red G.1 G.2 e13717 e13771 :=
  baseFull (.red_trans e13717 e13768 e13771 (h24382 s) (h24391 s) ⟨by decide, by decide⟩)

private theorem h24393 (s : Reads G) : Core.Red G.1 G.2 e13743 e13772 :=
  baseFull (.red_app e4584 e4650 e13742 (h898 s) ⟨by decide, by decide⟩)

private theorem h24394 (s : Reads G) : Core.Red G.1 G.2 e13757 e13773 :=
  baseFull (.red_app e13743 e13772 e13756 (h24393 s) ⟨by decide, by decide⟩)

private theorem h24395 (s : Reads G) : Core.Red G.1 G.2 e13769 e13774 :=
  baseFull (.red_app e13757 e13773 e13712 (h24394 s) ⟨by decide, by decide⟩)

private theorem h24396 (s : Reads G) : Core.Red G.1 G.2 e13770 e13775 :=
  baseFull (.red_app e13769 e13774 e13707 (h24395 s) ⟨by decide, by decide⟩)

private theorem h24397 (s : Reads G) : Core.Red G.1 G.2 e13771 e13776 :=
  baseFull (.red_app e13770 e13775 e13760 (h24396 s) ⟨by decide, by decide⟩)

private theorem h24398 (s : Reads G) : Core.Red G.1 G.2 e13723 e13777 :=
  baseFull (.red_app e11113 e11183 e13722 (h18138 s) ⟨by decide, by decide⟩)

private theorem h24399 (s : Reads G) : Core.Red G.1 G.2 e13735 e13778 :=
  baseFull (.red_app e13723 e13777 e13665 (h24398 s) ⟨by decide, by decide⟩)

private theorem h24400 (s : Reads G) : Core.Red G.1 G.2 e13736 e13779 :=
  baseFull (.red_app e13735 e13778 e13663 (h24399 s) ⟨by decide, by decide⟩)

private theorem h24401 (s : Reads G) : Core.Red G.1 G.2 e13737 e13780 :=
  baseFull (.red_app e13736 e13779 e13726 (h24400 s) ⟨by decide, by decide⟩)

private theorem h24402 (s : Reads G) : Core.Red G.1 G.2 e13777 e13781 :=
  baseFull (.red_app e11183 e11196 e13722 (h18163 s) ⟨by decide, by decide⟩)

private theorem h24411 (s : Reads G) : Core.Red G.1 G.2 e13781 e13784 :=
  baseFull (.red_beta e122 e11195 e13722 e13784 (by exact plugCorrect [e13722] rfl e11195 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24412 (s : Reads G) : Core.Red G.1 G.2 e13777 e13784 :=
  baseFull (.red_trans e13777 e13781 e13784 (h24402 s) (h24411 s) ⟨by decide, by decide⟩)

private theorem h24413 (s : Reads G) : Core.Red G.1 G.2 e13778 e13785 :=
  baseFull (.red_app e13777 e13784 e13665 (h24412 s) ⟨by decide, by decide⟩)

private theorem h24423 (s : Reads G) : Core.Red G.1 G.2 e13785 e13789 :=
  baseFull (.red_beta e11188 e13783 e13665 e13789 (by exact plugCorrect [e13665] rfl e13783 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24424 (s : Reads G) : Core.Red G.1 G.2 e13778 e13789 :=
  baseFull (.red_trans e13778 e13785 e13789 (h24413 s) (h24423 s) ⟨by decide, by decide⟩)

private theorem h24425 (s : Reads G) : Core.Red G.1 G.2 e13779 e13790 :=
  baseFull (.red_app e13778 e13789 e13663 (h24424 s) ⟨by decide, by decide⟩)

private theorem h24431 (s : Reads G) : Core.Red G.1 G.2 e13790 e13792 :=
  baseFull (.red_beta e11189 e13788 e13663 e13792 (by exact plugCorrect [e13663] rfl e13788 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24432 (s : Reads G) : Core.Red G.1 G.2 e13779 e13792 :=
  baseFull (.red_trans e13779 e13790 e13792 (h24425 s) (h24431 s) ⟨by decide, by decide⟩)

private theorem h24433 (s : Reads G) : Core.Red G.1 G.2 e13780 e13793 :=
  baseFull (.red_app e13779 e13792 e13726 (h24432 s) ⟨by decide, by decide⟩)

private theorem h24454 (s : Reads G) : Core.Red G.1 G.2 e13772 e13802 :=
  baseFull (.red_beta e4642 e4649 e13742 e13802 (by exact plugCorrect [e13742] rfl e4649 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24455 (s : Reads G) : Core.Red G.1 G.2 e13773 e13803 :=
  baseFull (.red_app e13772 e13802 e13756 (h24454 s) ⟨by decide, by decide⟩)

private theorem h24464 (s : Reads G) : Core.Red G.1 G.2 e13803 e13806 :=
  baseFull (.red_beta e122 e13801 e13756 e13806 (by exact plugCorrect [e13756] rfl e13801 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24465 (s : Reads G) : Core.Red G.1 G.2 e13773 e13806 :=
  baseFull (.red_trans e13773 e13803 e13806 (h24455 s) (h24464 s) ⟨by decide, by decide⟩)

private theorem h24466 (s : Reads G) : Core.Red G.1 G.2 e13774 e13807 :=
  baseFull (.red_app e13773 e13806 e13712 (h24465 s) ⟨by decide, by decide⟩)

private theorem h24476 (s : Reads G) : Core.Red G.1 G.2 e13807 e13811 :=
  baseFull (.red_beta e13794 e13805 e13712 e13811 (by exact plugCorrect [e13712] rfl e13805 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24477 (s : Reads G) : Core.Red G.1 G.2 e13774 e13811 :=
  baseFull (.red_trans e13774 e13807 e13811 (h24466 s) (h24476 s) ⟨by decide, by decide⟩)

private theorem h24478 (s : Reads G) : Core.Red G.1 G.2 e13775 e13812 :=
  baseFull (.red_app e13774 e13811 e13707 (h24477 s) ⟨by decide, by decide⟩)

private theorem h24484 (s : Reads G) : Core.Red G.1 G.2 e13812 e13814 :=
  baseFull (.red_beta e13795 e13810 e13707 e13814 (by exact plugCorrect [e13707] rfl e13810 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24485 (s : Reads G) : Core.Red G.1 G.2 e13744 e13815 :=
  baseFull (.red_app e1690 e1689 e4524 (h14161 s) ⟨by decide, by decide⟩)

private theorem h24486 (s : Reads G) : Core.Red G.1 G.2 e13756 e13816 :=
  baseFull (.red_app e13744 e13815 e13629 (h24485 s) ⟨by decide, by decide⟩)

private theorem h24489 (s : Reads G) : Core.Red G.1 G.2 e13815 e13817 :=
  baseFull (.red_beta e9 e1688 e4524 e13817 (by exact plugCorrect [e4524] rfl e1688 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24490 (s : Reads G) : Core.Red G.1 G.2 e13816 e13818 :=
  baseFull (.red_app e13815 e13817 e13629 (h24489 s) ⟨by decide, by decide⟩)

private theorem h24492 (s : Reads G) : Core.Red G.1 G.2 e13818 e13819 :=
  baseFull (.red_beta e4525 e1687 e13629 e13819 (by exact plugCorrect [e13629] rfl e1687 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24498 (s : Reads G) : Core.Red G.1 G.2 e13819 e133 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 162 0 e13629 e13629 e133 (.inl rfl) ?_ ⟨rfl,rfl⟩)))
  exact ⟨163,1,2,0,0,[],[e4524,e133,e13628],s.decidable.fields,by decide,s.decidable.parent,IotaWitness.spine 163 [] [e4524,e133,e13628],getOfLookup rfl,⟨rfl,⟨0,s.decidable.data⟩,rfl,s.decidable.universes.symm⟩⟩

private theorem h24499 (s : Reads G) : Core.Red G.1 G.2 e13818 e133 :=
  baseFull (.red_trans e13818 e13819 e133 (h24492 s) (h24498 s) ⟨by decide, by decide⟩)

private theorem h24500 (s : Reads G) : Core.Red G.1 G.2 e13816 e133 :=
  baseFull (.red_trans e13816 e13818 e133 (h24490 s) (h24499 s) ⟨by decide, by decide⟩)

private theorem h24501 (s : Reads G) : Core.Red G.1 G.2 e13756 e133 :=
  baseFull (.red_trans e13756 e13816 e133 (h24486 s) (h24500 s) ⟨by decide, by decide⟩)

private theorem h24512 (s : Reads G) : Core.Red G.1 G.2 e13814 e13822 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) true (f := e13742) (l := e13712) (r := e13707) (major := e13756) (.inr (h24501 s)) rfl rfl rfl rfl

private theorem h24521 (s : Reads G) : Core.Red G.1 G.2 e13820 e13824 :=
  baseFull (.red_beta e4642 e4677 e13742 e13824 (by exact plugCorrect [e13742] rfl e4677 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24522 (s : Reads G) : Core.Red G.1 G.2 e13821 e13825 :=
  baseFull (.red_app e13820 e13824 e13712 (h24521 s) ⟨by decide, by decide⟩)

private theorem h24524 (s : Reads G) : Core.Red G.1 G.2 e13825 e13823 :=
  baseFull (.red_beta e13794 e13823 e13712 e13823 (by exact plugCorrect [e13712] rfl e13823 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24525 (s : Reads G) : Core.Red G.1 G.2 e13821 e13823 :=
  baseFull (.red_trans e13821 e13825 e13823 (h24522 s) (h24524 s) ⟨by decide, by decide⟩)

private theorem h24526 (s : Reads G) : Core.Red G.1 G.2 e13822 e13826 :=
  baseFull (.red_app e13821 e13823 e13707 (h24525 s) ⟨by decide, by decide⟩)

private theorem h24527 (s : Reads G) : Core.Red G.1 G.2 e13826 e13707 :=
  baseFull (.red_beta e13795 e5 e13707 e13707 (by exact plugCorrect [e13707] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24528 (s : Reads G) : Core.Red G.1 G.2 e13822 e13707 :=
  baseFull (.red_trans e13822 e13826 e13707 (h24526 s) (h24527 s) ⟨by decide, by decide⟩)

private theorem h24529 (s : Reads G) : Core.Red G.1 G.2 e13814 e13707 :=
  baseFull (.red_trans e13814 e13822 e13707 (h24512 s) (h24528 s) ⟨by decide, by decide⟩)

private theorem h24530 (s : Reads G) : Core.Red G.1 G.2 e13812 e13707 :=
  baseFull (.red_trans e13812 e13814 e13707 (h24484 s) (h24529 s) ⟨by decide, by decide⟩)

private theorem h24531 (s : Reads G) : Core.Red G.1 G.2 e13775 e13707 :=
  baseFull (.red_trans e13775 e13812 e13707 (h24478 s) (h24530 s) ⟨by decide, by decide⟩)

private theorem h24532 (s : Reads G) : Core.Red G.1 G.2 e13776 e13827 :=
  baseFull (.red_app e13775 e13707 e13760 (h24531 s) ⟨by decide, by decide⟩)

private theorem h24534 (s : Reads G) : Core.Red G.1 G.2 e13827 e13566 :=
  baseFull (.red_beta e4524 e13566 e13760 e13566 (by exact plugCorrect [e13760] rfl e13566 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24535 (s : Reads G) : Core.Red G.1 G.2 e13776 e13566 :=
  baseFull (.red_trans e13776 e13827 e13566 (h24532 s) (h24534 s) ⟨by decide, by decide⟩)

private theorem h24536 (s : Reads G) : Core.Red G.1 G.2 e13722 e13828 :=
  baseFull (.red_app e11114 e11209 e10641 (h18194 s) ⟨by decide, by decide⟩)

private theorem h24537 (s : Reads G) : Core.Red G.1 G.2 e13828 e13829 :=
  baseFull (.red_app e11209 e11211 e10641 (h18198 s) ⟨by decide, by decide⟩)

private theorem h24539 (s : Reads G) : Core.Red G.1 G.2 e13829 e13830 :=
  baseFull (.red_beta e10655 e1687 e10641 e13830 (by exact plugCorrect [e10641] rfl e1687 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24541 (s : Reads G) : Core.Red G.1 G.2 e2028 e2027 :=
  baseFull (.red_delta 178 0 0 [] e2027 e2023 e2027 rfl s.plain121 s.elim121 s.v121 s.c121 (by lv) ⟨by decide, by decide⟩)

private theorem h24542 (s : Reads G) : Core.Red G.1 G.2 e2029 e13831 :=
  baseFull (.red_app e2028 e2027 e74 (h24541 s) ⟨by decide, by decide⟩)

private theorem h24543 (s : Reads G) : Core.Red G.1 G.2 e10641 e13832 :=
  baseFull (.red_app e2029 e13831 e4522 (h24542 s) ⟨by decide, by decide⟩)

private theorem h24548 (s : Reads G) : Core.Red G.1 G.2 e13831 e13835 :=
  baseFull (.red_beta e1 e2026 e74 e13835 (by exact plugCorrect [e74] rfl e2026 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24549 (s : Reads G) : Core.Red G.1 G.2 e13832 e13836 :=
  baseFull (.red_app e13831 e13835 e4522 (h24548 s) ⟨by decide, by decide⟩)

private theorem h24552 (s : Reads G) : Core.Red G.1 G.2 e13836 e13837 :=
  baseFull (.red_beta e1 e13834 e4522 e13837 (by exact plugCorrect [e4522] rfl e13834 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24553 (s : Reads G) : Core.Red G.1 G.2 e13832 e13837 :=
  baseFull (.red_trans e13832 e13836 e13837 (h24549 s) (h24552 s) ⟨by decide, by decide⟩)

private theorem h24554 (s : Reads G) : Core.Red G.1 G.2 e13833 e13838 :=
  baseFull (.red_app e1808 e1807 e4371 (h22640 s) ⟨by decide, by decide⟩)

private theorem h24555 (s : Reads G) : Core.Red G.1 G.2 e13837 e13839 :=
  baseFull (.red_app e13833 e13838 e4522 (h24554 s) ⟨by decide, by decide⟩)

private theorem h24574 (s : Reads G) : Core.Red G.1 G.2 e13838 e13848 :=
  baseFull (.red_beta e1 e1806 e4371 e13848 (by exact plugCorrect [e4371] rfl e1806 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24575 (s : Reads G) : Core.Red G.1 G.2 e13839 e13849 :=
  baseFull (.red_app e13838 e13848 e4522 (h24574 s) ⟨by decide, by decide⟩)

private theorem h24586 (s : Reads G) : Core.Red G.1 G.2 e13849 e13855 :=
  baseFull (.red_beta e1 e13847 e4522 e13855 (by exact plugCorrect [e4522] rfl e13847 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24587 (s : Reads G) : Core.Red G.1 G.2 e13839 e13855 :=
  baseFull (.red_trans e13839 e13849 e13855 (h24575 s) (h24586 s) ⟨by decide, by decide⟩)

private theorem h24588 (s : Reads G) : Core.Red G.1 G.2 e13837 e13855 :=
  baseFull (.red_trans e13837 e13839 e13855 (h24555 s) (h24587 s) ⟨by decide, by decide⟩)

private theorem h24589 (s : Reads G) : Core.Red G.1 G.2 e13832 e13855 :=
  baseFull (.red_trans e13832 e13837 e13855 (h24553 s) (h24588 s) ⟨by decide, by decide⟩)

private theorem h24590 (s : Reads G) : Core.Red G.1 G.2 e10641 e13855 :=
  baseFull (.red_trans e10641 e13832 e13855 (h24543 s) (h24589 s) ⟨by decide, by decide⟩)

private theorem h24596 (s : Reads G) : Core.Red G.1 G.2 e13830 e13852 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 162 0 e10641 e13855 e13852 (.inr (h24590 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨163,1,2,0,0,[],[e13850,e13852,e13854],s.decidable.fields,by decide,s.decidable.parent,IotaWitness.spine 163 [] [e13850,e13852,e13854],getOfLookup rfl,⟨rfl,⟨0,s.decidable.data⟩,rfl,s.decidable.universes.symm⟩⟩

private theorem h24597 (s : Reads G) : Core.Red G.1 G.2 e13829 e13852 :=
  baseFull (.red_trans e13829 e13830 e13852 (h24539 s) (h24596 s) ⟨by decide, by decide⟩)

private theorem h24598 (s : Reads G) : Core.Red G.1 G.2 e13828 e13852 :=
  baseFull (.red_trans e13828 e13829 e13852 (h24537 s) (h24597 s) ⟨by decide, by decide⟩)

private theorem h24599 (s : Reads G) : Core.Red G.1 G.2 e4371 e1315 :=
  baseFull (.red_nat_succ_lit NaturalLiteral.oneLiteral NaturalLiteral.zeroLiteral NaturalLiteral.oneLiteral 2 0 e31 e74 e56 NaturalLiteral.boundedOne true (fun _ => h23832 s) (by intro h; first | rfl | cases h) false (fun h => nomatch h) (by intro h; first | rfl | cases h) rfl rfl (by decide) (.nat_add_snoc 0 false false .nat_add_nil (by decide)) s.literals.succ s.literals.succType ⟨1,0,_,s.literals.zero,s.literals.zeroType⟩ ⟨by decide, by decide⟩)

private theorem h24600 (s : Reads G) : Core.Red G.1 G.2 e13852 e13857 :=
  baseFull (.red_delta_nat_right 21 0 e1793 e1599 e4371 e4522 e4522 e1315 (⟨[1],by decide⟩ : Core.Primitive.Literal) true (by rw [s.class109]; decide) (by rw [s.class109]; decide) s.v109 s.c109 (by lv) true (fun _ => h24599 s) (by intro h; first | rfl | cases h) false (fun h => nomatch h) (by intro h; first | rfl | cases h) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h11526 s) ⟨by decide, by decide⟩)

private theorem h24607 (s : Reads G) : Core.Red G.1 G.2 e13856 e13861 :=
  baseFull (.red_beta e1 e1792 e4371 e13861 (by exact plugCorrect [e4371] rfl e1792 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24608 (s : Reads G) : Core.Red G.1 G.2 e13857 e13862 :=
  baseFull (.red_app e13856 e13861 e4522 (h24607 s) ⟨by decide, by decide⟩)

private theorem h24611 (s : Reads G) : Core.Red G.1 G.2 e13862 e13863 :=
  baseFull (.red_beta e1 e13860 e4522 e13863 (by exact plugCorrect [e4522] rfl e13860 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24612 (s : Reads G) : Core.Red G.1 G.2 e13857 e13863 :=
  baseFull (.red_trans e13857 e13862 e13863 (h24608 s) (h24611 s) ⟨by decide, by decide⟩)

private theorem h24613 (s : Reads G) : Core.Red G.1 G.2 e13858 e13864 :=
  baseFull (.red_app e1719 e13068 e4371 (h22689 s) ⟨by decide, by decide⟩)

private theorem h24614 (s : Reads G) : Core.Red G.1 G.2 e13859 e13865 :=
  baseFull (.red_app e13858 e13864 e1789 (h24613 s) ⟨by decide, by decide⟩)

private theorem h24615 (s : Reads G) : Core.Red G.1 G.2 e13863 e13866 :=
  baseFull (.red_app e13859 e13865 e4522 (h24614 s) ⟨by decide, by decide⟩)

private theorem h24616 (s : Reads G) : Core.Red G.1 G.2 e13864 e13867 :=
  baseFull (.red_app e13068 e13080 e4371 (h22714 s) ⟨by decide, by decide⟩)

private theorem h24623 (s : Reads G) : Core.Red G.1 G.2 e13867 e13871 :=
  baseFull (.red_beta e1 e13079 e4371 e13871 (by exact plugCorrect [e4371] rfl e13079 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24624 (s : Reads G) : Core.Red G.1 G.2 e13864 e13871 :=
  baseFull (.red_trans e13864 e13867 e13871 (h24616 s) (h24623 s) ⟨by decide, by decide⟩)

private theorem h24625 (s : Reads G) : Core.Red G.1 G.2 e13865 e13872 :=
  baseFull (.red_app e13864 e13871 e1789 (h24624 s) ⟨by decide, by decide⟩)

private theorem h24629 (s : Reads G) : Core.Red G.1 G.2 e13872 e13874 :=
  baseFull (.red_beta e13074 e13870 e1789 e13874 (by exact plugCorrect [e1789] rfl e13870 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24630 (s : Reads G) : Core.Red G.1 G.2 e13868 e13875 :=
  baseFull (.red_app e13075 e13090 e4371 (h22738 s) ⟨by decide, by decide⟩)

private theorem h24631 (s : Reads G) : Core.Red G.1 G.2 e13873 e13876 :=
  baseFull (.red_app e13868 e13875 e1789 (h24630 s) ⟨by decide, by decide⟩)

private theorem h24632 (s : Reads G) : Core.Red G.1 G.2 e13875 e13877 :=
  baseFull (.red_app e13090 e13116 e4371 (h22788 s) ⟨by decide, by decide⟩)

private theorem h24636 (s : Reads G) : Core.Red G.1 G.2 e13877 e13879 :=
  baseFull (.red_beta e1 e13115 e4371 e13879 (by exact plugCorrect [e4371] rfl e13115 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24637 (s : Reads G) : Core.Red G.1 G.2 e13875 e13879 :=
  baseFull (.red_trans e13875 e13877 e13879 (h24632 s) (h24636 s) ⟨by decide, by decide⟩)

private theorem h24638 (s : Reads G) : Core.Red G.1 G.2 e13876 e13880 :=
  baseFull (.red_app e13875 e13879 e1789 (h24637 s) ⟨by decide, by decide⟩)

private theorem h24641 (s : Reads G) : Core.Red G.1 G.2 e13880 e13881 :=
  baseFull (.red_beta e13074 e13878 e1789 e13881 (by exact plugCorrect [e1789] rfl e13878 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24642 (s : Reads G) : Core.Red G.1 G.2 e4371 e7910 :=
  baseFull (.red_trans e4371 e1315 e7910 (h24599 s) (h10056 s) ⟨by decide, by decide⟩)

private theorem h24651 (s : Reads G) : Core.Red G.1 G.2 e13881 e13885 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e13096) (z := e13124) (s := e13131) (mj := e4371) (ts := []) (x := e56) (safe := e1315) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inr (h24642 s)) (h10087 s)

private theorem h24679 (s : Reads G) : Core.Red G.1 G.2 e13882 e13897 :=
  baseFull (.red_beta e2359 e7918 e13096 e13897 (by exact plugCorrect [e13096] rfl e7918 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24680 (s : Reads G) : Core.Red G.1 G.2 e13883 e13898 :=
  baseFull (.red_app e13882 e13897 e13124 (h24679 s) ⟨by decide, by decide⟩)

private theorem h24695 (s : Reads G) : Core.Red G.1 G.2 e13898 e13903 :=
  baseFull (.red_beta e13886 e13896 e13124 e13903 (by exact plugCorrect [e13124] rfl e13896 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24696 (s : Reads G) : Core.Red G.1 G.2 e13883 e13903 :=
  baseFull (.red_trans e13883 e13898 e13903 (h24680 s) (h24695 s) ⟨by decide, by decide⟩)

private theorem h24697 (s : Reads G) : Core.Red G.1 G.2 e13884 e13904 :=
  baseFull (.red_app e13883 e13903 e13131 (h24696 s) ⟨by decide, by decide⟩)

private theorem h24708 (s : Reads G) : Core.Red G.1 G.2 e13904 e13908 :=
  baseFull (.red_beta e13890 e13902 e13131 e13908 (by exact plugCorrect [e13131] rfl e13902 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24709 (s : Reads G) : Core.Red G.1 G.2 e13884 e13908 :=
  baseFull (.red_trans e13884 e13904 e13908 (h24697 s) (h24708 s) ⟨by decide, by decide⟩)

private theorem h24710 (s : Reads G) : Core.Red G.1 G.2 e13885 e13909 :=
  baseFull (.red_app e13884 e13908 e56 (h24709 s) ⟨by decide, by decide⟩)

private theorem h24716 (s : Reads G) : Core.Red G.1 G.2 e13909 e13912 :=
  baseFull (.red_beta e1 e13907 e56 e13912 (by exact plugCorrect [e56] rfl e13907 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24738 (s : Reads G) : Core.Red G.1 G.2 e13910 e13924 :=
  baseFull (.red_beta e1 e13130 e56 e13924 (by exact plugCorrect [e56] rfl e13130 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24739 (s : Reads G) : Core.Red G.1 G.2 e13912 e13925 :=
  baseFull (.red_app e13910 e13924 e13911 (h24738 s) ⟨by decide, by decide⟩)

private theorem h24747 (s : Reads G) : Core.Red G.1 G.2 e13925 e13928 :=
  baseFull (.red_beta e13916 e13923 e13911 e13928 (by exact plugCorrect [e13911] rfl e13923 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24748 (s : Reads G) : Core.Red G.1 G.2 e13912 e13928 :=
  baseFull (.red_trans e13912 e13925 e13928 (h24739 s) (h24747 s) ⟨by decide, by decide⟩)

private theorem h24749 (s : Reads G) : Core.Red G.1 G.2 e13909 e13928 :=
  baseFull (.red_trans e13909 e13912 e13928 (h24716 s) (h24748 s) ⟨by decide, by decide⟩)

private theorem h24750 (s : Reads G) : Core.Red G.1 G.2 e13885 e13928 :=
  baseFull (.red_trans e13885 e13909 e13928 (h24710 s) (h24749 s) ⟨by decide, by decide⟩)

private theorem h24751 (s : Reads G) : Core.Red G.1 G.2 e13881 e13928 :=
  baseFull (.red_trans e13881 e13885 e13928 (h24651 s) (h24750 s) ⟨by decide, by decide⟩)

private theorem h24752 (s : Reads G) : Core.Red G.1 G.2 e13880 e13928 :=
  baseFull (.red_trans e13880 e13881 e13928 (h24641 s) (h24751 s) ⟨by decide, by decide⟩)

private theorem h24753 (s : Reads G) : Core.Red G.1 G.2 e13876 e13928 :=
  baseFull (.red_trans e13876 e13880 e13928 (h24638 s) (h24752 s) ⟨by decide, by decide⟩)

private theorem h24754 (s : Reads G) : Core.Red G.1 G.2 e13873 e13928 :=
  baseFull (.red_trans e13873 e13876 e13928 (h24631 s) (h24753 s) ⟨by decide, by decide⟩)

private theorem h24761 (s : Reads G) : Core.Red G.1 G.2 e13874 e13926 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e13873 e13928 e13926 (.inr (h24754 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e13917,e13916,e13926,e13911],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e13917,e13916,e13926,e13911],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h24762 (s : Reads G) : Core.Red G.1 G.2 e13872 e13926 :=
  baseFull (.red_trans e13872 e13874 e13926 (h24629 s) (h24761 s) ⟨by decide, by decide⟩)

private theorem h24763 (s : Reads G) : Core.Red G.1 G.2 e13865 e13926 :=
  baseFull (.red_trans e13865 e13872 e13926 (h24625 s) (h24762 s) ⟨by decide, by decide⟩)

private theorem h24764 (s : Reads G) : Core.Red G.1 G.2 e13866 e13929 :=
  baseFull (.red_app e13865 e13926 e4522 (h24763 s) ⟨by decide, by decide⟩)

private theorem h24766 (s : Reads G) : Core.Red G.1 G.2 e1789 e1788 :=
  baseFull (.red_delta 20 0 0 [] e1788 e1724 e1788 rfl s.plain110 s.elim110 s.v110 s.c110 (by lv) ⟨by decide, by decide⟩)

private theorem h24767 (s : Reads G) : Core.Red G.1 G.2 e13920 e13930 :=
  baseFull (.red_app e1789 e1788 e7910 (h24766 s) ⟨by decide, by decide⟩)

private theorem h24768 (s : Reads G) : Core.Red G.1 G.2 e13926 e13931 :=
  baseFull (.red_app e13920 e13930 e13911 (h24767 s) ⟨by decide, by decide⟩)

private theorem h24769 (s : Reads G) : Core.Red G.1 G.2 e13929 e13932 :=
  baseFull (.red_app e13926 e13931 e4522 (h24768 s) ⟨by decide, by decide⟩)

private theorem h24785 (s : Reads G) : Core.Red G.1 G.2 e13930 e13941 :=
  baseFull (.red_beta e1 e1787 e7910 e13941 (by exact plugCorrect [e7910] rfl e1787 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24786 (s : Reads G) : Core.Red G.1 G.2 e13931 e13942 :=
  baseFull (.red_app e13930 e13941 e13911 (h24785 s) ⟨by decide, by decide⟩)

private theorem h24792 (s : Reads G) : Core.Red G.1 G.2 e13942 e13944 :=
  baseFull (.red_beta e13933 e13940 e13911 e13944 (by exact plugCorrect [e13911] rfl e13940 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24793 (s : Reads G) : Core.Red G.1 G.2 e13931 e13944 :=
  baseFull (.red_trans e13931 e13942 e13944 (h24786 s) (h24792 s) ⟨by decide, by decide⟩)

private theorem h24794 (s : Reads G) : Core.Red G.1 G.2 e13932 e13945 :=
  baseFull (.red_app e13931 e13944 e4522 (h24793 s) ⟨by decide, by decide⟩)

private theorem h24805 (s : Reads G) : Core.Red G.1 G.2 e13945 e13950 :=
  baseFull (.red_beta e1 e13943 e4522 e13950 (by exact plugCorrect [e4522] rfl e13943 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24806 (s : Reads G) : Core.Red G.1 G.2 e13932 e13950 :=
  baseFull (.red_trans e13932 e13945 e13950 (h24794 s) (h24805 s) ⟨by decide, by decide⟩)

private theorem h24830 (s : Reads G) : Core.Red G.1 G.2 e1763 e13965 :=
  baseFull (.red_delta 19 1 0 [(Level.succ Level.zero)] e1762 e1741 e13965 rfl s.plain111 s.elim111 s.v111 s.c111 (by lv) ⟨by decide, by decide⟩)

private theorem h24831 (s : Reads G) : Core.Red G.1 G.2 e1768 e13966 :=
  baseFull (.red_app e1763 e13965 e1767 (h24830 s) ⟨by decide, by decide⟩)

private theorem h24832 (s : Reads G) : Core.Red G.1 G.2 e13934 e13967 :=
  baseFull (.red_app e1768 e13966 e7910 (h24831 s) ⟨by decide, by decide⟩)

private theorem h24833 (s : Reads G) : Core.Red G.1 G.2 e13946 e13968 :=
  baseFull (.red_app e13934 e13967 e4522 (h24832 s) ⟨by decide, by decide⟩)

private theorem h24834 (s : Reads G) : Core.Red G.1 G.2 e13947 e13969 :=
  baseFull (.red_app e13946 e13968 e1773 (h24833 s) ⟨by decide, by decide⟩)

private theorem h24835 (s : Reads G) : Core.Red G.1 G.2 e13948 e13970 :=
  baseFull (.red_app e13947 e13969 e1777 (h24834 s) ⟨by decide, by decide⟩)

private theorem h24836 (s : Reads G) : Core.Red G.1 G.2 e13949 e13971 :=
  baseFull (.red_app e13948 e13970 e1783 (h24835 s) ⟨by decide, by decide⟩)

private theorem h24837 (s : Reads G) : Core.Red G.1 G.2 e13950 e13972 :=
  baseFull (.red_app e13949 e13971 e13911 (h24836 s) ⟨by decide, by decide⟩)

private theorem h24896 (s : Reads G) : Core.Red G.1 G.2 e13966 e14001 :=
  baseFull (.red_beta e7987 e13964 e1767 e14001 (by exact plugCorrect [e1767] rfl e13964 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24897 (s : Reads G) : Core.Red G.1 G.2 e13967 e14002 :=
  baseFull (.red_app e13966 e14001 e7910 (h24896 s) ⟨by decide, by decide⟩)

private theorem h24913 (s : Reads G) : Core.Red G.1 G.2 e14002 e14009 :=
  baseFull (.red_beta e1 e14000 e7910 e14009 (by exact plugCorrect [e7910] rfl e14000 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24914 (s : Reads G) : Core.Red G.1 G.2 e13967 e14009 :=
  baseFull (.red_trans e13967 e14002 e14009 (h24897 s) (h24913 s) ⟨by decide, by decide⟩)

private theorem h24915 (s : Reads G) : Core.Red G.1 G.2 e13968 e14010 :=
  baseFull (.red_app e13967 e14009 e4522 (h24914 s) ⟨by decide, by decide⟩)

private theorem h24939 (s : Reads G) : Core.Red G.1 G.2 e14010 e14024 :=
  baseFull (.red_beta e1 e14008 e4522 e14024 (by exact plugCorrect [e4522] rfl e14008 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24940 (s : Reads G) : Core.Red G.1 G.2 e13968 e14024 :=
  baseFull (.red_trans e13968 e14010 e14024 (h24915 s) (h24939 s) ⟨by decide, by decide⟩)

private theorem h24941 (s : Reads G) : Core.Red G.1 G.2 e13969 e14025 :=
  baseFull (.red_app e13968 e14024 e1773 (h24940 s) ⟨by decide, by decide⟩)

private theorem h24954 (s : Reads G) : Core.Red G.1 G.2 e14025 e14030 :=
  baseFull (.red_beta e13975 e14023 e1773 e14030 (by exact plugCorrect [e1773] rfl e14023 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24955 (s : Reads G) : Core.Red G.1 G.2 e13969 e14030 :=
  baseFull (.red_trans e13969 e14025 e14030 (h24941 s) (h24954 s) ⟨by decide, by decide⟩)

private theorem h24956 (s : Reads G) : Core.Red G.1 G.2 e13970 e14031 :=
  baseFull (.red_app e13969 e14030 e1777 (h24955 s) ⟨by decide, by decide⟩)

private theorem h24971 (s : Reads G) : Core.Red G.1 G.2 e14031 e14037 :=
  baseFull (.red_beta e13978 e14029 e1777 e14037 (by exact plugCorrect [e1777] rfl e14029 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24972 (s : Reads G) : Core.Red G.1 G.2 e13970 e14037 :=
  baseFull (.red_trans e13970 e14031 e14037 (h24956 s) (h24971 s) ⟨by decide, by decide⟩)

private theorem h24973 (s : Reads G) : Core.Red G.1 G.2 e13971 e14038 :=
  baseFull (.red_app e13970 e14037 e1783 (h24972 s) ⟨by decide, by decide⟩)

private theorem h24988 (s : Reads G) : Core.Red G.1 G.2 e14038 e14044 :=
  baseFull (.red_beta e13982 e14036 e1783 e14044 (by exact plugCorrect [e1783] rfl e14036 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24989 (s : Reads G) : Core.Red G.1 G.2 e13971 e14044 :=
  baseFull (.red_trans e13971 e14038 e14044 (h24973 s) (h24988 s) ⟨by decide, by decide⟩)

private theorem h24990 (s : Reads G) : Core.Red G.1 G.2 e13972 e14045 :=
  baseFull (.red_app e13971 e14044 e13911 (h24989 s) ⟨by decide, by decide⟩)

private theorem h24991 (s : Reads G) : Core.Red G.1 G.2 e14013 e14046 :=
  baseFull (.red_app e7988 e8059 e14012 (h10384 s) ⟨by decide, by decide⟩)

private theorem h24992 (s : Reads G) : Core.Red G.1 G.2 e14014 e14047 :=
  baseFull (.red_app e14013 e14046 e7910 (h24991 s) ⟨by decide, by decide⟩)

private theorem h24993 (s : Reads G) : Core.Red G.1 G.2 e14027 e14048 :=
  baseFull (.red_app e14014 e14047 e14026 (h24992 s) ⟨by decide, by decide⟩)

private theorem h24994 (s : Reads G) : Core.Red G.1 G.2 e14044 e14049 :=
  baseFull (.red_app e14027 e14048 e14043 (h24993 s) ⟨by decide, by decide⟩)

private theorem h24995 (s : Reads G) : Core.Red G.1 G.2 e14045 e14050 :=
  baseFull (.red_app e14044 e14049 e13911 (h24994 s) ⟨by decide, by decide⟩)

private theorem h25023 (s : Reads G) : Core.Red G.1 G.2 e14046 e14063 :=
  baseFull (.red_beta e2359 e8058 e14012 e14063 (by exact plugCorrect [e14012] rfl e8058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25024 (s : Reads G) : Core.Red G.1 G.2 e14047 e14064 :=
  baseFull (.red_app e14046 e14063 e7910 (h25023 s) ⟨by decide, by decide⟩)

private theorem h25031 (s : Reads G) : Core.Red G.1 G.2 e14064 e14067 :=
  baseFull (.red_beta e1 e14062 e7910 e14067 (by exact plugCorrect [e7910] rfl e14062 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25032 (s : Reads G) : Core.Red G.1 G.2 e14047 e14067 :=
  baseFull (.red_trans e14047 e14064 e14067 (h25024 s) (h25031 s) ⟨by decide, by decide⟩)

private theorem h25033 (s : Reads G) : Core.Red G.1 G.2 e14048 e14068 :=
  baseFull (.red_app e14047 e14067 e14026 (h25032 s) ⟨by decide, by decide⟩)

private theorem h25044 (s : Reads G) : Core.Red G.1 G.2 e14068 e14072 :=
  baseFull (.red_beta e14051 e14066 e14026 e14072 (by exact plugCorrect [e14026] rfl e14066 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25045 (s : Reads G) : Core.Red G.1 G.2 e14048 e14072 :=
  baseFull (.red_trans e14048 e14068 e14072 (h25033 s) (h25044 s) ⟨by decide, by decide⟩)

private theorem h25046 (s : Reads G) : Core.Red G.1 G.2 e14049 e14073 :=
  baseFull (.red_app e14048 e14072 e14043 (h25045 s) ⟨by decide, by decide⟩)

private theorem h25059 (s : Reads G) : Core.Red G.1 G.2 e14073 e14078 :=
  baseFull (.red_beta e14053 e14071 e14043 e14078 (by exact plugCorrect [e14043] rfl e14071 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25072 (s : Reads G) : Core.Red G.1 G.2 e14078 e14082 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e14012) (z := e14026) (s := e14076) (mj := e7910) (ts := []) (x := e56) (safe := e1315) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h10087 s)

private theorem h25093 (s : Reads G) : Core.Red G.1 G.2 e14079 e14092 :=
  baseFull (.red_beta e2359 e7918 e14012 e14092 (by exact plugCorrect [e14012] rfl e7918 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25094 (s : Reads G) : Core.Red G.1 G.2 e14080 e14093 :=
  baseFull (.red_app e14079 e14092 e14026 (h25093 s) ⟨by decide, by decide⟩)

private theorem h25108 (s : Reads G) : Core.Red G.1 G.2 e14093 e14098 :=
  baseFull (.red_beta e14051 e14091 e14026 e14098 (by exact plugCorrect [e14026] rfl e14091 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25109 (s : Reads G) : Core.Red G.1 G.2 e14080 e14098 :=
  baseFull (.red_trans e14080 e14093 e14098 (h25094 s) (h25108 s) ⟨by decide, by decide⟩)

private theorem h25110 (s : Reads G) : Core.Red G.1 G.2 e14081 e14099 :=
  baseFull (.red_app e14080 e14098 e14076 (h25109 s) ⟨by decide, by decide⟩)

private theorem h25121 (s : Reads G) : Core.Red G.1 G.2 e14099 e14103 :=
  baseFull (.red_beta e14085 e14097 e14076 e14103 (by exact plugCorrect [e14076] rfl e14097 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25122 (s : Reads G) : Core.Red G.1 G.2 e14081 e14103 :=
  baseFull (.red_trans e14081 e14099 e14103 (h25110 s) (h25121 s) ⟨by decide, by decide⟩)

private theorem h25123 (s : Reads G) : Core.Red G.1 G.2 e14082 e14104 :=
  baseFull (.red_app e14081 e14103 e56 (h25122 s) ⟨by decide, by decide⟩)

private theorem h25129 (s : Reads G) : Core.Red G.1 G.2 e14104 e14107 :=
  baseFull (.red_beta e1 e14102 e56 e14107 (by exact plugCorrect [e56] rfl e14102 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25135 (s : Reads G) : Core.Red G.1 G.2 e14105 e14110 :=
  baseFull (.red_beta e1 e14075 e56 e14110 (by exact plugCorrect [e56] rfl e14075 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25136 (s : Reads G) : Core.Red G.1 G.2 e14107 e14111 :=
  baseFull (.red_app e14105 e14110 e14106 (h25135 s) ⟨by decide, by decide⟩)

private theorem h25138 (s : Reads G) : Core.Red G.1 G.2 e14111 e14109 :=
  baseFull (.red_beta e14108 e14109 e14106 e14109 (by exact plugCorrect [e14106] rfl e14109 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25156 (s : Reads G) : Core.Red G.1 G.2 e14109 e14122 :=
  baseFull (.red_beta e1 e14042 e56 e14122 (by exact plugCorrect [e56] rfl e14042 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25157 (s : Reads G) : Core.Red G.1 G.2 e14111 e14122 :=
  baseFull (.red_trans e14111 e14109 e14122 (h25138 s) (h25156 s) ⟨by decide, by decide⟩)

private theorem h25158 (s : Reads G) : Core.Red G.1 G.2 e14107 e14122 :=
  baseFull (.red_trans e14107 e14111 e14122 (h25136 s) (h25157 s) ⟨by decide, by decide⟩)

private theorem h25159 (s : Reads G) : Core.Red G.1 G.2 e14104 e14122 :=
  baseFull (.red_trans e14104 e14107 e14122 (h25129 s) (h25158 s) ⟨by decide, by decide⟩)

private theorem h25160 (s : Reads G) : Core.Red G.1 G.2 e14082 e14122 :=
  baseFull (.red_trans e14082 e14104 e14122 (h25123 s) (h25159 s) ⟨by decide, by decide⟩)

private theorem h25161 (s : Reads G) : Core.Red G.1 G.2 e14078 e14122 :=
  baseFull (.red_trans e14078 e14082 e14122 (h25072 s) (h25160 s) ⟨by decide, by decide⟩)

private theorem h25162 (s : Reads G) : Core.Red G.1 G.2 e14073 e14122 :=
  baseFull (.red_trans e14073 e14078 e14122 (h25059 s) (h25161 s) ⟨by decide, by decide⟩)

private theorem h25163 (s : Reads G) : Core.Red G.1 G.2 e14049 e14122 :=
  baseFull (.red_trans e14049 e14073 e14122 (h25046 s) (h25162 s) ⟨by decide, by decide⟩)

private theorem h25164 (s : Reads G) : Core.Red G.1 G.2 e14050 e14123 :=
  baseFull (.red_app e14049 e14122 e13911 (h25163 s) ⟨by decide, by decide⟩)

private theorem h25165 (s : Reads G) : Core.Red G.1 G.2 e14115 e14124 :=
  baseFull (.red_app e7988 e8059 e14114 (h10384 s) ⟨by decide, by decide⟩)

private theorem h25166 (s : Reads G) : Core.Red G.1 G.2 e14116 e14125 :=
  baseFull (.red_app e14115 e14124 e4522 (h25165 s) ⟨by decide, by decide⟩)

private theorem h25167 (s : Reads G) : Core.Red G.1 G.2 e14118 e14126 :=
  baseFull (.red_app e14116 e14125 e14117 (h25166 s) ⟨by decide, by decide⟩)

private theorem h25168 (s : Reads G) : Core.Red G.1 G.2 e14122 e14127 :=
  baseFull (.red_app e14118 e14126 e14121 (h25167 s) ⟨by decide, by decide⟩)

private theorem h25169 (s : Reads G) : Core.Red G.1 G.2 e14123 e14128 :=
  baseFull (.red_app e14122 e14127 e13911 (h25168 s) ⟨by decide, by decide⟩)

private theorem h25197 (s : Reads G) : Core.Red G.1 G.2 e14124 e14141 :=
  baseFull (.red_beta e2359 e8058 e14114 e14141 (by exact plugCorrect [e14114] rfl e8058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25198 (s : Reads G) : Core.Red G.1 G.2 e14125 e14142 :=
  baseFull (.red_app e14124 e14141 e4522 (h25197 s) ⟨by decide, by decide⟩)

private theorem h25205 (s : Reads G) : Core.Red G.1 G.2 e14142 e14145 :=
  baseFull (.red_beta e1 e14140 e4522 e14145 (by exact plugCorrect [e4522] rfl e14140 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25206 (s : Reads G) : Core.Red G.1 G.2 e14125 e14145 :=
  baseFull (.red_trans e14125 e14142 e14145 (h25198 s) (h25205 s) ⟨by decide, by decide⟩)

private theorem h25207 (s : Reads G) : Core.Red G.1 G.2 e14126 e14146 :=
  baseFull (.red_app e14125 e14145 e14117 (h25206 s) ⟨by decide, by decide⟩)

private theorem h25218 (s : Reads G) : Core.Red G.1 G.2 e14146 e14150 :=
  baseFull (.red_beta e14129 e14144 e14117 e14150 (by exact plugCorrect [e14117] rfl e14144 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25219 (s : Reads G) : Core.Red G.1 G.2 e14126 e14150 :=
  baseFull (.red_trans e14126 e14146 e14150 (h25207 s) (h25218 s) ⟨by decide, by decide⟩)

private theorem h25220 (s : Reads G) : Core.Red G.1 G.2 e14127 e14151 :=
  baseFull (.red_app e14126 e14150 e14121 (h25219 s) ⟨by decide, by decide⟩)

private theorem h25233 (s : Reads G) : Core.Red G.1 G.2 e14151 e14156 :=
  baseFull (.red_beta e14131 e14149 e14121 e14156 (by exact plugCorrect [e14121] rfl e14149 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25234 (s : Reads G) : Core.Red G.1 G.2 e14127 e14156 :=
  baseFull (.red_trans e14127 e14151 e14156 (h25220 s) (h25233 s) ⟨by decide, by decide⟩)

private theorem h25235 (s : Reads G) : Core.Red G.1 G.2 e14128 e14157 :=
  baseFull (.red_app e14127 e14156 e13911 (h25234 s) ⟨by decide, by decide⟩)

private theorem h25236 (s : Reads G) : Core.Red G.1 G.2 e14123 e14157 :=
  baseFull (.red_trans e14123 e14128 e14157 (h25169 s) (h25235 s) ⟨by decide, by decide⟩)

private theorem h25237 (s : Reads G) : Core.Red G.1 G.2 e14050 e14157 :=
  baseFull (.red_trans e14050 e14123 e14157 (h25164 s) (h25236 s) ⟨by decide, by decide⟩)

private theorem h25238 (s : Reads G) : Core.Red G.1 G.2 e14045 e14157 :=
  baseFull (.red_trans e14045 e14050 e14157 (h24995 s) (h25237 s) ⟨by decide, by decide⟩)

private theorem h25239 (s : Reads G) : Core.Red G.1 G.2 e13972 e14157 :=
  baseFull (.red_trans e13972 e14045 e14157 (h24990 s) (h25238 s) ⟨by decide, by decide⟩)

private theorem h25240 (s : Reads G) : Core.Red G.1 G.2 e13950 e14157 :=
  baseFull (.red_trans e13950 e13972 e14157 (h24837 s) (h25239 s) ⟨by decide, by decide⟩)

private theorem h25241 (s : Reads G) : Core.Red G.1 G.2 e13932 e14157 :=
  baseFull (.red_trans e13932 e13950 e14157 (h24806 s) (h25240 s) ⟨by decide, by decide⟩)

private theorem h25242 (s : Reads G) : Core.Red G.1 G.2 e13929 e14157 :=
  baseFull (.red_trans e13929 e13932 e14157 (h24769 s) (h25241 s) ⟨by decide, by decide⟩)

private theorem h25243 (s : Reads G) : Core.Red G.1 G.2 e13866 e14157 :=
  baseFull (.red_trans e13866 e13929 e14157 (h24764 s) (h25242 s) ⟨by decide, by decide⟩)

private theorem h25244 (s : Reads G) : Core.Red G.1 G.2 e13863 e14157 :=
  baseFull (.red_trans e13863 e13866 e14157 (h24615 s) (h25243 s) ⟨by decide, by decide⟩)

private theorem h25245 (s : Reads G) : Core.Red G.1 G.2 e13857 e14157 :=
  baseFull (.red_trans e13857 e13863 e14157 (h24612 s) (h25244 s) ⟨by decide, by decide⟩)

private theorem h25246 (s : Reads G) : Core.Red G.1 G.2 e13852 e14157 :=
  baseFull (.red_trans e13852 e13857 e14157 (h24600 s) (h25245 s) ⟨by decide, by decide⟩)

private theorem h25247 (s : Reads G) : Core.Red G.1 G.2 e13828 e14157 :=
  baseFull (.red_trans e13828 e13852 e14157 (h24598 s) (h25246 s) ⟨by decide, by decide⟩)

private theorem h25248 (s : Reads G) : Core.Red G.1 G.2 e13722 e14157 :=
  baseFull (.red_trans e13722 e13828 e14157 (h24536 s) (h25247 s) ⟨by decide, by decide⟩)

private theorem h25257 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e14157 true :=
  Recursive.deriveFull (.guard ⟨.many,.stuck_rec e14157 e4522 e4522 e1 3 0 0 0 2 1 ⟨by decide,[(Level.succ Level.zero)],[e14114,e14117,e14154,e4522,e13911],[e14114,e14117,e14154],[],[e13911],0,(Spine.spine_app _ e13911 _ [e14114,e14117,e14154,e4522] (Spine.spine_app _ e4522 _ [e14114,e14117,e14154] (Spine.spine_app _ e14154 _ [e14114,e14117] (Spine.spine_app _ e14117 _ [e14114] (Spine.spine_app _ e14114 _ [] (Spine.spine_head e7825 (fun _ _ h => nomatch h))))))),s.recKind53,s.recPrivate53,s.recData53,rfl,(.inl rfl)⟩ (h11526 s) ⟨e1,[],[],(h22823 s),(.inl rfl),(Spine.spine_head e1 (fun _ _ h => nomatch h)),s.isInd1,s.indPrivate1,s.indData1⟩ (by decide)⟩)

private theorem h25260 (s : Reads G) : Core.Infer G.1 G.2 e11114 e14158 :=
  baseFull (.infer_app e1690 e8782 e1686 e9 e1685 e14158 (h22835 s) (.inl rfl) (by exact plugCorrect [e8782] rfl e1685 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25262 (s : Reads G) : Core.Infer G.1 G.2 e13722 e122 :=
  baseFull (.infer_app e11114 e10641 e14158 e10655 e122 e122 (h25260 s) (.inl rfl) (by exact plugCorrect [e10641] rfl e122 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25270 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e13793 true :=
  Recursive.deriveFull (.guard ⟨.many,.stuck_rec e13793 e14157 e13722 e122 18 15 0 0 2 0 ⟨by decide,[(Level.succ Level.zero)],[e11112,e13665,e13663,e13722,e13726],[e11112,e13665,e13663],[],[e13726],0,(Spine.spine_app _ e13726 _ [e11112,e13665,e13663,e13722] (Spine.spine_app _ e13722 _ [e11112,e13665,e13663] (Spine.spine_app _ e13663 _ [e11112,e13665] (Spine.spine_app _ e13665 _ [e11112] (Spine.spine_app _ e11112 _ [] (Spine.spine_head e1592 (fun _ _ h => nomatch h))))))),s.recKind27,s.recPrivate27,s.recData27,rfl,(.inr (h25248 s))⟩ (h25257 s) ⟨e122,[],[],(h25262 s),(.inl rfl),(Spine.spine_head e122 (fun _ _ h => nomatch h)),s.isInd21,s.indPrivate21,s.indData21⟩ (by decide)⟩)

private theorem h25271 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e13793 2 :=
  baseFull (.normal_stuck e13793 2 true (.inr rfl) (h25270 s))

private theorem h25272 (s : Reads G) : Core.DefEq G.1 G.2 e13780 e13793 true :=
  baseFull (.defeq_red_ev e13780 e13793 e13793 e13793 e13793 e13793 e13793 e13793 Level.zero true true false false (h24433 s) (fun h => nomatch h) (by intro h; first | rfl | cases h) (by decide) (by intro h; first | rfl | contradiction) (.inl rfl) (.inr ⟨rfl,by simp [primitiveClass,s.class109, s.class27, s.class6, s.class8, s.class7, s.class28, s.class135, s.class132,positiveLiteral,Expr.fvb]⟩) (fun _ => h25271 s) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (by intro h; first | rfl | cases h) (.inl rfl) (by intro h; first | rfl | cases h) (by intro h; first | rfl | cases h) ⟨by decide,by decide,.inr rfl⟩)

private theorem h25273 (s : Reads G) : Core.DefEq G.1 G.2 e13737 e13793 true :=
  baseFull (.defeq_red e13737 e13780 e13793 true true true (h24401 s) (fun _ => h25272 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25274 (s : Reads G) : Core.DefEq G.1 G.2 e13720 e13793 true :=
  baseFull (.defeq_red e13720 e13737 e13793 true true true (h24321 s) (fun _ => h25273 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25275 (s : Reads G) : Core.DefEq G.1 G.2 e13666 e13793 true :=
  baseFull (.defeq_red e13666 e13720 e13793 true true true (h24281 s) (fun _ => h25274 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25276 (s : Reads G) : Core.DefEq G.1 G.2 e13649 e13793 true :=
  baseFull (.defeq_red e13649 e13666 e13793 true true true (h24188 s) (fun _ => h25275 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25277 (s : Reads G) : Core.DefEq G.1 G.2 e13566 e13793 true :=
  baseFull (.defeq_red e13566 e13649 e13793 true true true (h24160 s) (fun _ => h25276 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25278 (s : Reads G) : Core.DefEq G.1 G.2 e13776 e13793 true :=
  baseFull (.defeq_red e13776 e13566 e13793 true true true (h24535 s) (fun _ => h25277 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25279 (s : Reads G) : Core.DefEq G.1 G.2 e13793 e13776 true :=
  baseFull (.defeq_symm e13793 e13776 true true (h25278 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25280 (s : Reads G) : Core.DefEq G.1 G.2 e13780 e13776 true :=
  baseFull (.defeq_red e13780 e13793 e13776 true true true (h24433 s) (fun _ => h25279 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25281 (s : Reads G) : Core.DefEq G.1 G.2 e13737 e13776 true :=
  baseFull (.defeq_red e13737 e13780 e13776 true true true (h24401 s) (fun _ => h25280 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25282 (s : Reads G) : Core.DefEq G.1 G.2 e13776 e13737 true :=
  baseFull (.defeq_symm e13776 e13737 true true (h25281 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25283 (s : Reads G) : Core.DefEq G.1 G.2 e13771 e13737 true :=
  baseFull (.defeq_red e13771 e13776 e13737 true true true (h24397 s) (fun _ => h25282 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25284 (s : Reads G) : Core.DefEq G.1 G.2 e13717 e13737 true :=
  baseFull (.defeq_red e13717 e13771 e13737 true true true (h24392 s) (fun _ => h25283 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25285 (s : Reads G) : Core.DefEq G.1 G.2 e13737 e13717 true :=
  baseFull (.defeq_symm e13737 e13717 true true (h25284 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25286 (s : Reads G) : Core.DefEq G.1 G.2 e13720 e13717 true :=
  baseFull (.defeq_red e13720 e13737 e13717 true true true (h24321 s) (fun _ => h25285 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25287 (s : Reads G) : Core.DefEq G.1 G.2 e13666 e13717 true :=
  baseFull (.defeq_red e13666 e13720 e13717 true true true (h24281 s) (fun _ => h25286 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25288 (s : Reads G) : Core.DefEq G.1 G.2 e13717 e13666 true :=
  baseFull (.defeq_symm e13717 e13666 true true (h25287 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25289 (s : Reads G) : Core.DefEq G.1 G.2 e13713 e13666 true :=
  baseFull (.defeq_red e13713 e13717 e13666 true true true (h24278 s) (fun _ => h25288 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25290 (s : Reads G) : Core.DefEq G.1 G.2 e13681 e13666 true :=
  baseFull (.defeq_red e13681 e13713 e13666 true true true (h24274 s) (fun _ => h25289 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25291 (s : Reads G) : Core.DefEq G.1 G.2 e13633 e13666 true :=
  baseFull (.defeq_red e13633 e13681 e13666 true true true (h24207 s) (fun _ => h25290 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25292 (s : Reads G) : Core.DefEq G.1 G.2 e13666 e13633 true :=
  baseFull (.defeq_symm e13666 e13633 true true (h25291 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25293 (s : Reads G) : Core.DefEq G.1 G.2 e13649 e13633 true :=
  baseFull (.defeq_red e13649 e13666 e13633 true true true (h24188 s) (fun _ => h25292 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25294 (s : Reads G) : Core.DefEq G.1 G.2 e13566 e13633 true :=
  baseFull (.defeq_red e13566 e13649 e13633 true true true (h24160 s) (fun _ => h25293 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25299 (s : Reads G) : Core.DefEq G.1 G.2 e13646 e13644 true :=
  baseFull (.defeq_app e38 e13566 e38 e13633 true true (fun h => (h rfl).elim) (fun _ => h25294 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e13566]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e13633]) s.elim6 s.plain6) ⟨by decide,by decide,.inr rfl⟩)

private theorem h25304 (s : Reads G) : Core.DefEq G.1 G.2 e13647 e13645 true :=
  baseFull (.defeq_app e13646 e4522 e13644 e4522 true true (fun _ => h25299 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e13566,e4522]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e13633,e4522]) s.elim6 s.plain6) ⟨by decide,by decide,.inr rfl⟩)

private theorem h25305 (s : Reads G) : Core.DefEq G.1 G.2 e13641 e13645 true :=
  baseFull (.defeq_red e13641 e13647 e13645 true true true (h24158 s) (fun _ => h25304 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25306 (s : Reads G) : Core.DefEq G.1 G.2 e13645 e13641 true :=
  baseFull (.defeq_symm e13645 e13641 true true (h25305 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25307 (s : Reads G) : Core.DefEq G.1 G.2 e13643 e13641 true :=
  baseFull (.defeq_red e13643 e13645 e13641 true true true (h24156 s) (fun _ => h25306 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25308 (s : Reads G) : Core.DefEq G.1 G.2 e13637 e13641 true :=
  baseFull (.defeq_red e13637 e13643 e13641 true true true (h24154 s) (fun _ => h25307 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25309 (s : Reads G) : Core.DefEq G.1 G.2 e13641 e13637 true :=
  baseFull (.defeq_symm e13641 e13637 true true (h25308 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25310 (s : Reads G) : Core.DefEq G.1 G.2 e13639 e13637 true :=
  baseFull (.defeq_red e13639 e13641 e13637 true true true (h24152 s) (fun _ => h25309 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25311 (s : Reads G) : Core.DefEq G.1 G.2 e13625 e13637 true :=
  baseFull (.defeq_red e13625 e13639 e13637 true true true (h24150 s) (fun _ => h25310 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25312 (s : Reads G) : Core.DefEq G.1 G.2 e13637 e13625 true :=
  baseFull (.defeq_symm e13637 e13625 true true (h25311 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25313 (s : Reads G) : Core.DefEq G.1 G.2 e13635 e13625 true :=
  baseFull (.defeq_red e13635 e13637 e13625 true true true (h24148 s) (fun _ => h25312 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25314 (s : Reads G) : Core.DefEq G.1 G.2 e13630 e13625 true :=
  baseFull (.defeq_red e13630 e13635 e13625 true true true (h24146 s) (fun _ => h25313 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25315 (s : Reads G) : Core.DefEq G.1 G.2 e13625 e13630 true :=
  baseFull (.defeq_symm e13625 e13630 true true (h25314 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25316 (s : Reads G) : Core.DefEq G.1 G.2 e13627 e13610 true :=
  baseFull (.defeq_pi e4524 e4524 e13625 e13609 e13625 e13630 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e13628] rfl e13625 0 (by decide)) (by exact plugCorrect [e13628] rfl e13609 0 (by decide)) (fun _ => h25315 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h25318 (s : Reads G) : Core.Check G.1 G.2 e13597 e13618 :=
  baseFull (.check_app e13579 e13596 e13619 e13610 e13618 e13627 e13618 (h24106 s) (.inl rfl) (h24126 s) (fun _ => h25316 s) (by exact plugCorrect [e13596] rfl e13618 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25333 (s : Reads G) : Core.Check G.1 G.2 e13584 e14166 :=
  baseFull (.check_app e2000 e4524 e1482 e9 e1481 e9 e14166 (h14827 s) (.inl rfl) (h662 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4524] rfl e1481 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25334 (s : Reads G) : Core.Check G.1 G.2 e14159 e4532 :=
  baseFull (.check_fvar 2 e4532 ⟨by decide, by decide⟩)

private theorem h25336 (s : Reads G) : Core.Check G.1 G.2 e14160 e4525 :=
  baseFull (.check_app e13584 e14159 e14166 e4532 e4525 e4532 e4525 (h25333 s) (.inl rfl) (h25334 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14159] rfl e4525 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25338 (s : Reads G) : Core.Check G.1 G.2 e14161 e1179 :=
  baseFull (.check_app e13563 e14160 e13603 e4525 e1179 e4525 e1179 (h24037 s) (.inl rfl) (h25336 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14160] rfl e1179 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25339 (s : Reads G) : Core.Check G.1 G.2 e14162 e31 :=
  baseFull (.check_app e14161 e13566 e1179 e1 e31 e1 e31 (h25338 s) (.inl rfl) (h24047 s) (fun h => (h rfl).elim) (by exact plugCorrect [e13566] rfl e31 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25340 (s : Reads G) : Core.Check G.1 G.2 e14163 e1 :=
  baseFull (.check_app e14162 e4353 e31 e1 e1 e1 e1 (h25339 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25353 (s : Reads G) : Core.Check G.1 G.2 e14164 e14171 :=
  baseFull (.check_app e8899 e14163 e9850 e1 e9849 e1 e14171 (h14825 s) (.inl rfl) (h25340 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14163] rfl e9849 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25354 (s : Reads G) : Core.Red G.1 G.2 e14167 e14172 :=
  baseFull (.red_app e4523 e4566 e14163 (h724 s) ⟨by decide, by decide⟩)

private theorem h25355 (s : Reads G) : Core.Red G.1 G.2 e14172 e14173 :=
  baseFull (.red_app e4566 e4579 e14163 (h752 s) ⟨by decide, by decide⟩)

private theorem h25356 (s : Reads G) : Core.Red G.1 G.2 e14173 e14174 :=
  baseFull (.red_app e4579 e4581 e14163 (h754 s) ⟨by decide, by decide⟩)

private theorem h25357 (s : Reads G) : Core.Red G.1 G.2 e14161 e14175 :=
  baseFull (.red_app e13563 e13678 e14160 (h24204 s) ⟨by decide, by decide⟩)

private theorem h25358 (s : Reads G) : Core.Red G.1 G.2 e14162 e14176 :=
  baseFull (.red_app e14161 e14175 e13566 (h25357 s) ⟨by decide, by decide⟩)

private theorem h25359 (s : Reads G) : Core.Red G.1 G.2 e14163 e14177 :=
  baseFull (.red_app e14162 e14176 e4353 (h25358 s) ⟨by decide, by decide⟩)

private theorem h25360 (s : Reads G) : Core.Red G.1 G.2 e14175 e14178 :=
  baseFull (.red_app e13678 e13699 e14160 (h24240 s) ⟨by decide, by decide⟩)

private theorem h25373 (s : Reads G) : Core.Red G.1 G.2 e14178 e14183 :=
  baseFull (.red_beta e4525 e13698 e14160 e14183 (by exact plugCorrect [e14160] rfl e13698 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25374 (s : Reads G) : Core.Red G.1 G.2 e14175 e14183 :=
  baseFull (.red_trans e14175 e14178 e14183 (h25360 s) (h25373 s) ⟨by decide, by decide⟩)

private theorem h25375 (s : Reads G) : Core.Red G.1 G.2 e14176 e14184 :=
  baseFull (.red_app e14175 e14183 e13566 (h25374 s) ⟨by decide, by decide⟩)

private theorem h25380 (s : Reads G) : Core.Red G.1 G.2 e14184 e14187 :=
  baseFull (.red_beta e1 e14182 e13566 e14187 (by exact plugCorrect [e13566] rfl e14182 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25381 (s : Reads G) : Core.Red G.1 G.2 e14176 e14187 :=
  baseFull (.red_trans e14176 e14184 e14187 (h25375 s) (h25380 s) ⟨by decide, by decide⟩)

private theorem h25382 (s : Reads G) : Core.Red G.1 G.2 e14177 e14188 :=
  baseFull (.red_app e14176 e14187 e4353 (h25381 s) ⟨by decide, by decide⟩)

private theorem h25385 (s : Reads G) : Core.Red G.1 G.2 e14188 e14189 :=
  baseFull (.red_beta e1 e14186 e4353 e14189 (by exact plugCorrect [e4353] rfl e14186 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25386 (s : Reads G) : Core.Red G.1 G.2 e14177 e14189 :=
  baseFull (.red_trans e14177 e14188 e14189 (h25382 s) (h25385 s) ⟨by decide, by decide⟩)

private theorem h25387 (s : Reads G) : Core.Red G.1 G.2 e14179 e14190 :=
  baseFull (.red_app e13691 e13714 e14160 (h24275 s) ⟨by decide, by decide⟩)

private theorem h25388 (s : Reads G) : Core.Red G.1 G.2 e14185 e14191 :=
  baseFull (.red_app e14179 e14190 e13707 (h25387 s) ⟨by decide, by decide⟩)

private theorem h25389 (s : Reads G) : Core.Red G.1 G.2 e14189 e14192 :=
  baseFull (.red_app e14185 e14191 e13712 (h25388 s) ⟨by decide, by decide⟩)

private theorem h25390 (s : Reads G) : Core.Red G.1 G.2 e14190 e14193 :=
  baseFull (.red_app e13714 e13754 e14160 (h24352 s) ⟨by decide, by decide⟩)

private theorem h25406 (s : Reads G) : Core.Red G.1 G.2 e14193 e14201 :=
  baseFull (.red_beta e4525 e13753 e14160 e14201 (by exact plugCorrect [e14160] rfl e13753 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25407 (s : Reads G) : Core.Red G.1 G.2 e14190 e14201 :=
  baseFull (.red_trans e14190 e14193 e14201 (h25390 s) (h25406 s) ⟨by decide, by decide⟩)

private theorem h25408 (s : Reads G) : Core.Red G.1 G.2 e14191 e14202 :=
  baseFull (.red_app e14190 e14201 e13707 (h25407 s) ⟨by decide, by decide⟩)

private theorem h25414 (s : Reads G) : Core.Red G.1 G.2 e14202 e14205 :=
  baseFull (.red_beta e13739 e14200 e13707 e14205 (by exact plugCorrect [e13707] rfl e14200 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25415 (s : Reads G) : Core.Red G.1 G.2 e14191 e14205 :=
  baseFull (.red_trans e14191 e14202 e14205 (h25408 s) (h25414 s) ⟨by decide, by decide⟩)

private theorem h25416 (s : Reads G) : Core.Red G.1 G.2 e14192 e14206 :=
  baseFull (.red_app e14191 e14205 e13712 (h25415 s) ⟨by decide, by decide⟩)

private theorem h25422 (s : Reads G) : Core.Red G.1 G.2 e14206 e14209 :=
  baseFull (.red_beta e13740 e14204 e13712 e14209 (by exact plugCorrect [e13712] rfl e14204 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25423 (s : Reads G) : Core.Red G.1 G.2 e14192 e14209 :=
  baseFull (.red_trans e14192 e14206 e14209 (h25416 s) (h25422 s) ⟨by decide, by decide⟩)

private theorem h25424 (s : Reads G) : Core.Red G.1 G.2 e14195 e14210 :=
  baseFull (.red_app e13743 e13772 e14194 (h24393 s) ⟨by decide, by decide⟩)

private theorem h25425 (s : Reads G) : Core.Red G.1 G.2 e14207 e14211 :=
  baseFull (.red_app e14195 e14210 e13712 (h25424 s) ⟨by decide, by decide⟩)

private theorem h25426 (s : Reads G) : Core.Red G.1 G.2 e14208 e14212 :=
  baseFull (.red_app e14207 e14211 e13707 (h25425 s) ⟨by decide, by decide⟩)

private theorem h25427 (s : Reads G) : Core.Red G.1 G.2 e14209 e14213 :=
  baseFull (.red_app e14208 e14212 e14198 (h25426 s) ⟨by decide, by decide⟩)

private theorem h25428 (s : Reads G) : Core.Red G.1 G.2 e14210 e14214 :=
  baseFull (.red_app e13772 e13802 e14194 (h24454 s) ⟨by decide, by decide⟩)

private theorem h25437 (s : Reads G) : Core.Red G.1 G.2 e14214 e14217 :=
  baseFull (.red_beta e122 e13801 e14194 e14217 (by exact plugCorrect [e14194] rfl e13801 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25438 (s : Reads G) : Core.Red G.1 G.2 e14210 e14217 :=
  baseFull (.red_trans e14210 e14214 e14217 (h25428 s) (h25437 s) ⟨by decide, by decide⟩)

private theorem h25439 (s : Reads G) : Core.Red G.1 G.2 e14211 e14218 :=
  baseFull (.red_app e14210 e14217 e13712 (h25438 s) ⟨by decide, by decide⟩)

private theorem h25443 (s : Reads G) : Core.Red G.1 G.2 e14218 e14220 :=
  baseFull (.red_beta e13794 e14216 e13712 e14220 (by exact plugCorrect [e13712] rfl e14216 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25444 (s : Reads G) : Core.Red G.1 G.2 e14211 e14220 :=
  baseFull (.red_trans e14211 e14218 e14220 (h25439 s) (h25443 s) ⟨by decide, by decide⟩)

private theorem h25445 (s : Reads G) : Core.Red G.1 G.2 e14212 e14221 :=
  baseFull (.red_app e14211 e14220 e13707 (h25444 s) ⟨by decide, by decide⟩)

private theorem h25448 (s : Reads G) : Core.Red G.1 G.2 e14221 e14222 :=
  baseFull (.red_beta e13795 e14219 e13707 e14222 (by exact plugCorrect [e13707] rfl e14219 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25449 (s : Reads G) : Core.Red G.1 G.2 e14194 e14223 :=
  baseFull (.red_app e13744 e13815 e14160 (h24485 s) ⟨by decide, by decide⟩)

private theorem h25450 (s : Reads G) : Core.Red G.1 G.2 e14223 e14224 :=
  baseFull (.red_app e13815 e13817 e14160 (h24489 s) ⟨by decide, by decide⟩)

private theorem h25453 (s : Reads G) : Core.Red G.1 G.2 e14224 e14225 :=
  baseFull (.red_beta e4525 e1687 e14160 e14225 (by exact plugCorrect [e14160] rfl e1687 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25454 (s : Reads G) : Core.Red G.1 G.2 e13584 e14226 :=
  baseFull (.red_app e2000 e1486 e4524 (h14925 s) ⟨by decide, by decide⟩)

private theorem h25455 (s : Reads G) : Core.Red G.1 G.2 e14160 e14227 :=
  baseFull (.red_app e13584 e14226 e14159 (h25454 s) ⟨by decide, by decide⟩)

private theorem h25463 (s : Reads G) : Core.Red G.1 G.2 e14226 e14228 :=
  baseFull (.red_beta e9 e1485 e4524 e14228 (by exact plugCorrect [e4524] rfl e1485 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25464 (s : Reads G) : Core.Red G.1 G.2 e14227 e14229 :=
  baseFull (.red_app e14226 e14228 e14159 (h25463 s) ⟨by decide, by decide⟩)

private theorem h25467 (s : Reads G) : Core.Red G.1 G.2 e14229 e14230 :=
  baseFull (.red_beta e4532 e4534 e14159 e14230 (by exact plugCorrect [e14159] rfl e4534 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25468 (s : Reads G) : Core.Red G.1 G.2 e14227 e14230 :=
  baseFull (.red_trans e14227 e14229 e14230 (h25464 s) (h25467 s) ⟨by decide, by decide⟩)

private theorem h25469 (s : Reads G) : Core.Red G.1 G.2 e14160 e14230 :=
  baseFull (.red_trans e14160 e14227 e14230 (h25455 s) (h25468 s) ⟨by decide, by decide⟩)

private theorem h25474 (s : Reads G) : Core.Red G.1 G.2 e14225 e128 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 162 0 e14160 e14230 e128 (.inr (h25469 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨163,1,2,0,0,[],[e4524,e128,e14159],s.decidable.fields,by decide,s.decidable.parent,IotaWitness.spine 163 [] [e4524,e128,e14159],getOfLookup rfl,⟨rfl,⟨0,s.decidable.data⟩,rfl,s.decidable.universes.symm⟩⟩

private theorem h25475 (s : Reads G) : Core.Red G.1 G.2 e14224 e128 :=
  baseFull (.red_trans e14224 e14225 e128 (h25453 s) (h25474 s) ⟨by decide, by decide⟩)

private theorem h25476 (s : Reads G) : Core.Red G.1 G.2 e14223 e128 :=
  baseFull (.red_trans e14223 e14224 e128 (h25450 s) (h25475 s) ⟨by decide, by decide⟩)

private theorem h25477 (s : Reads G) : Core.Red G.1 G.2 e14194 e128 :=
  baseFull (.red_trans e14194 e14223 e128 (h25449 s) (h25476 s) ⟨by decide, by decide⟩)

private theorem h25484 (s : Reads G) : Core.Red G.1 G.2 e14222 e14233 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) false (f := e13742) (l := e13712) (r := e13707) (major := e14194) (.inr (h25477 s)) rfl rfl rfl rfl

private theorem h25488 (s : Reads G) : Core.Red G.1 G.2 e14231 e14235 :=
  baseFull (.red_beta e4642 e4740 e13742 e14235 (by exact plugCorrect [e13742] rfl e4740 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25489 (s : Reads G) : Core.Red G.1 G.2 e14232 e14236 :=
  baseFull (.red_app e14231 e14235 e13712 (h25488 s) ⟨by decide, by decide⟩)

private theorem h25491 (s : Reads G) : Core.Red G.1 G.2 e14236 e14237 :=
  baseFull (.red_beta e13794 e14234 e13712 e14237 (by exact plugCorrect [e13712] rfl e14234 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25492 (s : Reads G) : Core.Red G.1 G.2 e14232 e14237 :=
  baseFull (.red_trans e14232 e14236 e14237 (h25489 s) (h25491 s) ⟨by decide, by decide⟩)

private theorem h25493 (s : Reads G) : Core.Red G.1 G.2 e14233 e14238 :=
  baseFull (.red_app e14232 e14237 e13707 (h25492 s) ⟨by decide, by decide⟩)

private theorem h25495 (s : Reads G) : Core.Red G.1 G.2 e14238 e13712 :=
  baseFull (.red_beta e13795 e13712 e13707 e13712 (by exact plugCorrect [e13707] rfl e13712 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25496 (s : Reads G) : Core.Red G.1 G.2 e14233 e13712 :=
  baseFull (.red_trans e14233 e14238 e13712 (h25493 s) (h25495 s) ⟨by decide, by decide⟩)

private theorem h25497 (s : Reads G) : Core.Red G.1 G.2 e14222 e13712 :=
  baseFull (.red_trans e14222 e14233 e13712 (h25484 s) (h25496 s) ⟨by decide, by decide⟩)

private theorem h25498 (s : Reads G) : Core.Red G.1 G.2 e14221 e13712 :=
  baseFull (.red_trans e14221 e14222 e13712 (h25448 s) (h25497 s) ⟨by decide, by decide⟩)

private theorem h25499 (s : Reads G) : Core.Red G.1 G.2 e14212 e13712 :=
  baseFull (.red_trans e14212 e14221 e13712 (h25445 s) (h25498 s) ⟨by decide, by decide⟩)

private theorem h25500 (s : Reads G) : Core.Red G.1 G.2 e14213 e14239 :=
  baseFull (.red_app e14212 e13712 e14198 (h25499 s) ⟨by decide, by decide⟩)

private theorem h25502 (s : Reads G) : Core.Red G.1 G.2 e14239 e4353 :=
  baseFull (.red_beta e4532 e4353 e14198 e4353 (by exact plugCorrect [e14198] rfl e4353 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25503 (s : Reads G) : Core.Red G.1 G.2 e14213 e4353 :=
  baseFull (.red_trans e14213 e14239 e4353 (h25500 s) (h25502 s) ⟨by decide, by decide⟩)

private theorem h25504 (s : Reads G) : Core.DefEq G.1 G.2 e14213 e4353 false :=
  baseFull (.defeq_red_ev e14213 e4353 e4353 e4353 e4353 e4353 e4353 e4353 Level.zero false false false false (h25503 s) (fun h => nomatch h) (by intro h; first | rfl | cases h) (by decide) (by intro h; first | rfl | contradiction) (.inl rfl) (.inr ⟨rfl,by simp [primitiveClass,s.class109, s.class27, s.class6, s.class8, s.class7, s.class28, s.class135, s.class132,positiveLiteral,Expr.fvb]⟩) (by simp [primitiveClass,s.class109, s.class27, s.class6, s.class8, s.class7, s.class28, s.class135, s.class132]) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (by intro h; first | rfl | cases h) (.inl rfl) (by intro h; first | rfl | cases h) (by intro h; first | rfl | cases h) ⟨by decide,by decide,.inl rfl⟩)

private theorem h25505 (s : Reads G) : Core.DefEq G.1 G.2 e14209 e4353 false :=
  baseFull (.defeq_red e14209 e14213 e4353 false false true (h25427 s) (fun _ => h25504 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h25506 (s : Reads G) : Core.DefEq G.1 G.2 e14192 e4353 false :=
  baseFull (.defeq_red e14192 e14209 e4353 false false true (h25423 s) (fun _ => h25505 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h25507 (s : Reads G) : Core.DefEq G.1 G.2 e14189 e4353 false :=
  baseFull (.defeq_red e14189 e14192 e4353 false false true (h25389 s) (fun _ => h25506 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h25508 (s : Reads G) : Core.DefEq G.1 G.2 e14177 e4353 false :=
  baseFull (.defeq_red e14177 e14189 e4353 false false true (h25386 s) (fun _ => h25507 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h25509 (s : Reads G) : Core.DefEq G.1 G.2 e14163 e4353 false :=
  baseFull (.defeq_red e14163 e14177 e4353 false false true (h25359 s) (fun _ => h25508 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h25512 (s : Reads G) : Core.DefEq G.1 G.2 e14174 e4582 false :=
  baseFull (.defeq_app e4581 e14163 e4581 e4353 false false (fun h => (h rfl).elim) (fun _ => h25509 s) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4522,e14163]) s.elim7 s.plain7) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4522,e4353]) s.elim7 s.plain7) ⟨by decide,by decide,.inl rfl⟩)

private theorem h25513 (s : Reads G) : Core.DefEq G.1 G.2 e14173 e4582 false :=
  baseFull (.defeq_red e14173 e14174 e4582 false false true (h25356 s) (fun _ => h25512 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h25514 (s : Reads G) : Core.DefEq G.1 G.2 e4582 e14173 false :=
  baseFull (.defeq_symm e4582 e14173 false false (h25513 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h25515 (s : Reads G) : Core.DefEq G.1 G.2 e4580 e14173 false :=
  baseFull (.defeq_red e4580 e4582 e14173 false false true (h755 s) (fun _ => h25514 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h25516 (s : Reads G) : Core.DefEq G.1 G.2 e4567 e14173 false :=
  baseFull (.defeq_red e4567 e4580 e14173 false false true (h753 s) (fun _ => h25515 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h25517 (s : Reads G) : Core.DefEq G.1 G.2 e14173 e4567 false :=
  baseFull (.defeq_symm e14173 e4567 false false (h25516 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h25518 (s : Reads G) : Core.DefEq G.1 G.2 e14172 e4567 false :=
  baseFull (.defeq_red e14172 e14173 e4567 false false true (h25355 s) (fun _ => h25517 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h25519 (s : Reads G) : Core.DefEq G.1 G.2 e14167 e4567 false :=
  baseFull (.defeq_red e14167 e14172 e4567 false false true (h25354 s) (fun _ => h25518 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h25520 (s : Reads G) : Core.DefEq G.1 G.2 e4567 e14167 false :=
  baseFull (.defeq_symm e4567 e14167 false false (h25519 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h25521 (s : Reads G) : Core.DefEq G.1 G.2 e4524 e14167 false :=
  baseFull (.defeq_red e4524 e4567 e14167 false false true (h725 s) (fun _ => h25520 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h25524 (s : Reads G) : Core.DefEq G.1 G.2 e4532 e14168 false :=
  baseFull (.defeq_app e193 e4524 e193 e14167 false false (fun h => (h rfl).elim) (fun _ => h25521 s) (NatAddGo.shapeConst (IotaWitness.spine 155 [] [e4524]) s.elim28 s.plain28) (NatAddGo.shapeConst (IotaWitness.spine 155 [] [e14167]) s.elim28 s.plain28) ⟨by decide,by decide,.inl rfl⟩)

private theorem h25526 (s : Reads G) : Core.Check G.1 G.2 e14165 e14170 :=
  baseFull (.check_app_open e14164 e14159 e14171 e14168 e14170 e4532 e14170 (h25353 s) (.inl rfl) (h25334 s) (fun _ => h25524 s) trivial (by exact plugCorrect [e14159] rfl e14170 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25540 (s : Reads G) : Core.Check G.1 G.2 e13591 e14242 :=
  baseFull (.check_lam e4532 e13590 e14165 e14170 e14241 e9 2 Level.zero (by decide) (by exact plugCorrect [e14159] rfl e13590 0 (by decide)) (h1030 s) (.inl rfl) (h25526 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h25559 (s : Reads G) : Core.Red G.1 G.2 e14243 e14248 :=
  baseFull (.red_beta e4525 e13576 e14230 e14248 (by exact plugCorrect [e14230] rfl e13576 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25560 (s : Reads G) : Core.Red G.1 G.2 e14247 e14249 :=
  baseFull (.red_app e41 e4391 e14246 (h139 s) ⟨by decide, by decide⟩)

private theorem h25561 (s : Reads G) : Core.Red G.1 G.2 e14248 e14250 :=
  baseFull (.red_app e14247 e14249 e4522 (h25560 s) ⟨by decide, by decide⟩)

private theorem h25562 (s : Reads G) : Core.Red G.1 G.2 e14169 e14251 :=
  baseFull (.red_app e41 e4391 e14163 (h139 s) ⟨by decide, by decide⟩)

private theorem h25563 (s : Reads G) : Core.Red G.1 G.2 e14170 e14252 :=
  baseFull (.red_app e14169 e14251 e4522 (h25562 s) ⟨by decide, by decide⟩)

private theorem h25564 (s : Reads G) : Core.Red G.1 G.2 e14251 e14253 :=
  baseFull (.red_app e4391 e4396 e14163 (h150 s) ⟨by decide, by decide⟩)

private theorem h25565 (s : Reads G) : Core.Red G.1 G.2 e14252 e14254 :=
  baseFull (.red_app e14251 e14253 e4522 (h25564 s) ⟨by decide, by decide⟩)

private theorem h25566 (s : Reads G) : Core.Red G.1 G.2 e14249 e14255 :=
  baseFull (.red_app e4391 e4396 e14246 (h150 s) ⟨by decide, by decide⟩)

private theorem h25567 (s : Reads G) : Core.Red G.1 G.2 e14250 e14256 :=
  baseFull (.red_app e14249 e14255 e4522 (h25566 s) ⟨by decide, by decide⟩)

private theorem h25568 (s : Reads G) : Core.Red G.1 G.2 e14255 e14257 :=
  baseFull (.red_app e4396 e38 e14246 (h183 s) ⟨by decide, by decide⟩)

private theorem h25569 (s : Reads G) : Core.Red G.1 G.2 e14256 e14258 :=
  baseFull (.red_app e14255 e14257 e4522 (h25568 s) ⟨by decide, by decide⟩)

private theorem h25570 (s : Reads G) : Core.Red G.1 G.2 e14253 e14259 :=
  baseFull (.red_app e4396 e38 e14163 (h183 s) ⟨by decide, by decide⟩)

private theorem h25571 (s : Reads G) : Core.Red G.1 G.2 e14254 e14260 :=
  baseFull (.red_app e14253 e14259 e4522 (h25570 s) ⟨by decide, by decide⟩)

private theorem h25573 (s : Reads G) : Core.DefEq G.1 G.2 e14227 e14230 true :=
  baseFull (.defeq_red e14227 e14230 e14230 true true false (h25468 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 163 [] [e4524,e128,e14159]) s.elim30 s.plain30) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25574 (s : Reads G) : Core.DefEq G.1 G.2 e14160 e14230 true :=
  baseFull (.defeq_red e14160 e14227 e14230 true true true (h25455 s) (fun _ => h25573 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25582 (s : Reads G) : Core.DefEq G.1 G.2 e14161 e14244 true :=
  baseFull (.defeq_app e13563 e14160 e13563 e14230 true true (fun h => (h rfl).elim) (fun _ => h25574 s) (NatAddGo.shapeConst (IotaWitness.spine 132 [(Level.succ Level.zero)] [e1,e4524,e14160]) s.elim135 s.plain135) (NatAddGo.shapeConst (IotaWitness.spine 132 [(Level.succ Level.zero)] [e1,e4524,e14230]) s.elim135 s.plain135) ⟨by decide,by decide,.inr rfl⟩)

private theorem h25587 (s : Reads G) : Core.DefEq G.1 G.2 e14162 e14245 true :=
  baseFull (.defeq_app e14161 e13566 e14244 e13566 true true (fun _ => h25582 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 132 [(Level.succ Level.zero)] [e1,e4524,e14160,e13566]) s.elim135 s.plain135) (NatAddGo.shapeConst (IotaWitness.spine 132 [(Level.succ Level.zero)] [e1,e4524,e14230,e13566]) s.elim135 s.plain135) ⟨by decide,by decide,.inr rfl⟩)

private theorem h25592 (s : Reads G) : Core.DefEq G.1 G.2 e14163 e14246 true :=
  baseFull (.defeq_app e14162 e4353 e14245 e4353 true true (fun _ => h25587 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 132 [(Level.succ Level.zero)] [e1,e4524,e14160,e13566,e4353]) s.elim135 s.plain135) (NatAddGo.shapeConst (IotaWitness.spine 132 [(Level.succ Level.zero)] [e1,e4524,e14230,e13566,e4353]) s.elim135 s.plain135) ⟨by decide,by decide,.inr rfl⟩)

private theorem h25597 (s : Reads G) : Core.DefEq G.1 G.2 e14259 e14257 true :=
  baseFull (.defeq_app e38 e14163 e38 e14246 true true (fun h => (h rfl).elim) (fun _ => h25592 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e14163]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e14246]) s.elim6 s.plain6) ⟨by decide,by decide,.inr rfl⟩)

private theorem h25602 (s : Reads G) : Core.DefEq G.1 G.2 e14260 e14258 true :=
  baseFull (.defeq_app e14259 e4522 e14257 e4522 true true (fun _ => h25597 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e14163,e4522]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e14246,e4522]) s.elim6 s.plain6) ⟨by decide,by decide,.inr rfl⟩)

private theorem h25603 (s : Reads G) : Core.DefEq G.1 G.2 e14254 e14258 true :=
  baseFull (.defeq_red e14254 e14260 e14258 true true true (h25571 s) (fun _ => h25602 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25604 (s : Reads G) : Core.DefEq G.1 G.2 e14258 e14254 true :=
  baseFull (.defeq_symm e14258 e14254 true true (h25603 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25605 (s : Reads G) : Core.DefEq G.1 G.2 e14256 e14254 true :=
  baseFull (.defeq_red e14256 e14258 e14254 true true true (h25569 s) (fun _ => h25604 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25606 (s : Reads G) : Core.DefEq G.1 G.2 e14250 e14254 true :=
  baseFull (.defeq_red e14250 e14256 e14254 true true true (h25567 s) (fun _ => h25605 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25607 (s : Reads G) : Core.DefEq G.1 G.2 e14254 e14250 true :=
  baseFull (.defeq_symm e14254 e14250 true true (h25606 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25608 (s : Reads G) : Core.DefEq G.1 G.2 e14252 e14250 true :=
  baseFull (.defeq_red e14252 e14254 e14250 true true true (h25565 s) (fun _ => h25607 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25609 (s : Reads G) : Core.DefEq G.1 G.2 e14170 e14250 true :=
  baseFull (.defeq_red e14170 e14252 e14250 true true true (h25563 s) (fun _ => h25608 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25610 (s : Reads G) : Core.DefEq G.1 G.2 e14250 e14170 true :=
  baseFull (.defeq_symm e14250 e14170 true true (h25609 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25611 (s : Reads G) : Core.DefEq G.1 G.2 e14248 e14170 true :=
  baseFull (.defeq_red e14248 e14250 e14170 true true true (h25561 s) (fun _ => h25610 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25612 (s : Reads G) : Core.DefEq G.1 G.2 e14243 e14170 true :=
  baseFull (.defeq_red e14243 e14248 e14170 true true true (h25559 s) (fun _ => h25611 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25613 (s : Reads G) : Core.DefEq G.1 G.2 e14170 e14243 true :=
  baseFull (.defeq_symm e14170 e14243 true true (h25612 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25614 (s : Reads G) : Core.DefEq G.1 G.2 e14242 e13612 true :=
  baseFull (.defeq_pi e4532 e4532 e14241 e13611 e14170 e14243 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e14159] rfl e14241 0 (by decide)) (by exact plugCorrect [e14159] rfl e13611 0 (by decide)) (fun _ => h25613 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h25616 (s : Reads G) : Core.Check G.1 G.2 e13598 e13617 :=
  baseFull (.check_app e13597 e13591 e13618 e13612 e13617 e14242 e13617 (h25318 s) (.inl rfl) (h25540 s) (fun _ => h25614 s) (by exact plugCorrect [e13591] rfl e13617 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25628 (s : Reads G) : Core.Red G.1 G.2 e13617 e13570 :=
  baseFull (.red_beta e4525 e13576 e13564 e13570 (by exact plugCorrect [e13564] rfl e13576 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25632 (s : Reads G) : Core.DefEq G.1 G.2 e13617 e13570 true :=
  baseFull (.defeq_red e13617 e13570 e13570 true true false (h25628 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 79 [Level.zero] [e1,e40,e13568,e4522]) s.elim2 s.plain2) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25635 (s : Reads G) : Core.Check G.1 G.2 e13599 e13617 :=
  baseFull (.check_let e13570 e13598 e5 e13598 e13617 e9 e13617 Level.zero (by exact plugCorrect [e13598] rfl e5 0 (by decide)) (h24053 s) (.inl rfl) (h25616 s) (fun _ => relax (h25632 s) (by decide) (by decide)) (h25616 s) ⟨by decide, by decide⟩)

private theorem h25637 (s : Reads G) : Core.Check G.1 G.2 e13594 e14261 :=
  baseFull (.check_lam e8782 e13593 e13599 e13617 e13617 e9 2 Level.zero (by decide) (by exact plugCorrect [e8793] rfl e13593 0 (by decide)) (h12419 s) (.inl rfl) (h25635 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h25653 (s : Reads G) : Core.Check G.1 G.2 e13562 e14264 :=
  baseFull (.check_lam e1 e13561 e13594 e14261 e14263 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e13561 0 (by decide)) (h1 s) (.inl rfl) (h25637 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h25670 (s : Reads G) : Core.Check G.1 G.2 e2354 e14268 :=
  baseFull (.check_lam e1 e2353 e13562 e14264 e14267 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e2353 0 (by decide)) (h1 s) (.inl rfl) (h25653 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h25696 (s : Reads G) : Core.Red G.1 G.2 e14269 e14283 :=
  baseFull (.red_beta e1 e2299 e4353 e14283 (by exact plugCorrect [e4353] rfl e2299 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25697 (s : Reads G) : Core.Red G.1 G.2 e14274 e14284 :=
  baseFull (.red_app e14269 e14283 e4522 (h25696 s) ⟨by decide, by decide⟩)

private theorem h25703 (s : Reads G) : Core.Red G.1 G.2 e14284 e14288 :=
  baseFull (.red_beta e1 e14282 e4522 e14288 (by exact plugCorrect [e4522] rfl e14282 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25704 (s : Reads G) : Core.Red G.1 G.2 e14274 e14288 :=
  baseFull (.red_trans e14274 e14284 e14288 (h25697 s) (h25703 s) ⟨by decide, by decide⟩)

private theorem h25705 (s : Reads G) : Core.Red G.1 G.2 e14277 e14289 :=
  baseFull (.red_app e14274 e14288 e8793 (h25704 s) ⟨by decide, by decide⟩)

private theorem h25707 (s : Reads G) : Core.Red G.1 G.2 e14289 e14287 :=
  baseFull (.red_beta e8782 e14287 e8793 e14287 (by exact plugCorrect [e8793] rfl e14287 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25708 (s : Reads G) : Core.Red G.1 G.2 e14277 e14287 :=
  baseFull (.red_trans e14277 e14289 e14287 (h25705 s) (h25707 s) ⟨by decide, by decide⟩)

private theorem h25709 (s : Reads G) : Core.Red G.1 G.2 e14286 e14290 :=
  baseFull (.red_app e41 e4391 e14285 (h139 s) ⟨by decide, by decide⟩)

private theorem h25710 (s : Reads G) : Core.Red G.1 G.2 e14287 e14291 :=
  baseFull (.red_app e14286 e14290 e4522 (h25709 s) ⟨by decide, by decide⟩)

private theorem h25711 (s : Reads G) : Core.Red G.1 G.2 e13569 e14292 :=
  baseFull (.red_app e41 e4391 e13568 (h139 s) ⟨by decide, by decide⟩)

private theorem h25712 (s : Reads G) : Core.Red G.1 G.2 e13570 e14293 :=
  baseFull (.red_app e13569 e14292 e4522 (h25711 s) ⟨by decide, by decide⟩)

private theorem h25713 (s : Reads G) : Core.Red G.1 G.2 e14292 e14294 :=
  baseFull (.red_app e4391 e4396 e13568 (h150 s) ⟨by decide, by decide⟩)

private theorem h25714 (s : Reads G) : Core.Red G.1 G.2 e14293 e14295 :=
  baseFull (.red_app e14292 e14294 e4522 (h25713 s) ⟨by decide, by decide⟩)

private theorem h25715 (s : Reads G) : Core.Red G.1 G.2 e14290 e14296 :=
  baseFull (.red_app e4391 e4396 e14285 (h150 s) ⟨by decide, by decide⟩)

private theorem h25716 (s : Reads G) : Core.Red G.1 G.2 e14291 e14297 :=
  baseFull (.red_app e14290 e14296 e4522 (h25715 s) ⟨by decide, by decide⟩)

private theorem h25717 (s : Reads G) : Core.Red G.1 G.2 e14296 e14298 :=
  baseFull (.red_app e4396 e38 e14285 (h183 s) ⟨by decide, by decide⟩)

private theorem h25718 (s : Reads G) : Core.Red G.1 G.2 e14297 e14299 :=
  baseFull (.red_app e14296 e14298 e4522 (h25717 s) ⟨by decide, by decide⟩)

private theorem h25719 (s : Reads G) : Core.Red G.1 G.2 e14294 e14300 :=
  baseFull (.red_app e4396 e38 e13568 (h183 s) ⟨by decide, by decide⟩)

private theorem h25720 (s : Reads G) : Core.Red G.1 G.2 e14295 e14301 :=
  baseFull (.red_app e14294 e14300 e4522 (h25719 s) ⟨by decide, by decide⟩)

private theorem h25721 (s : Reads G) : Core.Red G.1 G.2 e14278 e14302 :=
  baseFull (.red_app e2268 e13337 e4353 (h23487 s) ⟨by decide, by decide⟩)

private theorem h25722 (s : Reads G) : Core.Red G.1 G.2 e14285 e14303 :=
  baseFull (.red_app e14278 e14302 e4522 (h25721 s) ⟨by decide, by decide⟩)

private theorem h25723 (s : Reads G) : Core.Red G.1 G.2 e14302 e14304 :=
  baseFull (.red_app e13337 e13349 e4353 (h23511 s) ⟨by decide, by decide⟩)

private theorem h25724 (s : Reads G) : Core.Red G.1 G.2 e14303 e14305 :=
  baseFull (.red_app e14302 e14304 e4522 (h25723 s) ⟨by decide, by decide⟩)

private theorem h25725 (s : Reads G) : Core.Red G.1 G.2 e14304 e14306 :=
  baseFull (.red_app e13349 e13384 e4353 (h23570 s) ⟨by decide, by decide⟩)

private theorem h25730 (s : Reads G) : Core.Red G.1 G.2 e14306 e14309 :=
  baseFull (.red_beta e1 e13383 e4353 e14309 (by exact plugCorrect [e4353] rfl e13383 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25731 (s : Reads G) : Core.Red G.1 G.2 e14304 e14309 :=
  baseFull (.red_trans e14304 e14306 e14309 (h25725 s) (h25730 s) ⟨by decide, by decide⟩)

private theorem h25732 (s : Reads G) : Core.Red G.1 G.2 e14305 e14310 :=
  baseFull (.red_app e14304 e14309 e4522 (h25731 s) ⟨by decide, by decide⟩)

private theorem h25735 (s : Reads G) : Core.Red G.1 G.2 e14310 e14311 :=
  baseFull (.red_beta e1 e14308 e4522 e14311 (by exact plugCorrect [e4522] rfl e14308 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25736 (s : Reads G) : Core.Red G.1 G.2 e14305 e14311 :=
  baseFull (.red_trans e14305 e14310 e14311 (h25732 s) (h25735 s) ⟨by decide, by decide⟩)

private theorem h25737 (s : Reads G) : Core.Red G.1 G.2 e14307 e14312 :=
  baseFull (.red_app e13380 e13395 e4353 (h23588 s) ⟨by decide, by decide⟩)

private theorem h25738 (s : Reads G) : Core.Red G.1 G.2 e14311 e14313 :=
  baseFull (.red_app e14307 e14312 e4522 (h25737 s) ⟨by decide, by decide⟩)

private theorem h25739 (s : Reads G) : Core.Red G.1 G.2 e14312 e14314 :=
  baseFull (.red_app e13395 e13400 e4353 (h23598 s) ⟨by decide, by decide⟩)

private theorem h25740 (s : Reads G) : Core.Red G.1 G.2 e14313 e14315 :=
  baseFull (.red_app e14312 e14314 e4522 (h25739 s) ⟨by decide, by decide⟩)

private theorem h25741 (s : Reads G) : Core.Red G.1 G.2 e14314 e14316 :=
  baseFull (.red_app e13400 e2264 e4353 (h23608 s) ⟨by decide, by decide⟩)

private theorem h25742 (s : Reads G) : Core.Red G.1 G.2 e14315 e14317 :=
  baseFull (.red_app e14314 e14316 e4522 (h25741 s) ⟨by decide, by decide⟩)

private theorem h25755 (s : Reads G) : Core.Red G.1 G.2 e14318 e14324 :=
  baseFull (.red_beta e1 e2262 e4353 e14324 (by exact plugCorrect [e4353] rfl e2262 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25756 (s : Reads G) : Core.Red G.1 G.2 e14319 e14325 :=
  baseFull (.red_app e14318 e14324 e4522 (h25755 s) ⟨by decide, by decide⟩)

private theorem h25763 (s : Reads G) : Core.Red G.1 G.2 e14325 e14328 :=
  baseFull (.red_beta e1 e14323 e4522 e14328 (by exact plugCorrect [e4522] rfl e14323 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25764 (s : Reads G) : Core.Red G.1 G.2 e14319 e14328 :=
  baseFull (.red_trans e14319 e14325 e14328 (h25756 s) (h25763 s) ⟨by decide, by decide⟩)

private theorem h25765 (s : Reads G) : Core.Red G.1 G.2 e14320 e14329 :=
  baseFull (.red_app e2222 e13425 e4353 (h23650 s) ⟨by decide, by decide⟩)

private theorem h25766 (s : Reads G) : Core.Red G.1 G.2 e14326 e14330 :=
  baseFull (.red_app e14320 e14329 e4522 (h25765 s) ⟨by decide, by decide⟩)

private theorem h25767 (s : Reads G) : Core.Red G.1 G.2 e14327 e14331 :=
  baseFull (.red_app e14326 e14330 e2225 (h25766 s) ⟨by decide, by decide⟩)

private theorem h25768 (s : Reads G) : Core.Red G.1 G.2 e14328 e14332 :=
  baseFull (.red_app e14327 e14331 e2260 (h25767 s) ⟨by decide, by decide⟩)

private theorem h25769 (s : Reads G) : Core.Red G.1 G.2 e14329 e14333 :=
  baseFull (.red_app e13425 e13449 e4353 (h23696 s) ⟨by decide, by decide⟩)

private theorem h25781 (s : Reads G) : Core.Red G.1 G.2 e14333 e14339 :=
  baseFull (.red_beta e1 e13448 e4353 e14339 (by exact plugCorrect [e4353] rfl e13448 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25782 (s : Reads G) : Core.Red G.1 G.2 e14329 e14339 :=
  baseFull (.red_trans e14329 e14333 e14339 (h25769 s) (h25781 s) ⟨by decide, by decide⟩)

private theorem h25783 (s : Reads G) : Core.Red G.1 G.2 e14330 e14340 :=
  baseFull (.red_app e14329 e14339 e4522 (h25782 s) ⟨by decide, by decide⟩)

private theorem h25800 (s : Reads G) : Core.Red G.1 G.2 e14340 e14351 :=
  baseFull (.red_beta e1 e14338 e4522 e14351 (by exact plugCorrect [e4522] rfl e14338 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25801 (s : Reads G) : Core.Red G.1 G.2 e14330 e14351 :=
  baseFull (.red_trans e14330 e14340 e14351 (h25783 s) (h25800 s) ⟨by decide, by decide⟩)

private theorem h25802 (s : Reads G) : Core.Red G.1 G.2 e14331 e14352 :=
  baseFull (.red_app e14330 e14351 e2225 (h25801 s) ⟨by decide, by decide⟩)

private theorem h25810 (s : Reads G) : Core.Red G.1 G.2 e14352 e14356 :=
  baseFull (.red_beta e13432 e14350 e2225 e14356 (by exact plugCorrect [e2225] rfl e14350 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25811 (s : Reads G) : Core.Red G.1 G.2 e14331 e14356 :=
  baseFull (.red_trans e14331 e14352 e14356 (h25802 s) (h25810 s) ⟨by decide, by decide⟩)

private theorem h25812 (s : Reads G) : Core.Red G.1 G.2 e14332 e14357 :=
  baseFull (.red_app e14331 e14356 e2260 (h25811 s) ⟨by decide, by decide⟩)

private theorem h25818 (s : Reads G) : Core.Red G.1 G.2 e14357 e14360 :=
  baseFull (.red_beta e13438 e14355 e2260 e14360 (by exact plugCorrect [e2260] rfl e14355 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25819 (s : Reads G) : Core.Red G.1 G.2 e14332 e14360 :=
  baseFull (.red_trans e14332 e14357 e14360 (h25812 s) (h25818 s) ⟨by decide, by decide⟩)

private theorem h25820 (s : Reads G) : Core.Red G.1 G.2 e14343 e14361 :=
  baseFull (.red_app e7988 e8059 e14342 (h10384 s) ⟨by decide, by decide⟩)

private theorem h25821 (s : Reads G) : Core.Red G.1 G.2 e14344 e14362 :=
  baseFull (.red_app e14343 e14361 e4353 (h25820 s) ⟨by decide, by decide⟩)

private theorem h25822 (s : Reads G) : Core.Red G.1 G.2 e14354 e14363 :=
  baseFull (.red_app e14344 e14362 e14353 (h25821 s) ⟨by decide, by decide⟩)

private theorem h25823 (s : Reads G) : Core.Red G.1 G.2 e14360 e14364 :=
  baseFull (.red_app e14354 e14363 e14359 (h25822 s) ⟨by decide, by decide⟩)

private theorem h25851 (s : Reads G) : Core.Red G.1 G.2 e14361 e14377 :=
  baseFull (.red_beta e2359 e8058 e14342 e14377 (by exact plugCorrect [e14342] rfl e8058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25852 (s : Reads G) : Core.Red G.1 G.2 e14362 e14378 :=
  baseFull (.red_app e14361 e14377 e4353 (h25851 s) ⟨by decide, by decide⟩)

private theorem h25859 (s : Reads G) : Core.Red G.1 G.2 e14378 e14381 :=
  baseFull (.red_beta e1 e14376 e4353 e14381 (by exact plugCorrect [e4353] rfl e14376 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25860 (s : Reads G) : Core.Red G.1 G.2 e14362 e14381 :=
  baseFull (.red_trans e14362 e14378 e14381 (h25852 s) (h25859 s) ⟨by decide, by decide⟩)

private theorem h25861 (s : Reads G) : Core.Red G.1 G.2 e14363 e14382 :=
  baseFull (.red_app e14362 e14381 e14353 (h25860 s) ⟨by decide, by decide⟩)

private theorem h25872 (s : Reads G) : Core.Red G.1 G.2 e14382 e14386 :=
  baseFull (.red_beta e14365 e14380 e14353 e14386 (by exact plugCorrect [e14353] rfl e14380 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25873 (s : Reads G) : Core.Red G.1 G.2 e14363 e14386 :=
  baseFull (.red_trans e14363 e14382 e14386 (h25861 s) (h25872 s) ⟨by decide, by decide⟩)

private theorem h25874 (s : Reads G) : Core.Red G.1 G.2 e14364 e14387 :=
  baseFull (.red_app e14363 e14386 e14359 (h25873 s) ⟨by decide, by decide⟩)

private theorem h25887 (s : Reads G) : Core.Red G.1 G.2 e14387 e14392 :=
  baseFull (.red_beta e14367 e14385 e14359 e14392 (by exact plugCorrect [e14359] rfl e14385 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25900 (s : Reads G) : Core.Red G.1 G.2 e14392 e14396 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e14342) (z := e14353) (s := e14390) (mj := e4353) (ts := []) (x := e4352) (safe := e4352) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h9169 s)

private theorem h25921 (s : Reads G) : Core.Red G.1 G.2 e14393 e14406 :=
  baseFull (.red_beta e2359 e7918 e14342 e14406 (by exact plugCorrect [e14342] rfl e7918 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25922 (s : Reads G) : Core.Red G.1 G.2 e14394 e14407 :=
  baseFull (.red_app e14393 e14406 e14353 (h25921 s) ⟨by decide, by decide⟩)

private theorem h25936 (s : Reads G) : Core.Red G.1 G.2 e14407 e14412 :=
  baseFull (.red_beta e14365 e14405 e14353 e14412 (by exact plugCorrect [e14353] rfl e14405 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25937 (s : Reads G) : Core.Red G.1 G.2 e14394 e14412 :=
  baseFull (.red_trans e14394 e14407 e14412 (h25922 s) (h25936 s) ⟨by decide, by decide⟩)

private theorem h25938 (s : Reads G) : Core.Red G.1 G.2 e14395 e14413 :=
  baseFull (.red_app e14394 e14412 e14390 (h25937 s) ⟨by decide, by decide⟩)

private theorem h25949 (s : Reads G) : Core.Red G.1 G.2 e14413 e14417 :=
  baseFull (.red_beta e14399 e14411 e14390 e14417 (by exact plugCorrect [e14390] rfl e14411 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25950 (s : Reads G) : Core.Red G.1 G.2 e14395 e14417 :=
  baseFull (.red_trans e14395 e14413 e14417 (h25938 s) (h25949 s) ⟨by decide, by decide⟩)

private theorem h25951 (s : Reads G) : Core.Red G.1 G.2 e14396 e14418 :=
  baseFull (.red_app e14395 e14417 e4352 (h25950 s) ⟨by decide, by decide⟩)

private theorem h25957 (s : Reads G) : Core.Red G.1 G.2 e14418 e14421 :=
  baseFull (.red_beta e1 e14416 e4352 e14421 (by exact plugCorrect [e4352] rfl e14416 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25963 (s : Reads G) : Core.Red G.1 G.2 e14419 e14424 :=
  baseFull (.red_beta e1 e14389 e4352 e14424 (by exact plugCorrect [e4352] rfl e14389 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25964 (s : Reads G) : Core.Red G.1 G.2 e14421 e14425 :=
  baseFull (.red_app e14419 e14424 e14420 (h25963 s) ⟨by decide, by decide⟩)

private theorem h25966 (s : Reads G) : Core.Red G.1 G.2 e14425 e14423 :=
  baseFull (.red_beta e14422 e14423 e14420 e14423 (by exact plugCorrect [e14420] rfl e14423 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25974 (s : Reads G) : Core.Red G.1 G.2 e14423 e14430 :=
  baseFull (.red_beta e1 e14358 e4352 e14430 (by exact plugCorrect [e4352] rfl e14358 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25994 (s : Reads G) : Core.Red G.1 G.2 e14426 e14440 :=
  baseFull (.red_beta e1 e2259 e4353 e14440 (by exact plugCorrect [e4353] rfl e2259 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25995 (s : Reads G) : Core.Red G.1 G.2 e14427 e14441 :=
  baseFull (.red_app e14426 e14440 e4352 (h25994 s) ⟨by decide, by decide⟩)

private theorem h26000 (s : Reads G) : Core.Red G.1 G.2 e14441 e14442 :=
  baseFull (.red_beta e1 e14439 e4352 e14442 (by exact plugCorrect [e4352] rfl e14439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26001 (s : Reads G) : Core.Red G.1 G.2 e14427 e14442 :=
  baseFull (.red_trans e14427 e14441 e14442 (h25995 s) (h26000 s) ⟨by decide, by decide⟩)

private theorem h26002 (s : Reads G) : Core.Red G.1 G.2 e14429 e14443 :=
  baseFull (.red_app e14427 e14442 e14428 (h26001 s) ⟨by decide, by decide⟩)

private theorem h26004 (s : Reads G) : Core.Red G.1 G.2 e14443 e14438 :=
  baseFull (.red_beta e7633 e14438 e14428 e14438 (by exact plugCorrect [e14428] rfl e14438 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26005 (s : Reads G) : Core.Red G.1 G.2 e14429 e14438 :=
  baseFull (.red_trans e14429 e14443 e14438 (h26002 s) (h26004 s) ⟨by decide, by decide⟩)

private theorem h26006 (s : Reads G) : Core.Red G.1 G.2 e14430 e14444 :=
  baseFull (.red_app e14429 e14438 e4522 (h26005 s) ⟨by decide, by decide⟩)

private theorem h26017 (s : Reads G) : Core.Red G.1 G.2 e14444 e13568 :=
  baseFull (.red_beta e1 e14437 e4522 e13568 (by exact plugCorrect [e4522] rfl e14437 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26018 (s : Reads G) : Core.Red G.1 G.2 e14430 e13568 :=
  baseFull (.red_trans e14430 e14444 e13568 (h26006 s) (h26017 s) ⟨by decide, by decide⟩)

private theorem h26019 (s : Reads G) : Core.Red G.1 G.2 e14423 e13568 :=
  baseFull (.red_trans e14423 e14430 e13568 (h25974 s) (h26018 s) ⟨by decide, by decide⟩)

private theorem h26020 (s : Reads G) : Core.Red G.1 G.2 e14425 e13568 :=
  baseFull (.red_trans e14425 e14423 e13568 (h25966 s) (h26019 s) ⟨by decide, by decide⟩)

private theorem h26021 (s : Reads G) : Core.Red G.1 G.2 e14421 e13568 :=
  baseFull (.red_trans e14421 e14425 e13568 (h25964 s) (h26020 s) ⟨by decide, by decide⟩)

private theorem h26022 (s : Reads G) : Core.Red G.1 G.2 e14418 e13568 :=
  baseFull (.red_trans e14418 e14421 e13568 (h25957 s) (h26021 s) ⟨by decide, by decide⟩)

private theorem h26023 (s : Reads G) : Core.Red G.1 G.2 e14396 e13568 :=
  baseFull (.red_trans e14396 e14418 e13568 (h25951 s) (h26022 s) ⟨by decide, by decide⟩)

private theorem h26024 (s : Reads G) : Core.Red G.1 G.2 e14392 e13568 :=
  baseFull (.red_trans e14392 e14396 e13568 (h25900 s) (h26023 s) ⟨by decide, by decide⟩)

private theorem h26025 (s : Reads G) : Core.Red G.1 G.2 e14387 e13568 :=
  baseFull (.red_trans e14387 e14392 e13568 (h25887 s) (h26024 s) ⟨by decide, by decide⟩)

private theorem h26026 (s : Reads G) : Core.Red G.1 G.2 e14364 e13568 :=
  baseFull (.red_trans e14364 e14387 e13568 (h25874 s) (h26025 s) ⟨by decide, by decide⟩)

private theorem h26031 (s : Reads G) : Core.DefEq G.1 G.2 e14364 e13568 true :=
  baseFull (.defeq_red e14364 e13568 e13568 true true false (h26026 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 132 [(Level.succ Level.zero)] [e1,e4524,e13564,e13566,e4353]) s.elim135 s.plain135) ⟨by decide, by decide,.inr rfl⟩)

private theorem h26032 (s : Reads G) : Core.DefEq G.1 G.2 e14360 e13568 true :=
  baseFull (.defeq_red e14360 e14364 e13568 true true true (h25823 s) (fun _ => h26031 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h26033 (s : Reads G) : Core.DefEq G.1 G.2 e14332 e13568 true :=
  baseFull (.defeq_red e14332 e14360 e13568 true true true (h25819 s) (fun _ => h26032 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h26034 (s : Reads G) : Core.DefEq G.1 G.2 e14328 e13568 true :=
  baseFull (.defeq_red e14328 e14332 e13568 true true true (h25768 s) (fun _ => h26033 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h26035 (s : Reads G) : Core.DefEq G.1 G.2 e14319 e13568 true :=
  baseFull (.defeq_red e14319 e14328 e13568 true true true (h25764 s) (fun _ => h26034 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h26036 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e13568 2 :=
  baseFull (.normal_shape e13568 2 (.inr rfl) (NatAddGo.shapeConst (IotaWitness.spine 132 [(Level.succ Level.zero)] [e1,e4524,e13564,e13566,e4353]) s.elim135 s.plain135))

private theorem h26037 (s : Reads G) : Core.DefEq G.1 G.2 e14317 e13568 false :=
  baseFull (.defeq_delta_nat 138 0 e2263 e1179 e14317 e13568 e13568 e13568 [e4353,e4522] false false (by rw [s.class132]; decide) (by rw [s.class132]; decide) s.v132 s.c132 (by lv) rfl (by decide) (fun _ => relax (h26035 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class109, s.class27, s.class6, s.class8, s.class7, s.class28, s.class135, s.class132,Expr.fvb]) (fun _ => h26036 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h26038 (s : Reads G) : Core.DefEq G.1 G.2 e14315 e13568 false :=
  baseFull (.defeq_red e14315 e14317 e13568 false false true (h25742 s) (fun _ => h26037 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h26039 (s : Reads G) : Core.DefEq G.1 G.2 e14313 e13568 false :=
  baseFull (.defeq_red e14313 e14315 e13568 false false true (h25740 s) (fun _ => h26038 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h26040 (s : Reads G) : Core.DefEq G.1 G.2 e14311 e13568 false :=
  baseFull (.defeq_red e14311 e14313 e13568 false false true (h25738 s) (fun _ => h26039 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h26041 (s : Reads G) : Core.DefEq G.1 G.2 e14305 e13568 false :=
  baseFull (.defeq_red e14305 e14311 e13568 false false true (h25736 s) (fun _ => h26040 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h26042 (s : Reads G) : Core.DefEq G.1 G.2 e14303 e13568 false :=
  baseFull (.defeq_red e14303 e14305 e13568 false false true (h25724 s) (fun _ => h26041 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h26043 (s : Reads G) : Core.DefEq G.1 G.2 e14285 e13568 false :=
  baseFull (.defeq_red e14285 e14303 e13568 false false true (h25722 s) (fun _ => h26042 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h26044 (s : Reads G) : Core.DefEq G.1 G.2 e13568 e14285 false :=
  baseFull (.defeq_symm e13568 e14285 false false (h26043 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h26049 (s : Reads G) : Core.DefEq G.1 G.2 e14300 e14298 false :=
  baseFull (.defeq_app e38 e13568 e38 e14285 false false (fun h => (h rfl).elim) (fun _ => h26044 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e13568]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e14285]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h26054 (s : Reads G) : Core.DefEq G.1 G.2 e14301 e14299 false :=
  baseFull (.defeq_app e14300 e4522 e14298 e4522 false false (fun _ => h26049 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e13568,e4522]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e14285,e4522]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h26055 (s : Reads G) : Core.DefEq G.1 G.2 e14295 e14299 false :=
  baseFull (.defeq_red e14295 e14301 e14299 false false true (h25720 s) (fun _ => h26054 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h26056 (s : Reads G) : Core.DefEq G.1 G.2 e14299 e14295 false :=
  baseFull (.defeq_symm e14299 e14295 false false (h26055 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h26057 (s : Reads G) : Core.DefEq G.1 G.2 e14297 e14295 false :=
  baseFull (.defeq_red e14297 e14299 e14295 false false true (h25718 s) (fun _ => h26056 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h26058 (s : Reads G) : Core.DefEq G.1 G.2 e14291 e14295 false :=
  baseFull (.defeq_red e14291 e14297 e14295 false false true (h25716 s) (fun _ => h26057 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h26059 (s : Reads G) : Core.DefEq G.1 G.2 e14295 e14291 false :=
  baseFull (.defeq_symm e14295 e14291 false false (h26058 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h26060 (s : Reads G) : Core.DefEq G.1 G.2 e14293 e14291 false :=
  baseFull (.defeq_red e14293 e14295 e14291 false false true (h25714 s) (fun _ => h26059 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h26061 (s : Reads G) : Core.DefEq G.1 G.2 e13570 e14291 false :=
  baseFull (.defeq_red e13570 e14293 e14291 false false true (h25712 s) (fun _ => h26060 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h26062 (s : Reads G) : Core.DefEq G.1 G.2 e14291 e13570 false :=
  baseFull (.defeq_symm e14291 e13570 false false (h26061 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h26063 (s : Reads G) : Core.DefEq G.1 G.2 e14287 e13570 false :=
  baseFull (.defeq_red e14287 e14291 e13570 false false true (h25710 s) (fun _ => h26062 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h26064 (s : Reads G) : Core.DefEq G.1 G.2 e14277 e13570 false :=
  baseFull (.defeq_red e14277 e14287 e13570 false false true (h25708 s) (fun _ => h26063 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h26065 (s : Reads G) : Core.DefEq G.1 G.2 e13570 e14277 false :=
  baseFull (.defeq_symm e13570 e14277 false false (h26064 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h26066 (s : Reads G) : Core.DefEq G.1 G.2 e13617 e14277 false :=
  baseFull (.defeq_red e13617 e13570 e14277 false false true (h25628 s) (fun _ => h26065 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h26067 (s : Reads G) : Core.DefEq G.1 G.2 e14261 e14276 false :=
  baseFull (.defeq_pi e8782 e8782 e13617 e14275 e13617 e14277 2 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8793] rfl e13617 0 (by decide)) (by exact plugCorrect [e8793] rfl e14275 0 (by decide)) (fun _ => h26066 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h26068 (s : Reads G) : Core.DefEq G.1 G.2 e14264 e14273 false :=
  baseFull (.defeq_pi e1 e1 e14263 e14272 e14261 e14276 1 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e14263 0 (by decide)) (by exact plugCorrect [e4522] rfl e14272 0 (by decide)) (fun _ => h26067 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h26069 (s : Reads G) : Core.DefEq G.1 G.2 e14268 e13278 false :=
  baseFull (.defeq_pi e1 e1 e14267 e13277 e14264 e14273 0 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e14267 0 (by decide)) (by exact plugCorrect [e4352] rfl e13277 0 (by decide)) (fun _ => h26068 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h26071 (s : Reads G) : Core.Check G.1 G.2 e13263 e13299 :=
  baseFull (.check_app_open e13262 e2354 e13300 e13278 e13299 e14268 e13299 (h23922 s) (.inl rfl) (h25670 s) (fun _ => h26069 s) trivial (by exact plugCorrect [e2354] rfl e13299 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26075 (s : Reads G) : Core.Check G.1 G.2 e13260 e14446 :=
  baseFull (.check_lam e8782 e13259 e13263 e13299 e14445 e9 2 Level.zero (by decide) (by exact plugCorrect [e8793] rfl e13259 0 (by decide)) (h12419 s) (.inl rfl) (h26071 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26080 (s : Reads G) : Core.Check G.1 G.2 e13255 e14450 :=
  baseFull (.check_lam e1 e13254 e13260 e14446 e14449 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e13254 0 (by decide)) (h1 s) (.inl rfl) (h26075 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26087 (s : Reads G) : Core.Check G.1 G.2 e2358 e14456 :=
  baseFull (.check_lam e1 e2357 e13255 e14450 e14455 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e2357 0 (by decide)) (h1 s) (.inl rfl) (h26080 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26099 (s : Reads G) : Core.Red G.1 G.2 e13287 e13265 :=
  baseFull (.red_beta e1 e2299 e4352 e13265 (by exact plugCorrect [e4352] rfl e2299 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26100 (s : Reads G) : Core.Red G.1 G.2 e13294 e14457 :=
  baseFull (.red_app e13287 e13265 e4522 (h26099 s) ⟨by decide, by decide⟩)

private theorem h26101 (s : Reads G) : Core.Red G.1 G.2 e14457 e13266 :=
  baseFull (.red_beta e1 e13264 e4522 e13266 (by exact plugCorrect [e4522] rfl e13264 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26102 (s : Reads G) : Core.Red G.1 G.2 e13294 e13266 :=
  baseFull (.red_trans e13294 e14457 e13266 (h26100 s) (h26101 s) ⟨by decide, by decide⟩)

private theorem h26103 (s : Reads G) : Core.Red G.1 G.2 e13299 e14458 :=
  baseFull (.red_app e13294 e13266 e8793 (h26102 s) ⟨by decide, by decide⟩)

private theorem h26104 (s : Reads G) : Core.Red G.1 G.2 e14458 e13220 :=
  baseFull (.red_beta e8782 e13220 e8793 e13220 (by exact plugCorrect [e8793] rfl e13220 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26105 (s : Reads G) : Core.Red G.1 G.2 e13299 e13220 :=
  baseFull (.red_trans e13299 e14458 e13220 (h26103 s) (h26104 s) ⟨by decide, by decide⟩)

private theorem h26109 (s : Reads G) : Core.DefEq G.1 G.2 e13299 e13220 true :=
  baseFull (.defeq_red e13299 e13220 e13220 true true false (h26105 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 79 [Level.zero] [e1,e40,e13218,e4522]) s.elim2 s.plain2) ⟨by decide, by decide,.inr rfl⟩)

private theorem h26110 (s : Reads G) : Core.DefEq G.1 G.2 e14446 e13221 true :=
  baseFull (.defeq_pi e8782 e8782 e14445 e13220 e13299 e13220 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8793] rfl e14445 0 (by decide)) (by exact plugCorrect [e8793] rfl e13220 0 (by decide)) (fun _ => h26109 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h26111 (s : Reads G) : Core.DefEq G.1 G.2 e14450 e13217 true :=
  baseFull (.defeq_pi e1 e1 e14449 e13216 e14446 e13221 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e14449 0 (by decide)) (by exact plugCorrect [e4522] rfl e13216 0 (by decide)) (fun _ => h26110 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h26112 (s : Reads G) : Core.DefEq G.1 G.2 e14456 e2275 true :=
  baseFull (.defeq_pi e1 e1 e14455 e2274 e14450 e13217 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e14455 0 (by decide)) (by exact plugCorrect [e4352] rfl e2274 0 (by decide)) (fun _ => h26111 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e2275
def declValue : Expr := e2358
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "mod_lt"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h23319 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h26087 s,.inr (relax (h26112 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 162 => (ConLeche.Name.str .anonymous "Decidable")
  | 1110 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Decidable") "isFalse")
  | 308 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HMod") "hMod")
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 177 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "decLe")
  | 304 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "instMod")
  | 1132 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "lt_of_not_le")
  | 136 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "modCore")
  | 1137 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "modCore_lt")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 1100 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero_lt_succ")
  | 155 => (ConLeche.Name.str .anonymous "Not")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 1136 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "mod_lt") "match_1_1")
  | 1139 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "mod_lt") "match_1_3")
  | 309 => (ConLeche.Name.str .anonymous "instHMod")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | 132 => (ConLeche.Name.str .anonymous "ite")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 374).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 374)) := by decide

end VLean.TermAdmission.StringRealNatMod_lt
