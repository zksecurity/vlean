import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatBoolDispatchAt
import Proof.TermAdmission.NatAddOneUnfold
import Proof.TermAdmission.NatWitnessHSub
import Proof.TermAdmission.RecordedProjection
import Proof.TermAdmission.RecordedAndProjection
import Spec.StringCertificate.Data
import Spec.ArithmeticCertificate.Data
import Proof.TermAdmission.NatWitnessMul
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

namespace VLean.TermAdmission.StringReal_privateInitPrelude0NatMul_posMatch_1_1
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
private abbrev e119 : Expr := (Expr.sort (Level.param 0))
private abbrev e621 : Expr := (Expr.pi e1 e119)
private abbrev e612 : Expr := (Expr.const 1 [])
private abbrev e622 : Expr := (Expr.app e7 e612)
private abbrev e127 : Expr := (Expr.bvar 3)
private abbrev e32 : Expr := (Expr.const 2 [])
private abbrev e76 : Expr := (Expr.app e32 e5)
private abbrev e615 : Expr := (Expr.app e127 e76)
private abbrev e616 : Expr := (Expr.pi e1 e615)
private abbrev e147 : Expr := (Expr.app e127 e8)
private abbrev e617 : Expr := (Expr.pi e616 e147)
private abbrev e623 : Expr := (Expr.pi e622 e617)
private abbrev e624 : Expr := (Expr.pi e1 e623)
private abbrev e625 : Expr := (Expr.pi e621 e624)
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
private abbrev e4359 : Expr := (Expr.app e58 e7)
private abbrev e4360 : Expr := (Expr.app e4359 e5)
private abbrev e4361 : Expr := (Expr.pi e4360 e8)
private abbrev e4362 : Expr := (Expr.pi e1 e4361)
private abbrev e4363 : Expr := (Expr.pi e0 e4362)
private abbrev e54 : Expr := (Expr.const 31 [Level.zero])
private abbrev e4364 : Expr := (Expr.pi e60 e1)
private abbrev e4365 : Expr := (Expr.pi e1 e4364)
private abbrev e55 : Expr := (Expr.app e54 e1)
private abbrev e56 : Expr := (Expr.natLit 0)
private abbrev e4366 : Expr := (Expr.app e59 e56)
private abbrev e4367 : Expr := (Expr.pi e4366 e1)
private abbrev e57 : Expr := (Expr.app e55 e56)
private abbrev e72 : Expr := (Expr.const 32 [])
private abbrev e73 : Expr := (Expr.app e72 e56)
private abbrev e74 : Expr := (Expr.app e57 e73)
private abbrev e75 : Expr := (Expr.app e41 e74)
private abbrev e4352 : Expr := (Expr.fvar 0 e1)
private abbrev e4522 : Expr := (Expr.fvar 1 e1)
private abbrev e4940 : Expr := (Expr.app e75 e4352)
private abbrev e6124 : Expr := (Expr.pi e28 e624)
private abbrev e645 : Expr := (Expr.const 11 [Level.zero])
private abbrev e6135 : Expr := (Expr.fvar 4 e1)
private abbrev e6602 : Expr := (Expr.fvar 2 e1)
private abbrev e6649 : Expr := (Expr.app e32 e6602)
private abbrev e8782 : Expr := (Expr.app e75 e4522)
private abbrev e8793 : Expr := (Expr.fvar 2 e8782)
private abbrev e10741 : Expr := (Expr.fvar 3 e8782)
private abbrev e12659 : Expr := (Expr.fvar 7 e1)
private abbrev e12678 : Expr := (Expr.app e32 e12659)
private abbrev e13267 : Expr := (Expr.pi e8782 e9)
private abbrev e15037 : Expr := (Expr.pi e4940 e13267)
private abbrev e4971 : Expr := (Expr.fvar 2 e4940)
private abbrev e333 : Expr := (Expr.app e75 e7)
private abbrev e2381 : Expr := (Expr.pi e333 e9)
private abbrev e15035 : Expr := (Expr.pi e4940 e2381)
private abbrev e15036 : Expr := (Expr.pi e1 e15035)
private abbrev e2529 : Expr := (Expr.pi e333 e2381)
private abbrev e2530 : Expr := (Expr.pi e1 e2529)
private abbrev e2531 : Expr := (Expr.pi e1 e2530)
private abbrev e15073 : Expr := (Expr.app e75 e6602)
private abbrev e2532 : Expr := (Expr.app e75 e612)
private abbrev e15038 : Expr := (Expr.fvar 0 e2531)
private abbrev e15100 : Expr := (Expr.pi e8782 e2381)
private abbrev e15101 : Expr := (Expr.pi e1 e15100)
private abbrev e15064 : Expr := (Expr.app e15038 e4522)
private abbrev e15102 : Expr := (Expr.pi e2532 e9)
private abbrev e15103 : Expr := (Expr.pi e8782 e15102)
private abbrev e15090 : Expr := (Expr.app e15064 e612)
private abbrev e15095 : Expr := (Expr.app e15090 e8793)
private abbrev e15098 : Expr := (Expr.fvar 3 e2532)
private abbrev e15099 : Expr := (Expr.app e15095 e15098)
private abbrev e15096 : Expr := (Expr.app e15095 e5)
private abbrev e15097 : Expr := (Expr.pi e2532 e15096)
private abbrev e15091 : Expr := (Expr.app e15090 e7)
private abbrev e15092 : Expr := (Expr.app e15091 e5)
private abbrev e15093 : Expr := (Expr.pi e2532 e15092)
private abbrev e15094 : Expr := (Expr.pi e8782 e15093)
private abbrev e330 : Expr := (Expr.app e75 e5)
private abbrev e15039 : Expr := (Expr.app e15038 e8)
private abbrev e15040 : Expr := (Expr.app e15039 e612)
private abbrev e15041 : Expr := (Expr.app e15040 e7)
private abbrev e15042 : Expr := (Expr.app e15041 e5)
private abbrev e15043 : Expr := (Expr.pi e2532 e15042)
private abbrev e15044 : Expr := (Expr.pi e330 e15043)
private abbrev e15045 : Expr := (Expr.pi e1 e15044)
private abbrev e15111 : Expr := (Expr.app e75 e6649)
private abbrev e15122 : Expr := (Expr.pi e15111 e9)
private abbrev e15123 : Expr := (Expr.pi e8782 e15122)
private abbrev e15112 : Expr := (Expr.app e15064 e6649)
private abbrev e15117 : Expr := (Expr.app e15112 e10741)
private abbrev e15120 : Expr := (Expr.fvar 4 e15111)
private abbrev e15121 : Expr := (Expr.app e15117 e15120)
private abbrev e15118 : Expr := (Expr.app e15117 e5)
private abbrev e15119 : Expr := (Expr.pi e15111 e15118)
private abbrev e15113 : Expr := (Expr.app e15112 e7)
private abbrev e15114 : Expr := (Expr.app e15113 e5)
private abbrev e15115 : Expr := (Expr.pi e15111 e15114)
private abbrev e15116 : Expr := (Expr.pi e8782 e15115)
private abbrev e33 : Expr := (Expr.app e32 e7)
private abbrev e2540 : Expr := (Expr.app e75 e33)
private abbrev e100 : Expr := (Expr.app e32 e8)
private abbrev e15105 : Expr := (Expr.app e15064 e100)
private abbrev e15106 : Expr := (Expr.app e15105 e7)
private abbrev e15107 : Expr := (Expr.app e15106 e5)
private abbrev e15108 : Expr := (Expr.pi e2540 e15107)
private abbrev e15109 : Expr := (Expr.pi e8782 e15108)
private abbrev e15110 : Expr := (Expr.pi e1 e15109)
private abbrev e15046 : Expr := (Expr.app e15038 e127)
private abbrev e15047 : Expr := (Expr.app e15046 e100)
private abbrev e15048 : Expr := (Expr.app e15047 e7)
private abbrev e15049 : Expr := (Expr.app e15048 e5)
private abbrev e15050 : Expr := (Expr.pi e2540 e15049)
private abbrev e15051 : Expr := (Expr.pi e333 e15050)
private abbrev e15052 : Expr := (Expr.pi e1 e15051)
private abbrev e15053 : Expr := (Expr.pi e1 e15052)
private abbrev e15125 : Expr := (Expr.pi e15073 e9)
private abbrev e15126 : Expr := (Expr.pi e8782 e15125)
private abbrev e15074 : Expr := (Expr.app e15064 e6602)
private abbrev e15081 : Expr := (Expr.app e15074 e10741)
private abbrev e15086 : Expr := (Expr.fvar 4 e15073)
private abbrev e15087 : Expr := (Expr.app e15081 e15086)
private abbrev e15088 : Expr := (Expr.pi e15053 e15087)
private abbrev e15124 : Expr := (Expr.fvar 5 e15053)
private abbrev e15089 : Expr := (Expr.pi e15045 e15088)
private abbrev e15104 : Expr := (Expr.fvar 5 e15045)
private abbrev e15082 : Expr := (Expr.app e15081 e8)
private abbrev e15083 : Expr := (Expr.pi e15053 e15082)
private abbrev e15084 : Expr := (Expr.pi e15045 e15083)
private abbrev e15085 : Expr := (Expr.pi e15073 e15084)
private abbrev e15075 : Expr := (Expr.app e15074 e127)
private abbrev e15076 : Expr := (Expr.app e15075 e8)
private abbrev e15077 : Expr := (Expr.pi e15053 e15076)
private abbrev e15078 : Expr := (Expr.pi e15045 e15077)
private abbrev e15079 : Expr := (Expr.pi e15073 e15078)
private abbrev e15080 : Expr := (Expr.pi e8782 e15079)
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e15065 : Expr := (Expr.app e15064 e132)
private abbrev e15066 : Expr := (Expr.app e15065 e127)
private abbrev e15067 : Expr := (Expr.app e15066 e8)
private abbrev e15068 : Expr := (Expr.pi e15053 e15067)
private abbrev e15069 : Expr := (Expr.pi e15045 e15068)
private abbrev e15070 : Expr := (Expr.pi e333 e15069)
private abbrev e15071 : Expr := (Expr.pi e8782 e15070)
private abbrev e15072 : Expr := (Expr.pi e1 e15071)
private abbrev e169 : Expr := (Expr.bvar 5)
private abbrev e15054 : Expr := (Expr.app e15038 e169)
private abbrev e15055 : Expr := (Expr.app e15054 e132)
private abbrev e15056 : Expr := (Expr.app e15055 e127)
private abbrev e15057 : Expr := (Expr.app e15056 e8)
private abbrev e15058 : Expr := (Expr.pi e15053 e15057)
private abbrev e15059 : Expr := (Expr.pi e15045 e15058)
private abbrev e15060 : Expr := (Expr.pi e333 e15059)
private abbrev e15061 : Expr := (Expr.pi e333 e15060)
private abbrev e15062 : Expr := (Expr.pi e1 e15061)
private abbrev e15063 : Expr := (Expr.pi e1 e15062)
private abbrev e291 : Expr := (Expr.bvar 7)
private abbrev e2533 : Expr := (Expr.app e291 e8)
private abbrev e2534 : Expr := (Expr.app e2533 e612)
private abbrev e2535 : Expr := (Expr.app e2534 e7)
private abbrev e2536 : Expr := (Expr.app e2535 e5)
private abbrev e2537 : Expr := (Expr.pi e2532 e2536)
private abbrev e2538 : Expr := (Expr.pi e330 e2537)
private abbrev e2539 : Expr := (Expr.pi e1 e2538)
private abbrev e298 : Expr := (Expr.bvar 9)
private abbrev e2541 : Expr := (Expr.app e298 e127)
private abbrev e2542 : Expr := (Expr.app e2541 e100)
private abbrev e2543 : Expr := (Expr.app e2542 e7)
private abbrev e2544 : Expr := (Expr.app e2543 e5)
private abbrev e2545 : Expr := (Expr.pi e2540 e2544)
private abbrev e2546 : Expr := (Expr.pi e333 e2545)
private abbrev e2547 : Expr := (Expr.pi e1 e2546)
private abbrev e2548 : Expr := (Expr.pi e1 e2547)
private abbrev e286 : Expr := (Expr.bvar 6)
private abbrev e2549 : Expr := (Expr.app e286 e169)
private abbrev e2550 : Expr := (Expr.app e2549 e132)
private abbrev e2551 : Expr := (Expr.app e2550 e127)
private abbrev e2552 : Expr := (Expr.app e2551 e8)
private abbrev e2553 : Expr := (Expr.pi e2548 e2552)
private abbrev e2554 : Expr := (Expr.pi e2539 e2553)
private abbrev e2555 : Expr := (Expr.pi e333 e2554)
private abbrev e2556 : Expr := (Expr.pi e333 e2555)
private abbrev e2557 : Expr := (Expr.pi e1 e2556)
private abbrev e2558 : Expr := (Expr.pi e1 e2557)
private abbrev e2559 : Expr := (Expr.pi e2531 e2558)
private abbrev e15214 : Expr := (Expr.app e75 e6135)
private abbrev e15221 : Expr := (Expr.pi e15214 e9)
private abbrev e15222 : Expr := (Expr.pi e8782 e15221)
private abbrev e15215 : Expr := (Expr.app e15064 e6135)
private abbrev e15216 : Expr := (Expr.app e15215 e10741)
private abbrev e15219 : Expr := (Expr.fvar 5 e15214)
private abbrev e15220 : Expr := (Expr.app e15216 e15219)
private abbrev e15217 : Expr := (Expr.app e15216 e5)
private abbrev e15218 : Expr := (Expr.pi e15214 e15217)
private abbrev e15144 : Expr := (Expr.app e15064 e7)
private abbrev e15175 : Expr := (Expr.app e15144 e10741)
private abbrev e15176 : Expr := (Expr.app e15175 e5)
private abbrev e15177 : Expr := (Expr.pi e330 e15176)
private abbrev e15178 : Expr := (Expr.lam e1 e15177)
private abbrev e15223 : Expr := (Expr.app e15178 e612)
private abbrev e15224 : Expr := (Expr.app e15178 e76)
private abbrev e15225 : Expr := (Expr.pi e1 e15224)
private abbrev e15226 : Expr := (Expr.app e15178 e8)
private abbrev e15227 : Expr := (Expr.pi e15225 e15226)
private abbrev e15228 : Expr := (Expr.pi e15223 e15227)
private abbrev e15229 : Expr := (Expr.pi e1 e15228)
private abbrev e15179 : Expr := (Expr.app e645 e15178)
private abbrev e15230 : Expr := (Expr.app e15178 e6602)
private abbrev e15231 : Expr := (Expr.pi e15225 e15230)
private abbrev e15232 : Expr := (Expr.pi e15223 e15231)
private abbrev e15180 : Expr := (Expr.app e15179 e6602)
private abbrev e15197 : Expr := (Expr.app e15104 e4522)
private abbrev e15235 : Expr := (Expr.app e15090 e10741)
private abbrev e15236 : Expr := (Expr.app e15235 e5)
private abbrev e15237 : Expr := (Expr.pi e2532 e15236)
private abbrev e15198 : Expr := (Expr.app e15197 e10741)
private abbrev e15233 : Expr := (Expr.fvar 6 e2532)
private abbrev e15238 : Expr := (Expr.app e15235 e15233)
private abbrev e15234 : Expr := (Expr.app e15198 e15233)
private abbrev e15199 : Expr := (Expr.app e15198 e5)
private abbrev e15200 : Expr := (Expr.lam e2532 e15199)
private abbrev e15201 : Expr := (Expr.app e15180 e15200)
private abbrev e15239 : Expr := (Expr.app e75 e12678)
private abbrev e15205 : Expr := (Expr.fvar 6 e15053)
private abbrev e15206 : Expr := (Expr.app e15205 e4522)
private abbrev e15246 : Expr := (Expr.app e15064 e12678)
private abbrev e15247 : Expr := (Expr.app e15246 e7)
private abbrev e15248 : Expr := (Expr.app e15247 e5)
private abbrev e15249 : Expr := (Expr.pi e15239 e15248)
private abbrev e15250 : Expr := (Expr.pi e8782 e15249)
private abbrev e15240 : Expr := (Expr.app e15206 e12659)
private abbrev e15251 : Expr := (Expr.app e15246 e10741)
private abbrev e15252 : Expr := (Expr.app e15251 e5)
private abbrev e15253 : Expr := (Expr.pi e15239 e15252)
private abbrev e15241 : Expr := (Expr.app e15240 e10741)
private abbrev e15244 : Expr := (Expr.fvar 8 e15239)
private abbrev e15254 : Expr := (Expr.app e15251 e15244)
private abbrev e15245 : Expr := (Expr.app e15241 e15244)
private abbrev e15242 : Expr := (Expr.app e15241 e5)
private abbrev e15243 : Expr := (Expr.lam e15239 e15242)
private abbrev e77 : Expr := (Expr.app e75 e76)
private abbrev e15255 : Expr := (Expr.app e15064 e33)
private abbrev e15256 : Expr := (Expr.app e15255 e10741)
private abbrev e15257 : Expr := (Expr.app e15256 e5)
private abbrev e15258 : Expr := (Expr.pi e77 e15257)
private abbrev e15259 : Expr := (Expr.pi e1 e15258)
private abbrev e15207 : Expr := (Expr.app e15206 e7)
private abbrev e15208 : Expr := (Expr.app e15207 e10741)
private abbrev e15209 : Expr := (Expr.app e15208 e5)
private abbrev e15210 : Expr := (Expr.lam e77 e15209)
private abbrev e15211 : Expr := (Expr.lam e1 e15210)
private abbrev e6137 : Expr := (Expr.app e32 e6135)
private abbrev e15260 : Expr := (Expr.app e75 e6137)
private abbrev e15261 : Expr := (Expr.app e15064 e6137)
private abbrev e15262 : Expr := (Expr.app e15261 e10741)
private abbrev e15263 : Expr := (Expr.app e15262 e5)
private abbrev e15264 : Expr := (Expr.pi e15260 e15263)
private abbrev e15265 : Expr := (Expr.app e15178 e6137)
private abbrev e15212 : Expr := (Expr.app e15201 e15211)
private abbrev e15266 : Expr := (Expr.app e15081 e5)
private abbrev e15267 : Expr := (Expr.pi e15073 e15266)
private abbrev e15213 : Expr := (Expr.app e15212 e15086)
private abbrev e14015 : Expr := (Expr.app e8 e4522)
private abbrev e15155 : Expr := (Expr.app e14015 e7)
private abbrev e15185 : Expr := (Expr.app e15155 e10741)
private abbrev e15186 : Expr := (Expr.app e15185 e5)
private abbrev e15187 : Expr := (Expr.lam e77 e15186)
private abbrev e15188 : Expr := (Expr.lam e1 e15187)
private abbrev e15202 : Expr := (Expr.app e15201 e15188)
private abbrev e15203 : Expr := (Expr.app e15202 e15086)
private abbrev e15204 : Expr := (Expr.lam e15053 e15203)
private abbrev e15181 : Expr := (Expr.app e14015 e10741)
private abbrev e15182 : Expr := (Expr.app e15181 e5)
private abbrev e15183 : Expr := (Expr.lam e2532 e15182)
private abbrev e15184 : Expr := (Expr.app e15180 e15183)
private abbrev e15189 : Expr := (Expr.app e15184 e15188)
private abbrev e15194 : Expr := (Expr.app e15189 e15086)
private abbrev e15195 : Expr := (Expr.lam e15053 e15194)
private abbrev e15196 : Expr := (Expr.lam e15045 e15195)
private abbrev e15190 : Expr := (Expr.app e15189 e8)
private abbrev e15191 : Expr := (Expr.lam e15053 e15190)
private abbrev e15192 : Expr := (Expr.lam e15045 e15191)
private abbrev e15193 : Expr := (Expr.lam e15073 e15192)
private abbrev e15145 : Expr := (Expr.app e15144 e169)
private abbrev e15146 : Expr := (Expr.app e15145 e5)
private abbrev e15147 : Expr := (Expr.pi e330 e15146)
private abbrev e15148 : Expr := (Expr.lam e1 e15147)
private abbrev e15149 : Expr := (Expr.app e645 e15148)
private abbrev e15167 : Expr := (Expr.app e15149 e6602)
private abbrev e15151 : Expr := (Expr.app e14015 e132)
private abbrev e15152 : Expr := (Expr.app e15151 e5)
private abbrev e15153 : Expr := (Expr.lam e2532 e15152)
private abbrev e15168 : Expr := (Expr.app e15167 e15153)
private abbrev e15156 : Expr := (Expr.app e15155 e169)
private abbrev e15157 : Expr := (Expr.app e15156 e5)
private abbrev e15158 : Expr := (Expr.lam e77 e15157)
private abbrev e15159 : Expr := (Expr.lam e1 e15158)
private abbrev e15169 : Expr := (Expr.app e15168 e15159)
private abbrev e15170 : Expr := (Expr.app e15169 e8)
private abbrev e15171 : Expr := (Expr.lam e15053 e15170)
private abbrev e15172 : Expr := (Expr.lam e15045 e15171)
private abbrev e15173 : Expr := (Expr.lam e15073 e15172)
private abbrev e15174 : Expr := (Expr.lam e8782 e15173)
private abbrev e15150 : Expr := (Expr.app e15149 e132)
private abbrev e15154 : Expr := (Expr.app e15150 e15153)
private abbrev e15160 : Expr := (Expr.app e15154 e15159)
private abbrev e15161 : Expr := (Expr.app e15160 e8)
private abbrev e15162 : Expr := (Expr.lam e15053 e15161)
private abbrev e15163 : Expr := (Expr.lam e15045 e15162)
private abbrev e15164 : Expr := (Expr.lam e333 e15163)
private abbrev e15165 : Expr := (Expr.lam e8782 e15164)
private abbrev e15166 : Expr := (Expr.lam e1 e15165)
private abbrev e15127 : Expr := (Expr.app e15038 e291)
private abbrev e15128 : Expr := (Expr.app e15127 e7)
private abbrev e15129 : Expr := (Expr.app e15128 e169)
private abbrev e15130 : Expr := (Expr.app e15129 e5)
private abbrev e15131 : Expr := (Expr.pi e330 e15130)
private abbrev e15132 : Expr := (Expr.lam e1 e15131)
private abbrev e15133 : Expr := (Expr.app e645 e15132)
private abbrev e15134 : Expr := (Expr.app e15133 e132)
private abbrev e2568 : Expr := (Expr.app e8 e286)
private abbrev e2569 : Expr := (Expr.app e2568 e132)
private abbrev e2570 : Expr := (Expr.app e2569 e5)
private abbrev e2571 : Expr := (Expr.lam e2532 e2570)
private abbrev e15135 : Expr := (Expr.app e15134 e2571)
private abbrev e2573 : Expr := (Expr.app e8 e291)
private abbrev e2574 : Expr := (Expr.app e2573 e7)
private abbrev e2575 : Expr := (Expr.app e2574 e169)
private abbrev e2576 : Expr := (Expr.app e2575 e5)
private abbrev e2577 : Expr := (Expr.lam e77 e2576)
private abbrev e2578 : Expr := (Expr.lam e1 e2577)
private abbrev e15136 : Expr := (Expr.app e15135 e2578)
private abbrev e15137 : Expr := (Expr.app e15136 e8)
private abbrev e15138 : Expr := (Expr.lam e15053 e15137)
private abbrev e15139 : Expr := (Expr.lam e15045 e15138)
private abbrev e15140 : Expr := (Expr.lam e333 e15139)
private abbrev e15141 : Expr := (Expr.lam e333 e15140)
private abbrev e15142 : Expr := (Expr.lam e1 e15141)
private abbrev e15143 : Expr := (Expr.lam e1 e15142)
private abbrev e293 : Expr := (Expr.bvar 8)
private abbrev e2560 : Expr := (Expr.app e293 e291)
private abbrev e2561 : Expr := (Expr.app e2560 e7)
private abbrev e2562 : Expr := (Expr.app e2561 e169)
private abbrev e2563 : Expr := (Expr.app e2562 e5)
private abbrev e2564 : Expr := (Expr.pi e330 e2563)
private abbrev e2565 : Expr := (Expr.lam e1 e2564)
private abbrev e2566 : Expr := (Expr.app e645 e2565)
private abbrev e2567 : Expr := (Expr.app e2566 e132)
private abbrev e2572 : Expr := (Expr.app e2567 e2571)
private abbrev e2579 : Expr := (Expr.app e2572 e2578)
private abbrev e2580 : Expr := (Expr.app e2579 e8)
private abbrev e2581 : Expr := (Expr.lam e2548 e2580)
private abbrev e2582 : Expr := (Expr.lam e2539 e2581)
private abbrev e2583 : Expr := (Expr.lam e333 e2582)
private abbrev e2584 : Expr := (Expr.lam e333 e2583)
private abbrev e2585 : Expr := (Expr.lam e1 e2584)
private abbrev e2586 : Expr := (Expr.lam e1 e2585)
private abbrev e2587 : Expr := (Expr.lam e2531 e2586)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 79 1 e13 0
  c4 : G.1.constType 80 0 e20 0
  c8 : G.1.constType 2 0 e31 0
  c9 : G.1.constType 31 1 e49 0
  c11 : G.1.constType 32 0 e61 0
  c51 : G.1.constType 1 0 e1 0
  c52 : G.1.constType 11 1 e625 0
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true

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

private theorem h221 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h659 (s : Reads G) : Core.Check G.1 G.2 e4522 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h1900 (s : Reads G) : Core.Check G.1 G.2 e4940 e9 :=
  baseFull (.check_app e75 e4352 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5059 (s : Reads G) : Core.Check G.1 G.2 e612 e1 :=
  baseFull (.check_const 1 0 0 [] e1 e1 rfl s.c51 (by lv) ⟨by decide, by decide⟩)

private theorem h5123 (s : Reads G) : Core.Check G.1 G.2 e645 e6124 :=
  baseFull (.check_const 11 1 0 [Level.zero] e625 e6124 rfl s.c52 (by lv) ⟨by decide, by decide⟩)

private theorem h5172 (s : Reads G) : Core.Check G.1 G.2 e6135 e1 :=
  baseFull (.check_fvar 4 e1 ⟨by decide, by decide⟩)

private theorem h6604 (s : Reads G) : Core.Check G.1 G.2 e6602 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h6731 (s : Reads G) : Core.Check G.1 G.2 e6649 e1 :=
  baseFull (.check_app e32 e6602 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12419 (s : Reads G) : Core.Check G.1 G.2 e8782 e9 :=
  baseFull (.check_app e75 e4522 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12465 (s : Reads G) : Core.Check G.1 G.2 e8793 e8782 :=
  baseFull (.check_fvar 2 e8782 ⟨by decide, by decide⟩)

private theorem h19270 (s : Reads G) : Core.Check G.1 G.2 e10741 e8782 :=
  baseFull (.check_fvar 3 e8782 ⟨by decide, by decide⟩)

private theorem h21495 (s : Reads G) : Core.Check G.1 G.2 e12659 e1 :=
  baseFull (.check_fvar 7 e1 ⟨by decide, by decide⟩)

private theorem h21555 (s : Reads G) : Core.Check G.1 G.2 e12678 e1 :=
  baseFull (.check_app e32 e12659 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h21495 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12659] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28410 (s : Reads G) : Core.Check G.1 G.2 e13267 e0 :=
  baseFull (.check_pi e8782 e9 e9 e9 e0 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8793] rfl e9 0 (by decide)) (h12419 s) (.inl rfl) (h221 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28411 (s : Reads G) : Core.Check G.1 G.2 e15037 e0 :=
  baseFull (.check_pi e4940 e13267 e13267 e9 e0 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4971] rfl e13267 0 (by decide)) (h1900 s) (.inl rfl) (h28410 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28412 (s : Reads G) : Core.Check G.1 G.2 e15036 e0 :=
  baseFull (.check_pi e1 e15035 e15037 e0 e0 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e15035 0 (by decide)) (h1 s) (.inl rfl) (h28411 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28413 (s : Reads G) : Core.Check G.1 G.2 e2531 e0 :=
  baseFull (.check_pi e1 e2530 e15036 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e2530 0 (by decide)) (h1 s) (.inl rfl) (h28412 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28506 (s : Reads G) : Core.Check G.1 G.2 e15073 e9 :=
  baseFull (.check_app e75 e6602 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28529 (s : Reads G) : Core.Check G.1 G.2 e2532 e9 :=
  baseFull (.check_app e75 e612 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28534 (s : Reads G) : Core.Check G.1 G.2 e15038 e2531 :=
  baseFull (.check_fvar 0 e2531 ⟨by decide, by decide⟩)

private theorem h28538 (s : Reads G) : Core.Check G.1 G.2 e15064 e15101 :=
  baseFull (.check_app e15038 e4522 e2531 e1 e2530 e1 e15101 (h28534 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e2530 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28544 (s : Reads G) : Core.Check G.1 G.2 e15090 e15103 :=
  baseFull (.check_app e15064 e612 e15101 e1 e15100 e1 e15103 (h28538 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e15100 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28546 (s : Reads G) : Core.Check G.1 G.2 e15095 e15102 :=
  baseFull (.check_app e15090 e8793 e15103 e8782 e15102 e8782 e15102 (h28544 s) (.inl rfl) (h12465 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8793] rfl e15102 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28547 (s : Reads G) : Core.Check G.1 G.2 e15098 e2532 :=
  baseFull (.check_fvar 3 e2532 ⟨by decide, by decide⟩)

private theorem h28549 (s : Reads G) : Core.Check G.1 G.2 e15099 e9 :=
  baseFull (.check_app e15095 e15098 e15102 e2532 e9 e2532 e9 (h28546 s) (.inl rfl) (h28547 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15098] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28550 (s : Reads G) : Core.Check G.1 G.2 e15097 e9 :=
  baseFull (.check_pi e2532 e15096 e15099 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e15098] rfl e15096 0 (by decide)) (h28529 s) (.inl rfl) (h28549 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28551 (s : Reads G) : Core.Check G.1 G.2 e15094 e9 :=
  baseFull (.check_pi e8782 e15093 e15097 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8793] rfl e15093 0 (by decide)) (h12419 s) (.inl rfl) (h28550 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28552 (s : Reads G) : Core.Check G.1 G.2 e15045 e9 :=
  baseFull (.check_pi e1 e15044 e15094 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e15044 0 (by decide)) (h1 s) (.inl rfl) (h28551 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28581 (s : Reads G) : Core.Check G.1 G.2 e15111 e9 :=
  baseFull (.check_app e75 e6649 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h6731 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6649] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28593 (s : Reads G) : Core.Check G.1 G.2 e15112 e15123 :=
  baseFull (.check_app e15064 e6649 e15101 e1 e15100 e1 e15123 (h28538 s) (.inl rfl) (h6731 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6649] rfl e15100 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28595 (s : Reads G) : Core.Check G.1 G.2 e15117 e15122 :=
  baseFull (.check_app e15112 e10741 e15123 e8782 e15122 e8782 e15122 (h28593 s) (.inl rfl) (h19270 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10741] rfl e15122 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28596 (s : Reads G) : Core.Check G.1 G.2 e15120 e15111 :=
  baseFull (.check_fvar 4 e15111 ⟨by decide, by decide⟩)

private theorem h28598 (s : Reads G) : Core.Check G.1 G.2 e15121 e9 :=
  baseFull (.check_app e15117 e15120 e15122 e15111 e9 e15111 e9 (h28595 s) (.inl rfl) (h28596 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15120] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28599 (s : Reads G) : Core.Check G.1 G.2 e15119 e9 :=
  baseFull (.check_pi e15111 e15118 e15121 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e15120] rfl e15118 0 (by decide)) (h28581 s) (.inl rfl) (h28598 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28600 (s : Reads G) : Core.Check G.1 G.2 e15116 e9 :=
  baseFull (.check_pi e8782 e15115 e15119 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e10741] rfl e15115 0 (by decide)) (h12419 s) (.inl rfl) (h28599 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28601 (s : Reads G) : Core.Check G.1 G.2 e15110 e9 :=
  baseFull (.check_pi e1 e15109 e15116 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6602] rfl e15109 0 (by decide)) (h1 s) (.inl rfl) (h28600 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28602 (s : Reads G) : Core.Check G.1 G.2 e15053 e9 :=
  baseFull (.check_pi e1 e15052 e15110 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e15052 0 (by decide)) (h1 s) (.inl rfl) (h28601 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28607 (s : Reads G) : Core.Check G.1 G.2 e15074 e15126 :=
  baseFull (.check_app e15064 e6602 e15101 e1 e15100 e1 e15126 (h28538 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e15100 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28609 (s : Reads G) : Core.Check G.1 G.2 e15081 e15125 :=
  baseFull (.check_app e15074 e10741 e15126 e8782 e15125 e8782 e15125 (h28607 s) (.inl rfl) (h19270 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10741] rfl e15125 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28610 (s : Reads G) : Core.Check G.1 G.2 e15086 e15073 :=
  baseFull (.check_fvar 4 e15073 ⟨by decide, by decide⟩)

private theorem h28612 (s : Reads G) : Core.Check G.1 G.2 e15087 e9 :=
  baseFull (.check_app e15081 e15086 e15125 e15073 e9 e15073 e9 (h28609 s) (.inl rfl) (h28610 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15086] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28613 (s : Reads G) : Core.Check G.1 G.2 e15088 e9 :=
  baseFull (.check_pi e15053 e15087 e15087 e9 e9 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e15124] rfl e15087 0 (by decide)) (h28602 s) (.inl rfl) (h28612 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28614 (s : Reads G) : Core.Check G.1 G.2 e15089 e9 :=
  baseFull (.check_pi e15045 e15088 e15088 e9 e9 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e15104] rfl e15088 0 (by decide)) (h28552 s) (.inl rfl) (h28613 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28615 (s : Reads G) : Core.Check G.1 G.2 e15085 e9 :=
  baseFull (.check_pi e15073 e15084 e15089 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e15086] rfl e15084 0 (by decide)) (h28506 s) (.inl rfl) (h28614 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28616 (s : Reads G) : Core.Check G.1 G.2 e15080 e9 :=
  baseFull (.check_pi e8782 e15079 e15085 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e10741] rfl e15079 0 (by decide)) (h12419 s) (.inl rfl) (h28615 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28617 (s : Reads G) : Core.Check G.1 G.2 e15072 e9 :=
  baseFull (.check_pi e1 e15071 e15080 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6602] rfl e15071 0 (by decide)) (h1 s) (.inl rfl) (h28616 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28618 (s : Reads G) : Core.Check G.1 G.2 e15063 e9 :=
  baseFull (.check_pi e1 e15062 e15072 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e15062 0 (by decide)) (h1 s) (.inl rfl) (h28617 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28619 (s : Reads G) : Core.Check G.1 G.2 e2559 e9 :=
  baseFull (.check_pi e2531 e2558 e15063 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e15038] rfl e2558 0 (by decide)) (h28413 s) (.inl rfl) (h28618 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28769 (s : Reads G) : Core.Check G.1 G.2 e15214 e9 :=
  baseFull (.check_app e75 e6135 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h5172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6135] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28779 (s : Reads G) : Core.Check G.1 G.2 e15215 e15222 :=
  baseFull (.check_app e15064 e6135 e15101 e1 e15100 e1 e15222 (h28538 s) (.inl rfl) (h5172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6135] rfl e15100 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28781 (s : Reads G) : Core.Check G.1 G.2 e15216 e15221 :=
  baseFull (.check_app e15215 e10741 e15222 e8782 e15221 e8782 e15221 (h28779 s) (.inl rfl) (h19270 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10741] rfl e15221 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28782 (s : Reads G) : Core.Check G.1 G.2 e15219 e15214 :=
  baseFull (.check_fvar 5 e15214 ⟨by decide, by decide⟩)

private theorem h28784 (s : Reads G) : Core.Check G.1 G.2 e15220 e9 :=
  baseFull (.check_app e15216 e15219 e15221 e15214 e9 e15214 e9 (h28781 s) (.inl rfl) (h28782 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15219] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28785 (s : Reads G) : Core.Check G.1 G.2 e15218 e9 :=
  baseFull (.check_pi e15214 e15217 e15220 e9 e9 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e15219] rfl e15217 0 (by decide)) (h28769 s) (.inl rfl) (h28784 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28786 (s : Reads G) : Core.Check G.1 G.2 e15178 e28 :=
  baseFull (.check_lam e1 e15177 e15218 e9 e9 e0 4 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6135] rfl e15177 0 (by decide)) (h1 s) (.inl rfl) (h28785 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28802 (s : Reads G) : Core.Check G.1 G.2 e15179 e15229 :=
  baseFull (.check_app e645 e15178 e6124 e28 e624 e28 e15229 (h5123 s) (.inl rfl) (h28786 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15178] rfl e624 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28809 (s : Reads G) : Core.Check G.1 G.2 e15180 e15232 :=
  baseFull (.check_app e15179 e6602 e15229 e1 e15228 e1 e15232 (h28802 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e15228 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28814 (s : Reads G) : Core.Check G.1 G.2 e15104 e15045 :=
  baseFull (.check_fvar 5 e15045 ⟨by decide, by decide⟩)

private theorem h28815 (s : Reads G) : Core.Check G.1 G.2 e15197 e15094 :=
  baseFull (.check_app e15104 e4522 e15045 e1 e15044 e1 e15094 (h28814 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e15044 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28821 (s : Reads G) : Core.Check G.1 G.2 e15198 e15237 :=
  baseFull (.check_app e15197 e10741 e15094 e8782 e15093 e8782 e15237 (h28815 s) (.inl rfl) (h19270 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10741] rfl e15093 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28822 (s : Reads G) : Core.Check G.1 G.2 e15233 e2532 :=
  baseFull (.check_fvar 6 e2532 ⟨by decide, by decide⟩)

private theorem h28825 (s : Reads G) : Core.Check G.1 G.2 e15234 e15238 :=
  baseFull (.check_app e15198 e15233 e15237 e2532 e15236 e2532 e15238 (h28821 s) (.inl rfl) (h28822 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15233] rfl e15236 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28829 (s : Reads G) : Core.Check G.1 G.2 e15200 e15237 :=
  baseFull (.check_lam e2532 e15199 e15234 e15238 e15236 e9 6 Level.zero (by decide) (by exact plugCorrect [e15233] rfl e15199 0 (by decide)) (h28529 s) (.inl rfl) (h28825 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28838 (s : Reads G) : Core.Red G.1 G.2 e15223 e15237 :=
  baseFull (.red_beta e1 e15177 e612 e15237 (by exact plugCorrect [e612] rfl e15177 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28841 (s : Reads G) : Core.DefEq G.1 G.2 e15223 e15237 true :=
  baseFull (.defeq_red e15223 e15237 e15237 true true false (h28838 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e15237 [] (Spine.spine_head e15237 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28842 (s : Reads G) : Core.DefEq G.1 G.2 e15237 e15223 true :=
  baseFull (.defeq_symm e15237 e15223 true true (h28841 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28844 (s : Reads G) : Core.Check G.1 G.2 e15201 e15231 :=
  baseFull (.check_app e15180 e15200 e15232 e15223 e15231 e15237 e15231 (h28809 s) (.inl rfl) (h28829 s) (fun _ => h28842 s) (by exact plugCorrect [e15200] rfl e15231 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28853 (s : Reads G) : Core.Check G.1 G.2 e15239 e9 :=
  baseFull (.check_app e75 e12678 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h21555 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12678] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28858 (s : Reads G) : Core.Check G.1 G.2 e15205 e15053 :=
  baseFull (.check_fvar 6 e15053 ⟨by decide, by decide⟩)

private theorem h28859 (s : Reads G) : Core.Check G.1 G.2 e15206 e15110 :=
  baseFull (.check_app e15205 e4522 e15053 e1 e15052 e1 e15110 (h28858 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e15052 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28871 (s : Reads G) : Core.Check G.1 G.2 e15240 e15250 :=
  baseFull (.check_app e15206 e12659 e15110 e1 e15109 e1 e15250 (h28859 s) (.inl rfl) (h21495 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12659] rfl e15109 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28877 (s : Reads G) : Core.Check G.1 G.2 e15241 e15253 :=
  baseFull (.check_app e15240 e10741 e15250 e8782 e15249 e8782 e15253 (h28871 s) (.inl rfl) (h19270 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10741] rfl e15249 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28878 (s : Reads G) : Core.Check G.1 G.2 e15244 e15239 :=
  baseFull (.check_fvar 8 e15239 ⟨by decide, by decide⟩)

private theorem h28881 (s : Reads G) : Core.Check G.1 G.2 e15245 e15254 :=
  baseFull (.check_app e15241 e15244 e15253 e15239 e15252 e15239 e15254 (h28877 s) (.inl rfl) (h28878 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15244] rfl e15252 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28885 (s : Reads G) : Core.Check G.1 G.2 e15243 e15253 :=
  baseFull (.check_lam e15239 e15242 e15245 e15254 e15252 e9 8 Level.zero (by decide) (by exact plugCorrect [e15244] rfl e15242 0 (by decide)) (h28853 s) (.inl rfl) (h28881 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28895 (s : Reads G) : Core.Check G.1 G.2 e15211 e15259 :=
  baseFull (.check_lam e1 e15210 e15243 e15253 e15258 e0 7 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12659] rfl e15210 0 (by decide)) (h1 s) (.inl rfl) (h28885 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28912 (s : Reads G) : Core.Red G.1 G.2 e15265 e15264 :=
  baseFull (.red_beta e1 e15177 e6137 e15264 (by exact plugCorrect [e6137] rfl e15177 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28915 (s : Reads G) : Core.DefEq G.1 G.2 e15265 e15264 true :=
  baseFull (.defeq_red e15265 e15264 e15264 true true false (h28912 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e15264 [] (Spine.spine_head e15264 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28916 (s : Reads G) : Core.DefEq G.1 G.2 e15264 e15265 true :=
  baseFull (.defeq_symm e15264 e15265 true true (h28915 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h28917 (s : Reads G) : Core.DefEq G.1 G.2 e15259 e15225 true :=
  baseFull (.defeq_pi e1 e1 e15258 e15224 e15264 e15265 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6135] rfl e15258 0 (by decide)) (by exact plugCorrect [e6135] rfl e15224 0 (by decide)) (fun _ => h28916 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h28919 (s : Reads G) : Core.Check G.1 G.2 e15212 e15230 :=
  baseFull (.check_app e15201 e15211 e15231 e15225 e15230 e15259 e15230 (h28844 s) (.inl rfl) (h28895 s) (fun _ => h28917 s) (by exact plugCorrect [e15211] rfl e15230 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28928 (s : Reads G) : Core.Red G.1 G.2 e15230 e15267 :=
  baseFull (.red_beta e1 e15177 e6602 e15267 (by exact plugCorrect [e6602] rfl e15177 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28932 (s : Reads G) : Core.Check G.1 G.2 e15213 e15087 :=
  baseFull (.check_app e15212 e15086 e15230 e15073 e15266 e15073 e15087 (h28919 s) (.inr (h28928 s)) (h28610 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15086] rfl e15266 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28934 (s : Reads G) : Core.Check G.1 G.2 e15204 e15088 :=
  baseFull (.check_lam e15053 e15203 e15213 e15087 e15087 e9 6 Level.zero (by decide) (by exact plugCorrect [e15205] rfl e15203 0 (by decide)) (h28602 s) (.inl rfl) (h28932 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28936 (s : Reads G) : Core.Check G.1 G.2 e15196 e15089 :=
  baseFull (.check_lam e15045 e15195 e15204 e15088 e15088 e9 5 Level.zero (by decide) (by exact plugCorrect [e15104] rfl e15195 0 (by decide)) (h28552 s) (.inl rfl) (h28934 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28944 (s : Reads G) : Core.Check G.1 G.2 e15193 e15085 :=
  baseFull (.check_lam e15073 e15192 e15196 e15089 e15084 e9 4 Level.zero (by decide) (by exact plugCorrect [e15086] rfl e15192 0 (by decide)) (h28506 s) (.inl rfl) (h28936 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28956 (s : Reads G) : Core.Check G.1 G.2 e15174 e15080 :=
  baseFull (.check_lam e8782 e15173 e15193 e15085 e15079 e9 3 Level.zero (by decide) (by exact plugCorrect [e10741] rfl e15173 0 (by decide)) (h12419 s) (.inl rfl) (h28944 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28973 (s : Reads G) : Core.Check G.1 G.2 e15166 e15072 :=
  baseFull (.check_lam e1 e15165 e15174 e15080 e15071 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6602] rfl e15165 0 (by decide)) (h1 s) (.inl rfl) (h28956 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h28991 (s : Reads G) : Core.Check G.1 G.2 e15143 e15063 :=
  baseFull (.check_lam e1 e15142 e15166 e15072 e15062 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e15142 0 (by decide)) (h1 s) (.inl rfl) (h28973 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29043 (s : Reads G) : Core.Check G.1 G.2 e2587 e2559 :=
  baseFull (.check_lam e2531 e2586 e15143 e15063 e2558 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e15038] rfl e2586 0 (by decide)) (h28413 s) (.inl rfl) (h28991 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e2559
def declValue : Expr := e2587
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "mul_pos") "match_1_1"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h28619 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h29043 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 11 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "casesOn")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 1 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1103).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1103)) := by decide

end VLean.TermAdmission.StringReal_privateInitPrelude0NatMul_posMatch_1_1
