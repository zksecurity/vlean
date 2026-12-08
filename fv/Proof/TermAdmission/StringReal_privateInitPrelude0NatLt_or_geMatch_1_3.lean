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

namespace VLean.TermAdmission.StringReal_privateInitPrelude0NatLt_or_geMatch_1_3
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
private abbrev e88 : Expr := (Expr.const 71 [Level.zero])
private abbrev e89 : Expr := (Expr.app e88 e1)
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
private abbrev e79 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e80 : Expr := (Expr.app e79 e5)
private abbrev e81 : Expr := (Expr.pi e80 e11)
private abbrev e82 : Expr := (Expr.pi e2 e81)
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
private abbrev e96 : Expr := (Expr.const 75 [])
private abbrev e4522 : Expr := (Expr.fvar 1 e1)
private abbrev e5229 : Expr := (Expr.app e41 e4352)
private abbrev e531 : Expr := (Expr.const 1115 [])
private abbrev e6180 : Expr := (Expr.app e5229 e4522)
private abbrev e6181 : Expr := (Expr.app e467 e6180)
private abbrev e4381 : Expr := (Expr.app e88 e5)
private abbrev e4541 : Expr := (Expr.pi e4381 e11)
private abbrev e4542 : Expr := (Expr.pi e0 e4541)
private abbrev e661 : Expr := (Expr.const 1117 [Level.zero])
private abbrev e4543 : Expr := (Expr.pi e89 e29)
private abbrev e662 : Expr := (Expr.app e661 e1)
private abbrev e663 : Expr := (Expr.app e662 e96)
private abbrev e6152 : Expr := (Expr.app e663 e4352)
private abbrev e6182 : Expr := (Expr.app e6152 e4522)
private abbrev e6183 : Expr := (Expr.app e6181 e6182)
private abbrev e6184 : Expr := (Expr.pi e6183 e9)
private abbrev e6199 : Expr := (Expr.fvar 2 e6183)
private abbrev e6200 : Expr := (Expr.fvar 2 e6184)
private abbrev e6216 : Expr := (Expr.app e6181 e7)
private abbrev e6217 : Expr := (Expr.pi e6180 e6216)
private abbrev e6218 : Expr := (Expr.pi e9 e6217)
private abbrev e6185 : Expr := (Expr.app e476 e6180)
private abbrev e6219 : Expr := (Expr.pi e6180 e6183)
private abbrev e6186 : Expr := (Expr.app e6185 e6182)
private abbrev e6213 : Expr := (Expr.fvar 3 e6180)
private abbrev e6214 : Expr := (Expr.app e6186 e6213)
private abbrev e6215 : Expr := (Expr.app e6200 e6214)
private abbrev e6187 : Expr := (Expr.app e6186 e5)
private abbrev e6201 : Expr := (Expr.app e6200 e6187)
private abbrev e6202 : Expr := (Expr.pi e6180 e6201)
private abbrev e6224 : Expr := (Expr.pi e5 e6216)
private abbrev e6225 : Expr := (Expr.pi e9 e6224)
private abbrev e6190 : Expr := (Expr.app e485 e6180)
private abbrev e6226 : Expr := (Expr.pi e6182 e6183)
private abbrev e6191 : Expr := (Expr.app e6190 e6182)
private abbrev e6221 : Expr := (Expr.fvar 3 e6182)
private abbrev e6222 : Expr := (Expr.app e6191 e6221)
private abbrev e6223 : Expr := (Expr.app e6200 e6222)
private abbrev e6192 : Expr := (Expr.app e6191 e5)
private abbrev e6203 : Expr := (Expr.app e6200 e6192)
private abbrev e6204 : Expr := (Expr.pi e6182 e6203)
private abbrev e6209 : Expr := (Expr.fvar 3 e6183)
private abbrev e6210 : Expr := (Expr.app e6200 e6209)
private abbrev e6211 : Expr := (Expr.pi e6204 e6210)
private abbrev e6227 : Expr := (Expr.fvar 4 e6204)
private abbrev e6212 : Expr := (Expr.pi e6202 e6211)
private abbrev e6220 : Expr := (Expr.fvar 4 e6202)
private abbrev e6205 : Expr := (Expr.app e6200 e8)
private abbrev e6206 : Expr := (Expr.pi e6204 e6205)
private abbrev e6207 : Expr := (Expr.pi e6202 e6206)
private abbrev e6208 : Expr := (Expr.pi e6183 e6207)
private abbrev e6188 : Expr := (Expr.app e8 e6187)
private abbrev e6189 : Expr := (Expr.pi e6180 e6188)
private abbrev e6193 : Expr := (Expr.app e127 e6192)
private abbrev e6194 : Expr := (Expr.pi e6182 e6193)
private abbrev e6195 : Expr := (Expr.pi e6194 e147)
private abbrev e6196 : Expr := (Expr.pi e6189 e6195)
private abbrev e6197 : Expr := (Expr.pi e6183 e6196)
private abbrev e6198 : Expr := (Expr.pi e6184 e6197)
private abbrev e6150 : Expr := (Expr.app e5229 e5)
private abbrev e6151 : Expr := (Expr.app e467 e6150)
private abbrev e6153 : Expr := (Expr.app e6152 e5)
private abbrev e6154 : Expr := (Expr.app e6151 e6153)
private abbrev e6155 : Expr := (Expr.pi e6154 e9)
private abbrev e6156 : Expr := (Expr.app e5229 e7)
private abbrev e6157 : Expr := (Expr.app e467 e6156)
private abbrev e6158 : Expr := (Expr.app e6152 e7)
private abbrev e6159 : Expr := (Expr.app e6157 e6158)
private abbrev e6160 : Expr := (Expr.app e5229 e8)
private abbrev e6161 : Expr := (Expr.app e5229 e127)
private abbrev e6162 : Expr := (Expr.app e476 e6161)
private abbrev e6163 : Expr := (Expr.app e6152 e127)
private abbrev e6164 : Expr := (Expr.app e6162 e6163)
private abbrev e6165 : Expr := (Expr.app e6164 e5)
private abbrev e6166 : Expr := (Expr.app e8 e6165)
private abbrev e6167 : Expr := (Expr.pi e6160 e6166)
private abbrev e6168 : Expr := (Expr.app e5229 e132)
private abbrev e6169 : Expr := (Expr.app e485 e6168)
private abbrev e6170 : Expr := (Expr.app e6152 e132)
private abbrev e6171 : Expr := (Expr.app e6169 e6170)
private abbrev e6172 : Expr := (Expr.app e6171 e5)
private abbrev e6173 : Expr := (Expr.app e127 e6172)
private abbrev e6174 : Expr := (Expr.pi e6163 e6173)
private abbrev e6175 : Expr := (Expr.pi e6174 e147)
private abbrev e6176 : Expr := (Expr.pi e6167 e6175)
private abbrev e6177 : Expr := (Expr.pi e6159 e6176)
private abbrev e6178 : Expr := (Expr.pi e6155 e6177)
private abbrev e6179 : Expr := (Expr.pi e1 e6178)
private abbrev e658 : Expr := (Expr.app e41 e7)
private abbrev e659 : Expr := (Expr.app e658 e5)
private abbrev e660 : Expr := (Expr.app e467 e659)
private abbrev e664 : Expr := (Expr.app e663 e7)
private abbrev e665 : Expr := (Expr.app e664 e5)
private abbrev e666 : Expr := (Expr.app e660 e665)
private abbrev e667 : Expr := (Expr.pi e666 e9)
private abbrev e668 : Expr := (Expr.app e41 e8)
private abbrev e669 : Expr := (Expr.app e668 e7)
private abbrev e670 : Expr := (Expr.app e467 e669)
private abbrev e671 : Expr := (Expr.app e663 e8)
private abbrev e672 : Expr := (Expr.app e671 e7)
private abbrev e673 : Expr := (Expr.app e670 e672)
private abbrev e674 : Expr := (Expr.app e41 e127)
private abbrev e675 : Expr := (Expr.app e674 e8)
private abbrev e676 : Expr := (Expr.app e41 e132)
private abbrev e677 : Expr := (Expr.app e676 e127)
private abbrev e678 : Expr := (Expr.app e476 e677)
private abbrev e679 : Expr := (Expr.app e663 e132)
private abbrev e680 : Expr := (Expr.app e679 e127)
private abbrev e681 : Expr := (Expr.app e678 e680)
private abbrev e682 : Expr := (Expr.app e681 e5)
private abbrev e683 : Expr := (Expr.app e8 e682)
private abbrev e684 : Expr := (Expr.pi e675 e683)
private abbrev e685 : Expr := (Expr.app e41 e169)
private abbrev e686 : Expr := (Expr.app e685 e132)
private abbrev e687 : Expr := (Expr.app e485 e686)
private abbrev e688 : Expr := (Expr.app e663 e169)
private abbrev e689 : Expr := (Expr.app e688 e132)
private abbrev e690 : Expr := (Expr.app e687 e689)
private abbrev e691 : Expr := (Expr.app e690 e5)
private abbrev e692 : Expr := (Expr.app e127 e691)
private abbrev e693 : Expr := (Expr.pi e680 e692)
private abbrev e694 : Expr := (Expr.pi e693 e147)
private abbrev e695 : Expr := (Expr.pi e684 e694)
private abbrev e696 : Expr := (Expr.pi e673 e695)
private abbrev e697 : Expr := (Expr.pi e667 e696)
private abbrev e698 : Expr := (Expr.pi e1 e697)
private abbrev e699 : Expr := (Expr.pi e1 e698)
private abbrev e6280 : Expr := (Expr.app e6181 e5)
private abbrev e6281 : Expr := (Expr.pi e6280 e9)
private abbrev e6282 : Expr := (Expr.app e6185 e127)
private abbrev e6283 : Expr := (Expr.app e6282 e5)
private abbrev e6284 : Expr := (Expr.app e8 e6283)
private abbrev e6285 : Expr := (Expr.pi e6180 e6284)
private abbrev e6286 : Expr := (Expr.app e6190 e132)
private abbrev e6287 : Expr := (Expr.app e6286 e5)
private abbrev e6288 : Expr := (Expr.app e127 e6287)
private abbrev e6289 : Expr := (Expr.pi e127 e6288)
private abbrev e6290 : Expr := (Expr.pi e6289 e147)
private abbrev e6291 : Expr := (Expr.pi e6285 e6290)
private abbrev e6292 : Expr := (Expr.pi e6216 e6291)
private abbrev e6293 : Expr := (Expr.pi e6281 e6292)
private abbrev e6294 : Expr := (Expr.pi e9 e6293)
private abbrev e6244 : Expr := (Expr.app e531 e6180)
private abbrev e6245 : Expr := (Expr.app e6244 e6182)
private abbrev e6257 : Expr := (Expr.app e6200 e5)
private abbrev e6258 : Expr := (Expr.lam e6183 e6257)
private abbrev e6295 : Expr := (Expr.app e6258 e6187)
private abbrev e6296 : Expr := (Expr.pi e6180 e6295)
private abbrev e6297 : Expr := (Expr.app e6258 e6192)
private abbrev e6298 : Expr := (Expr.pi e6182 e6297)
private abbrev e6299 : Expr := (Expr.app e6258 e8)
private abbrev e6300 : Expr := (Expr.pi e6298 e6299)
private abbrev e6301 : Expr := (Expr.pi e6296 e6300)
private abbrev e6302 : Expr := (Expr.pi e6183 e6301)
private abbrev e6259 : Expr := (Expr.app e6245 e6258)
private abbrev e6303 : Expr := (Expr.app e6258 e6209)
private abbrev e6304 : Expr := (Expr.pi e6298 e6303)
private abbrev e6305 : Expr := (Expr.pi e6296 e6304)
private abbrev e6266 : Expr := (Expr.app e6259 e6209)
private abbrev e6306 : Expr := (Expr.fvar 5 e6180)
private abbrev e6308 : Expr := (Expr.app e6186 e6306)
private abbrev e6309 : Expr := (Expr.app e6200 e6308)
private abbrev e6307 : Expr := (Expr.app e6220 e6306)
private abbrev e6271 : Expr := (Expr.app e6220 e5)
private abbrev e6272 : Expr := (Expr.lam e6180 e6271)
private abbrev e6310 : Expr := (Expr.app e6258 e6214)
private abbrev e6273 : Expr := (Expr.app e6266 e6272)
private abbrev e6276 : Expr := (Expr.fvar 5 e6204)
private abbrev e6311 : Expr := (Expr.fvar 6 e6182)
private abbrev e6313 : Expr := (Expr.app e6191 e6311)
private abbrev e6314 : Expr := (Expr.app e6200 e6313)
private abbrev e6312 : Expr := (Expr.app e6276 e6311)
private abbrev e6277 : Expr := (Expr.app e6276 e5)
private abbrev e6278 : Expr := (Expr.lam e6182 e6277)
private abbrev e6315 : Expr := (Expr.app e6258 e6222)
private abbrev e6279 : Expr := (Expr.app e6273 e6278)
private abbrev e6316 : Expr := (Expr.pi e6204 e6303)
private abbrev e521 : Expr := (Expr.app e7 e5)
private abbrev e6251 : Expr := (Expr.lam e6182 e521)
private abbrev e6274 : Expr := (Expr.app e6273 e6251)
private abbrev e6275 : Expr := (Expr.lam e6204 e6274)
private abbrev e6317 : Expr := (Expr.pi e6202 e6316)
private abbrev e228 : Expr := (Expr.app e8 e5)
private abbrev e6249 : Expr := (Expr.lam e6180 e228)
private abbrev e6267 : Expr := (Expr.app e6266 e6249)
private abbrev e6268 : Expr := (Expr.app e6267 e6251)
private abbrev e6269 : Expr := (Expr.lam e6204 e6268)
private abbrev e6270 : Expr := (Expr.lam e6202 e6269)
private abbrev e6318 : Expr := (Expr.pi e6204 e6299)
private abbrev e6319 : Expr := (Expr.pi e6202 e6318)
private abbrev e6320 : Expr := (Expr.pi e6183 e6319)
private abbrev e6260 : Expr := (Expr.app e6259 e8)
private abbrev e6261 : Expr := (Expr.app e6260 e6249)
private abbrev e6262 : Expr := (Expr.app e6261 e6251)
private abbrev e6263 : Expr := (Expr.lam e6204 e6262)
private abbrev e6264 : Expr := (Expr.lam e6202 e6263)
private abbrev e6265 : Expr := (Expr.lam e6183 e6264)
private abbrev e281 : Expr := (Expr.app e132 e5)
private abbrev e6246 : Expr := (Expr.lam e6183 e281)
private abbrev e6321 : Expr := (Expr.app e6246 e8)
private abbrev e6322 : Expr := (Expr.pi e6194 e6321)
private abbrev e6323 : Expr := (Expr.pi e6189 e6322)
private abbrev e6324 : Expr := (Expr.pi e6183 e6323)
private abbrev e6325 : Expr := (Expr.pi e6184 e6324)
private abbrev e6247 : Expr := (Expr.app e6245 e6246)
private abbrev e6248 : Expr := (Expr.app e6247 e8)
private abbrev e6250 : Expr := (Expr.app e6248 e6249)
private abbrev e6252 : Expr := (Expr.app e6250 e6251)
private abbrev e6253 : Expr := (Expr.lam e6194 e6252)
private abbrev e6254 : Expr := (Expr.lam e6189 e6253)
private abbrev e6255 : Expr := (Expr.lam e6183 e6254)
private abbrev e6256 : Expr := (Expr.lam e6184 e6255)
private abbrev e6230 : Expr := (Expr.app e467 e6168)
private abbrev e6231 : Expr := (Expr.app e6230 e6170)
private abbrev e6232 : Expr := (Expr.lam e6231 e281)
private abbrev e6326 : Expr := (Expr.app e6232 e8)
private abbrev e6327 : Expr := (Expr.pi e6174 e6326)
private abbrev e6328 : Expr := (Expr.pi e6167 e6327)
private abbrev e6329 : Expr := (Expr.pi e6159 e6328)
private abbrev e6330 : Expr := (Expr.pi e6155 e6329)
private abbrev e6331 : Expr := (Expr.pi e1 e6330)
private abbrev e6228 : Expr := (Expr.app e531 e6168)
private abbrev e6229 : Expr := (Expr.app e6228 e6170)
private abbrev e6233 : Expr := (Expr.app e6229 e6232)
private abbrev e6234 : Expr := (Expr.app e6233 e8)
private abbrev e6235 : Expr := (Expr.lam e6168 e228)
private abbrev e6236 : Expr := (Expr.app e6234 e6235)
private abbrev e6237 : Expr := (Expr.lam e6170 e521)
private abbrev e6238 : Expr := (Expr.app e6236 e6237)
private abbrev e6239 : Expr := (Expr.lam e6174 e6238)
private abbrev e6240 : Expr := (Expr.lam e6167 e6239)
private abbrev e6241 : Expr := (Expr.lam e6159 e6240)
private abbrev e6242 : Expr := (Expr.lam e6155 e6241)
private abbrev e6243 : Expr := (Expr.lam e1 e6242)
private abbrev e702 : Expr := (Expr.app e467 e686)
private abbrev e703 : Expr := (Expr.app e702 e689)
private abbrev e704 : Expr := (Expr.lam e703 e281)
private abbrev e6332 : Expr := (Expr.app e704 e8)
private abbrev e6333 : Expr := (Expr.pi e693 e6332)
private abbrev e6334 : Expr := (Expr.pi e684 e6333)
private abbrev e6335 : Expr := (Expr.pi e673 e6334)
private abbrev e6336 : Expr := (Expr.pi e667 e6335)
private abbrev e6337 : Expr := (Expr.pi e1 e6336)
private abbrev e6338 : Expr := (Expr.pi e1 e6337)
private abbrev e700 : Expr := (Expr.app e531 e686)
private abbrev e701 : Expr := (Expr.app e700 e689)
private abbrev e705 : Expr := (Expr.app e701 e704)
private abbrev e706 : Expr := (Expr.app e705 e8)
private abbrev e707 : Expr := (Expr.lam e686 e228)
private abbrev e708 : Expr := (Expr.app e706 e707)
private abbrev e709 : Expr := (Expr.lam e689 e521)
private abbrev e710 : Expr := (Expr.app e708 e709)
private abbrev e711 : Expr := (Expr.lam e693 e710)
private abbrev e712 : Expr := (Expr.lam e684 e711)
private abbrev e713 : Expr := (Expr.lam e673 e712)
private abbrev e714 : Expr := (Expr.lam e667 e713)
private abbrev e715 : Expr := (Expr.lam e1 e714)
private abbrev e716 : Expr := (Expr.lam e1 e715)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 79 1 e13 0
  c4 : G.1.constType 80 0 e20 0
  c16 : G.1.constType 75 0 e89 0
  c38 : G.1.constType 1115 0 e496 0
  c39 : G.1.constType 337 0 e466 0
  c40 : G.1.constType 338 0 e475 0
  c41 : G.1.constType 339 0 e484 0
  c48 : G.1.constType 1117 1 e82 0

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

private theorem h656 (s : Reads G) : Core.Check G.1 G.2 e96 e89 :=
  baseFull (.check_const 75 0 0 [] e89 e89 rfl s.c16 (by lv) ⟨by decide, by decide⟩)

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

private theorem h5342 (s : Reads G) : Core.Check G.1 G.2 e6181 e123 :=
  baseFull (.check_app e467 e6180 e466 e9 e123 e9 e123 (h3971 s) (.inl rfl) (h5340 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6180] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5343 (s : Reads G) : Core.Check G.1 G.2 e661 e4542 :=
  baseFull (.check_const 1117 1 0 [Level.zero] e82 e4542 rfl s.c48 (by lv) ⟨by decide, by decide⟩)

private theorem h5344 (s : Reads G) : Core.Check G.1 G.2 e662 e4543 :=
  baseFull (.check_app e661 e1 e4542 e0 e4541 e0 e4543 (h5343 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4541 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5345 (s : Reads G) : Core.Check G.1 G.2 e663 e29 :=
  baseFull (.check_app e662 e96 e4543 e89 e29 e89 e29 (h5344 s) (.inl rfl) (h656 s) (fun h => (h rfl).elim) (by exact plugCorrect [e96] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5346 (s : Reads G) : Core.Check G.1 G.2 e6152 e28 :=
  baseFull (.check_app e663 e4352 e29 e1 e28 e1 e28 (h5345 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5347 (s : Reads G) : Core.Check G.1 G.2 e6182 e9 :=
  baseFull (.check_app e6152 e4522 e28 e1 e9 e1 e9 (h5346 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5349 (s : Reads G) : Core.Check G.1 G.2 e6183 e9 :=
  baseFull (.check_app e6181 e6182 e123 e9 e9 e9 e9 (h5342 s) (.inl rfl) (h5347 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6182] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5351 (s : Reads G) : Core.Check G.1 G.2 e6184 e0 :=
  baseFull (.check_pi e6183 e9 e9 e9 e0 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6199] rfl e9 0 (by decide)) (h5349 s) (.inl rfl) (h221 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h5383 (s : Reads G) : Core.Check G.1 G.2 e6200 e6184 :=
  baseFull (.check_fvar 2 e6184 ⟨by decide, by decide⟩)

private theorem h5394 (s : Reads G) : Core.Check G.1 G.2 e6185 e6218 :=
  baseFull (.check_app e476 e6180 e475 e9 e474 e9 e6218 (h4012 s) (.inl rfl) (h5340 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6180] rfl e474 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5401 (s : Reads G) : Core.Check G.1 G.2 e6186 e6219 :=
  baseFull (.check_app e6185 e6182 e6218 e9 e6217 e9 e6219 (h5394 s) (.inl rfl) (h5347 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6182] rfl e6217 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5402 (s : Reads G) : Core.Check G.1 G.2 e6213 e6180 :=
  baseFull (.check_fvar 3 e6180 ⟨by decide, by decide⟩)

private theorem h5404 (s : Reads G) : Core.Check G.1 G.2 e6214 e6183 :=
  baseFull (.check_app e6186 e6213 e6219 e6180 e6183 e6180 e6183 (h5401 s) (.inl rfl) (h5402 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6213] rfl e6183 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5406 (s : Reads G) : Core.Check G.1 G.2 e6215 e9 :=
  baseFull (.check_app e6200 e6214 e6184 e6183 e9 e6183 e9 (h5383 s) (.inl rfl) (h5404 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6214] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5407 (s : Reads G) : Core.Check G.1 G.2 e6202 e9 :=
  baseFull (.check_pi e6180 e6201 e6215 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6213] rfl e6201 0 (by decide)) (h5340 s) (.inl rfl) (h5406 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h5418 (s : Reads G) : Core.Check G.1 G.2 e6190 e6225 :=
  baseFull (.check_app e485 e6180 e484 e9 e483 e9 e6225 (h4033 s) (.inl rfl) (h5340 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6180] rfl e483 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5421 (s : Reads G) : Core.Check G.1 G.2 e6191 e6226 :=
  baseFull (.check_app e6190 e6182 e6225 e9 e6224 e9 e6226 (h5418 s) (.inl rfl) (h5347 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6182] rfl e6224 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5422 (s : Reads G) : Core.Check G.1 G.2 e6221 e6182 :=
  baseFull (.check_fvar 3 e6182 ⟨by decide, by decide⟩)

private theorem h5424 (s : Reads G) : Core.Check G.1 G.2 e6222 e6183 :=
  baseFull (.check_app e6191 e6221 e6226 e6182 e6183 e6182 e6183 (h5421 s) (.inl rfl) (h5422 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6221] rfl e6183 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5426 (s : Reads G) : Core.Check G.1 G.2 e6223 e9 :=
  baseFull (.check_app e6200 e6222 e6184 e6183 e9 e6183 e9 (h5383 s) (.inl rfl) (h5424 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6222] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5427 (s : Reads G) : Core.Check G.1 G.2 e6204 e9 :=
  baseFull (.check_pi e6182 e6203 e6223 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6221] rfl e6203 0 (by decide)) (h5347 s) (.inl rfl) (h5426 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h5429 (s : Reads G) : Core.Check G.1 G.2 e6209 e6183 :=
  baseFull (.check_fvar 3 e6183 ⟨by decide, by decide⟩)

private theorem h5431 (s : Reads G) : Core.Check G.1 G.2 e6210 e9 :=
  baseFull (.check_app e6200 e6209 e6184 e6183 e9 e6183 e9 (h5383 s) (.inl rfl) (h5429 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6209] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5432 (s : Reads G) : Core.Check G.1 G.2 e6211 e9 :=
  baseFull (.check_pi e6204 e6210 e6210 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6227] rfl e6210 0 (by decide)) (h5427 s) (.inl rfl) (h5431 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h5433 (s : Reads G) : Core.Check G.1 G.2 e6212 e9 :=
  baseFull (.check_pi e6202 e6211 e6211 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6220] rfl e6211 0 (by decide)) (h5407 s) (.inl rfl) (h5432 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h5434 (s : Reads G) : Core.Check G.1 G.2 e6208 e9 :=
  baseFull (.check_pi e6183 e6207 e6212 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6209] rfl e6207 0 (by decide)) (h5349 s) (.inl rfl) (h5433 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h5435 (s : Reads G) : Core.Check G.1 G.2 e6198 e9 :=
  baseFull (.check_pi e6184 e6197 e6208 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6200] rfl e6197 0 (by decide)) (h5351 s) (.inl rfl) (h5434 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h5436 (s : Reads G) : Core.Check G.1 G.2 e6179 e9 :=
  baseFull (.check_pi e1 e6178 e6198 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e6178 0 (by decide)) (h1 s) (.inl rfl) (h5435 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h5437 (s : Reads G) : Core.Check G.1 G.2 e699 e9 :=
  baseFull (.check_pi e1 e698 e6179 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e698 0 (by decide)) (h1 s) (.inl rfl) (h5436 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h5552 (s : Reads G) : Core.Check G.1 G.2 e6244 e6294 :=
  baseFull (.check_app e531 e6180 e496 e9 e495 e9 e6294 (h4383 s) (.inl rfl) (h5340 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6180] rfl e495 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5579 (s : Reads G) : Core.Check G.1 G.2 e6245 e6198 :=
  baseFull (.check_app e6244 e6182 e6294 e9 e6293 e9 e6198 (h5552 s) (.inl rfl) (h5347 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6182] rfl e6293 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5584 (s : Reads G) : Core.Check G.1 G.2 e6258 e6184 :=
  baseFull (.check_lam e6183 e6257 e6210 e9 e9 e9 3 Level.zero (by decide) (by exact plugCorrect [e6209] rfl e6257 0 (by decide)) (h5349 s) (.inl rfl) (h5431 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5602 (s : Reads G) : Core.Check G.1 G.2 e6259 e6302 :=
  baseFull (.check_app e6245 e6258 e6198 e6184 e6197 e6184 e6302 (h5579 s) (.inl rfl) (h5584 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6258] rfl e6197 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5609 (s : Reads G) : Core.Check G.1 G.2 e6266 e6305 :=
  baseFull (.check_app e6259 e6209 e6302 e6183 e6301 e6183 e6305 (h5602 s) (.inl rfl) (h5429 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6209] rfl e6301 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5614 (s : Reads G) : Core.Check G.1 G.2 e6220 e6202 :=
  baseFull (.check_fvar 4 e6202 ⟨by decide, by decide⟩)

private theorem h5615 (s : Reads G) : Core.Check G.1 G.2 e6306 e6180 :=
  baseFull (.check_fvar 5 e6180 ⟨by decide, by decide⟩)

private theorem h5620 (s : Reads G) : Core.Check G.1 G.2 e6307 e6309 :=
  baseFull (.check_app e6220 e6306 e6202 e6180 e6201 e6180 e6309 (h5614 s) (.inl rfl) (h5615 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6306] rfl e6201 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5626 (s : Reads G) : Core.Check G.1 G.2 e6272 e6202 :=
  baseFull (.check_lam e6180 e6271 e6307 e6309 e6201 e9 5 Level.zero (by decide) (by exact plugCorrect [e6306] rfl e6271 0 (by decide)) (h5340 s) (.inl rfl) (h5620 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5633 (s : Reads G) : Core.Red G.1 G.2 e6310 e6215 :=
  baseFull (.red_beta e6183 e6257 e6214 e6215 (by exact plugCorrect [e6214] rfl e6257 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5637 (s : Reads G) : Core.DefEq G.1 G.2 e6310 e6215 true :=
  baseFull (.defeq_red e6310 e6215 e6215 true true false (h5633 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6200 [e6214] (Spine.spine_app _ e6214 _ [] (Spine.spine_head e6200 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5638 (s : Reads G) : Core.DefEq G.1 G.2 e6215 e6310 true :=
  baseFull (.defeq_symm e6215 e6310 true true (h5637 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5639 (s : Reads G) : Core.DefEq G.1 G.2 e6202 e6296 true :=
  baseFull (.defeq_pi e6180 e6180 e6201 e6295 e6215 e6310 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6213] rfl e6201 0 (by decide)) (by exact plugCorrect [e6213] rfl e6295 0 (by decide)) (fun _ => h5638 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h5641 (s : Reads G) : Core.Check G.1 G.2 e6273 e6304 :=
  baseFull (.check_app e6266 e6272 e6305 e6296 e6304 e6202 e6304 (h5609 s) (.inl rfl) (h5626 s) (fun _ => h5639 s) (by exact plugCorrect [e6272] rfl e6304 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5646 (s : Reads G) : Core.Check G.1 G.2 e6276 e6204 :=
  baseFull (.check_fvar 5 e6204 ⟨by decide, by decide⟩)

private theorem h5647 (s : Reads G) : Core.Check G.1 G.2 e6311 e6182 :=
  baseFull (.check_fvar 6 e6182 ⟨by decide, by decide⟩)

private theorem h5652 (s : Reads G) : Core.Check G.1 G.2 e6312 e6314 :=
  baseFull (.check_app e6276 e6311 e6204 e6182 e6203 e6182 e6314 (h5646 s) (.inl rfl) (h5647 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6311] rfl e6203 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5658 (s : Reads G) : Core.Check G.1 G.2 e6278 e6204 :=
  baseFull (.check_lam e6182 e6277 e6312 e6314 e6203 e9 6 Level.zero (by decide) (by exact plugCorrect [e6311] rfl e6277 0 (by decide)) (h5347 s) (.inl rfl) (h5652 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5665 (s : Reads G) : Core.Red G.1 G.2 e6315 e6223 :=
  baseFull (.red_beta e6183 e6257 e6222 e6223 (by exact plugCorrect [e6222] rfl e6257 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5668 (s : Reads G) : Core.DefEq G.1 G.2 e6315 e6223 true :=
  baseFull (.defeq_red e6315 e6223 e6223 true true false (h5665 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6200 [e6222] (Spine.spine_app _ e6222 _ [] (Spine.spine_head e6200 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5669 (s : Reads G) : Core.DefEq G.1 G.2 e6223 e6315 true :=
  baseFull (.defeq_symm e6223 e6315 true true (h5668 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5670 (s : Reads G) : Core.DefEq G.1 G.2 e6204 e6298 true :=
  baseFull (.defeq_pi e6182 e6182 e6203 e6297 e6223 e6315 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6221] rfl e6203 0 (by decide)) (by exact plugCorrect [e6221] rfl e6297 0 (by decide)) (fun _ => h5669 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h5672 (s : Reads G) : Core.Check G.1 G.2 e6279 e6303 :=
  baseFull (.check_app e6273 e6278 e6304 e6298 e6303 e6204 e6303 (h5641 s) (.inl rfl) (h5658 s) (fun _ => h5670 s) (by exact plugCorrect [e6278] rfl e6303 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5674 (s : Reads G) : Core.Check G.1 G.2 e6275 e6316 :=
  baseFull (.check_lam e6204 e6274 e6279 e6303 e6303 e9 5 Level.zero (by decide) (by exact plugCorrect [e6276] rfl e6274 0 (by decide)) (h5427 s) (.inl rfl) (h5672 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5676 (s : Reads G) : Core.Check G.1 G.2 e6270 e6317 :=
  baseFull (.check_lam e6202 e6269 e6275 e6316 e6316 e9 4 Level.zero (by decide) (by exact plugCorrect [e6220] rfl e6269 0 (by decide)) (h5407 s) (.inl rfl) (h5674 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5684 (s : Reads G) : Core.Check G.1 G.2 e6265 e6320 :=
  baseFull (.check_lam e6183 e6264 e6270 e6317 e6319 e9 3 Level.zero (by decide) (by exact plugCorrect [e6209] rfl e6264 0 (by decide)) (h5349 s) (.inl rfl) (h5676 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5706 (s : Reads G) : Core.Check G.1 G.2 e6256 e6325 :=
  baseFull (.check_lam e6184 e6255 e6265 e6320 e6324 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6200] rfl e6255 0 (by decide)) (h5351 s) (.inl rfl) (h5684 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5753 (s : Reads G) : Core.Check G.1 G.2 e6243 e6331 :=
  baseFull (.check_lam e1 e6242 e6256 e6325 e6330 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e6242 0 (by decide)) (h1 s) (.inl rfl) (h5706 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5810 (s : Reads G) : Core.Check G.1 G.2 e716 e6338 :=
  baseFull (.check_lam e1 e715 e6243 e6331 e6337 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e715 0 (by decide)) (h1 s) (.inl rfl) (h5753 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5830 (s : Reads G) : Core.Red G.1 G.2 e6303 e6210 :=
  baseFull (.red_beta e6183 e6257 e6209 e6210 (by exact plugCorrect [e6209] rfl e6257 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5833 (s : Reads G) : Core.DefEq G.1 G.2 e6303 e6210 true :=
  baseFull (.defeq_red e6303 e6210 e6210 true true false (h5830 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6200 [e6209] (Spine.spine_app _ e6209 _ [] (Spine.spine_head e6200 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5834 (s : Reads G) : Core.DefEq G.1 G.2 e6316 e6211 true :=
  baseFull (.defeq_pi e6204 e6204 e6303 e6210 e6303 e6210 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6227] rfl e6303 0 (by decide)) (by exact plugCorrect [e6227] rfl e6210 0 (by decide)) (fun _ => h5833 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h5835 (s : Reads G) : Core.DefEq G.1 G.2 e6317 e6212 true :=
  baseFull (.defeq_pi e6202 e6202 e6316 e6211 e6316 e6211 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6220] rfl e6316 0 (by decide)) (by exact plugCorrect [e6220] rfl e6211 0 (by decide)) (fun _ => h5834 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h5836 (s : Reads G) : Core.DefEq G.1 G.2 e6320 e6208 true :=
  baseFull (.defeq_pi e6183 e6183 e6319 e6207 e6317 e6212 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6209] rfl e6319 0 (by decide)) (by exact plugCorrect [e6209] rfl e6207 0 (by decide)) (fun _ => h5835 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h5837 (s : Reads G) : Core.DefEq G.1 G.2 e6325 e6198 true :=
  baseFull (.defeq_pi e6184 e6184 e6324 e6197 e6320 e6208 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6200] rfl e6324 0 (by decide)) (by exact plugCorrect [e6200] rfl e6197 0 (by decide)) (fun _ => h5836 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h5838 (s : Reads G) : Core.DefEq G.1 G.2 e6331 e6179 true :=
  baseFull (.defeq_pi e1 e1 e6330 e6178 e6325 e6198 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e6330 0 (by decide)) (by exact plugCorrect [e4522] rfl e6178 0 (by decide)) (fun _ => h5837 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h5839 (s : Reads G) : Core.DefEq G.1 G.2 e6338 e699 true :=
  baseFull (.defeq_pi e1 e1 e6337 e698 e6331 e6179 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e6337 0 (by decide)) (by exact plugCorrect [e4352] rfl e698 0 (by decide)) (fun _ => h5838 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e699
def declValue : Expr := e716
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "lt_or_ge") "match_1_3"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h5437 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h5810 s,.inr (relax (h5839 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 1117 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "GE") "ge")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 337 => (ConLeche.Name.str .anonymous "Or")
  | 1115 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "casesOn")
  | 338 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "inl")
  | 339 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "inr")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1123).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1123)) := by decide

end VLean.TermAdmission.StringReal_privateInitPrelude0NatLt_or_geMatch_1_3
