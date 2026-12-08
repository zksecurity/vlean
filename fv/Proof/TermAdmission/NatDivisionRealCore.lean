/- Eq and Bool helpers used by the exported division proofs.
   Replay terms come from the recorded typing and reduction rows.
   The final example in each namespace checks its source type and value. -/
import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatBoolDispatchAt
import Spec.ArithmeticCertificate.Data

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofEqCasesOn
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
private abbrev e13 : Expr := (Expr.sort (Level.param 1))
private abbrev e14 : Expr := (Expr.const 170 [(Level.param 1)])
private abbrev e15 : Expr := (Expr.bvar 2)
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
private abbrev e26 : Expr := (Expr.bvar 3)
private abbrev e27 : Expr := (Expr.bvar 4)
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
private abbrev e320 : Expr := (Expr.sort (Level.succ (Level.param 1)))
private abbrev e2295 : Expr := (Expr.fvar 0 e13)
private abbrev e2216 : Expr := (Expr.pi e13 e5)
private abbrev e2326 : Expr := (Expr.pi e2295 e3)
private abbrev e2327 : Expr := (Expr.pi e2295 e2326)
private abbrev e2296 : Expr := (Expr.app e14 e2295)
private abbrev e2311 : Expr := (Expr.fvar 1 e2295)
private abbrev e2312 : Expr := (Expr.app e2296 e2311)
private abbrev e2323 : Expr := (Expr.fvar 2 e2295)
private abbrev e2324 : Expr := (Expr.app e2312 e2323)
private abbrev e2325 : Expr := (Expr.pi e2324 e0)
private abbrev e2328 : Expr := (Expr.fvar 3 e2324)
private abbrev e2329 : Expr := (Expr.sort (Level.max (Level.param 1) (Level.succ (Level.param 0))))
private abbrev e2313 : Expr := (Expr.app e2312 e1)
private abbrev e2314 : Expr := (Expr.pi e2313 e0)
private abbrev e2315 : Expr := (Expr.pi e2295 e2314)
private abbrev e2330 : Expr := (Expr.fvar 2 e2315)
private abbrev e2338 : Expr := (Expr.app e2312 e2311)
private abbrev e2339 : Expr := (Expr.pi e2338 e0)
private abbrev e2331 : Expr := (Expr.app e2330 e2311)
private abbrev e2237 : Expr := (Expr.app e14 e2)
private abbrev e2238 : Expr := (Expr.app e2237 e1)
private abbrev e2239 : Expr := (Expr.app e2238 e1)
private abbrev e2240 : Expr := (Expr.pi e1 e2239)
private abbrev e2241 : Expr := (Expr.pi e13 e2240)
private abbrev e2340 : Expr := (Expr.app e2296 e1)
private abbrev e2341 : Expr := (Expr.app e2340 e1)
private abbrev e2342 : Expr := (Expr.pi e2295 e2341)
private abbrev e2301 : Expr := (Expr.app e22 e2295)
private abbrev e2317 : Expr := (Expr.app e2301 e2311)
private abbrev e2332 : Expr := (Expr.app e2331 e2317)
private abbrev e2344 : Expr := (Expr.fvar 3 e2295)
private abbrev e2345 : Expr := (Expr.app e2312 e2344)
private abbrev e2351 : Expr := (Expr.pi e2345 e0)
private abbrev e2346 : Expr := (Expr.app e2330 e2344)
private abbrev e2349 : Expr := (Expr.fvar 4 e2345)
private abbrev e2350 : Expr := (Expr.app e2346 e2349)
private abbrev e5316 : Expr := (Expr.pi e2332 e2350)
private abbrev e5317 : Expr := (Expr.fvar 5 e2332)
private abbrev e5313 : Expr := (Expr.app e2346 e2)
private abbrev e5314 : Expr := (Expr.pi e2332 e5313)
private abbrev e5315 : Expr := (Expr.pi e2345 e5314)
private abbrev e2352 : Expr := (Expr.sort (Level.imax (Level.param 1) (Level.param 0)))
private abbrev e5308 : Expr := (Expr.app e2330 e15)
private abbrev e5309 : Expr := (Expr.app e5308 e2)
private abbrev e5310 : Expr := (Expr.pi e2332 e5309)
private abbrev e5311 : Expr := (Expr.pi e2313 e5310)
private abbrev e5312 : Expr := (Expr.pi e2295 e5311)
private abbrev e5318 : Expr := (Expr.sort (Level.imax (Level.max (Level.param 1) (Level.succ (Level.param 0))) (Level.imax (Level.param 1) (Level.param 0))))
private abbrev e5302 : Expr := (Expr.app e15 e2311)
private abbrev e5303 : Expr := (Expr.app e5302 e2317)
private abbrev e184 : Expr := (Expr.app e26 e15)
private abbrev e894 : Expr := (Expr.app e184 e2)
private abbrev e5304 : Expr := (Expr.pi e5303 e894)
private abbrev e5305 : Expr := (Expr.pi e2313 e5304)
private abbrev e5306 : Expr := (Expr.pi e2295 e5305)
private abbrev e5307 : Expr := (Expr.pi e2315 e5306)
private abbrev e5319 : Expr := (Expr.sort (Level.imax (Level.param 1) (Level.imax (Level.max (Level.param 1) (Level.succ (Level.param 0))) (Level.imax (Level.param 1) (Level.param 0)))))
private abbrev e2297 : Expr := (Expr.app e2296 e2)
private abbrev e2298 : Expr := (Expr.app e2297 e1)
private abbrev e2299 : Expr := (Expr.pi e2298 e0)
private abbrev e2300 : Expr := (Expr.pi e2295 e2299)
private abbrev e5293 : Expr := (Expr.app e2296 e15)
private abbrev e5294 : Expr := (Expr.app e5293 e1)
private abbrev e816 : Expr := (Expr.app e15 e26)
private abbrev e5295 : Expr := (Expr.app e2301 e26)
private abbrev e5296 : Expr := (Expr.app e816 e5295)
private abbrev e5297 : Expr := (Expr.pi e5296 e894)
private abbrev e5298 : Expr := (Expr.pi e5294 e5297)
private abbrev e5299 : Expr := (Expr.pi e2295 e5298)
private abbrev e5300 : Expr := (Expr.pi e2300 e5299)
private abbrev e5301 : Expr := (Expr.pi e2295 e5300)
private abbrev e5320 : Expr := (Expr.sort (Level.imax (Level.succ (Level.param 1)) (Level.imax (Level.param 1) (Level.imax (Level.max (Level.param 1) (Level.succ (Level.param 0))) (Level.imax (Level.param 1) (Level.param 0))))))
private abbrev e888 : Expr := (Expr.app e14 e26)
private abbrev e889 : Expr := (Expr.app e888 e15)
private abbrev e890 : Expr := (Expr.app e889 e1)
private abbrev e891 : Expr := (Expr.app e22 e27)
private abbrev e892 : Expr := (Expr.app e891 e26)
private abbrev e893 : Expr := (Expr.app e816 e892)
private abbrev e895 : Expr := (Expr.pi e893 e894)
private abbrev e896 : Expr := (Expr.pi e890 e895)
private abbrev e897 : Expr := (Expr.pi e15 e896)
private abbrev e898 : Expr := (Expr.pi e20 e897)
private abbrev e899 : Expr := (Expr.pi e1 e898)
private abbrev e900 : Expr := (Expr.pi e13 e899)
private abbrev e901 : Expr := (Expr.const 172 [(Level.param 0),(Level.param 1)])
private abbrev e2302 : Expr := (Expr.app e2301 e2)
private abbrev e2303 : Expr := (Expr.app e21 e2302)
private abbrev e2304 : Expr := (Expr.app e2296 e26)
private abbrev e2305 : Expr := (Expr.app e2304 e1)
private abbrev e2306 : Expr := (Expr.pi e2305 e32)
private abbrev e2307 : Expr := (Expr.pi e2295 e2306)
private abbrev e2308 : Expr := (Expr.pi e2303 e2307)
private abbrev e2309 : Expr := (Expr.pi e2300 e2308)
private abbrev e2310 : Expr := (Expr.pi e2295 e2309)
private abbrev e5321 : Expr := (Expr.app e901 e2295)
private abbrev e2316 : Expr := (Expr.app e1 e2311)
private abbrev e2318 : Expr := (Expr.app e2316 e2317)
private abbrev e2319 : Expr := (Expr.pi e2313 e32)
private abbrev e2320 : Expr := (Expr.pi e2295 e2319)
private abbrev e2321 : Expr := (Expr.pi e2318 e2320)
private abbrev e2322 : Expr := (Expr.pi e2315 e2321)
private abbrev e5332 : Expr := (Expr.app e5321 e2311)
private abbrev e2333 : Expr := (Expr.app e2330 e2)
private abbrev e2334 : Expr := (Expr.app e2333 e1)
private abbrev e2335 : Expr := (Expr.pi e2313 e2334)
private abbrev e2336 : Expr := (Expr.pi e2295 e2335)
private abbrev e2337 : Expr := (Expr.pi e2332 e2336)
private abbrev e5341 : Expr := (Expr.app e5332 e2330)
private abbrev e5354 : Expr := (Expr.app e5341 e5317)
private abbrev e2347 : Expr := (Expr.app e2346 e1)
private abbrev e2348 : Expr := (Expr.pi e2345 e2347)
private abbrev e5355 : Expr := (Expr.app e5354 e2344)
private abbrev e5356 : Expr := (Expr.app e5355 e2349)
private abbrev e5342 : Expr := (Expr.app e5341 e1)
private abbrev e5348 : Expr := (Expr.app e5342 e2344)
private abbrev e5352 : Expr := (Expr.app e5348 e2349)
private abbrev e5353 : Expr := (Expr.lam e2332 e5352)
private abbrev e5349 : Expr := (Expr.app e5348 e2)
private abbrev e5350 : Expr := (Expr.lam e2332 e5349)
private abbrev e5351 : Expr := (Expr.lam e2345 e5350)
private abbrev e5343 : Expr := (Expr.app e5342 e15)
private abbrev e5344 : Expr := (Expr.app e5343 e2)
private abbrev e5345 : Expr := (Expr.lam e2332 e5344)
private abbrev e5346 : Expr := (Expr.lam e2313 e5345)
private abbrev e5347 : Expr := (Expr.lam e2295 e5346)
private abbrev e5333 : Expr := (Expr.app e5332 e26)
private abbrev e5334 : Expr := (Expr.app e5333 e1)
private abbrev e5335 : Expr := (Expr.app e5334 e15)
private abbrev e5336 : Expr := (Expr.app e5335 e2)
private abbrev e5337 : Expr := (Expr.lam e5303 e5336)
private abbrev e5338 : Expr := (Expr.lam e2313 e5337)
private abbrev e5339 : Expr := (Expr.lam e2295 e5338)
private abbrev e5340 : Expr := (Expr.lam e2315 e5339)
private abbrev e5322 : Expr := (Expr.app e5321 e27)
private abbrev e5323 : Expr := (Expr.app e5322 e26)
private abbrev e5324 : Expr := (Expr.app e5323 e1)
private abbrev e5325 : Expr := (Expr.app e5324 e15)
private abbrev e5326 : Expr := (Expr.app e5325 e2)
private abbrev e5327 : Expr := (Expr.lam e5296 e5326)
private abbrev e5328 : Expr := (Expr.lam e5294 e5327)
private abbrev e5329 : Expr := (Expr.lam e2295 e5328)
private abbrev e5330 : Expr := (Expr.lam e2300 e5329)
private abbrev e5331 : Expr := (Expr.lam e2295 e5330)
private abbrev e210 : Expr := (Expr.bvar 5)
private abbrev e902 : Expr := (Expr.app e901 e210)
private abbrev e903 : Expr := (Expr.app e902 e27)
private abbrev e904 : Expr := (Expr.app e903 e26)
private abbrev e905 : Expr := (Expr.app e904 e1)
private abbrev e906 : Expr := (Expr.app e905 e15)
private abbrev e907 : Expr := (Expr.app e906 e2)
private abbrev e908 : Expr := (Expr.lam e893 e907)
private abbrev e909 : Expr := (Expr.lam e890 e908)
private abbrev e910 : Expr := (Expr.lam e15 e909)
private abbrev e911 : Expr := (Expr.lam e20 e910)
private abbrev e912 : Expr := (Expr.lam e1 e911)
private abbrev e913 : Expr := (Expr.lam e13 e912)

structure Reads (G : Context) : Prop where
  c0 : G.1.constType 170 1 e6 0
  c1 : G.1.constType 171 1 e12 0
  c2 : G.1.constType 172 2 e38 0

private theorem h7 (s : Reads G) : Core.Check G.1 G.2 e0 e311 :=
  baseFull (.check_sort (Level.param 0) ⟨by decide, by decide⟩)

private theorem h286 (s : Reads G) : Core.Check G.1 G.2 e13 e320 :=
  baseFull (.check_sort (Level.param 1) ⟨by decide, by decide⟩)

private theorem h319 (s : Reads G) : Core.Check G.1 G.2 e2295 e13 :=
  baseFull (.check_fvar 0 e13 ⟨by decide, by decide⟩)

private theorem h355 (s : Reads G) : Core.Check G.1 G.2 e14 e2216 :=
  baseFull (.check_const 170 1 0 [(Level.param 1)] e6 e2216 rfl s.c0 (by lv) ⟨by decide, by decide⟩)

private theorem h359 (s : Reads G) : Core.Check G.1 G.2 e2296 e2327 :=
  baseFull (.check_app e14 e2295 e2216 e13 e5 e13 e2327 (h355 s) (.inl rfl) (h319 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2295] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h360 (s : Reads G) : Core.Check G.1 G.2 e2311 e2295 :=
  baseFull (.check_fvar 1 e2295 ⟨by decide, by decide⟩)

private theorem h362 (s : Reads G) : Core.Check G.1 G.2 e2312 e2326 :=
  baseFull (.check_app e2296 e2311 e2327 e2295 e2326 e2295 e2326 (h359 s) (.inl rfl) (h360 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2311] rfl e2326 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h363 (s : Reads G) : Core.Check G.1 G.2 e2323 e2295 :=
  baseFull (.check_fvar 2 e2295 ⟨by decide, by decide⟩)

private theorem h365 (s : Reads G) : Core.Check G.1 G.2 e2324 e3 :=
  baseFull (.check_app e2312 e2323 e2326 e2295 e3 e2295 e3 (h362 s) (.inl rfl) (h363 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2323] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h369 (s : Reads G) : Core.Check G.1 G.2 e2325 e311 :=
  baseFull (.check_pi e2324 e0 e0 e3 e311 3 Level.zero (Level.succ (Level.param 0)) (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e2328] rfl e0 0 (by decide)) (h365 s) (.inl rfl) (h7 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h374 (s : Reads G) : Core.Check G.1 G.2 e2315 e2329 :=
  baseFull (.check_pi e2295 e2314 e2325 e13 e311 2 (Level.param 1) (Level.succ (Level.param 0)) (Level.max (Level.param 1) (Level.succ (Level.param 0))) (by decide) (by exact plugCorrect [e2323] rfl e2314 0 (by decide)) (h319 s) (.inl rfl) (h369 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h391 (s : Reads G) : Core.Check G.1 G.2 e2330 e2315 :=
  baseFull (.check_fvar 2 e2315 ⟨by decide, by decide⟩)

private theorem h397 (s : Reads G) : Core.Check G.1 G.2 e2331 e2339 :=
  baseFull (.check_app e2330 e2311 e2315 e2295 e2314 e2295 e2339 (h391 s) (.inl rfl) (h360 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2311] rfl e2314 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h408 (s : Reads G) : Core.Check G.1 G.2 e22 e2241 :=
  baseFull (.check_const 171 1 0 [(Level.param 1)] e12 e2241 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h415 (s : Reads G) : Core.Check G.1 G.2 e2301 e2342 :=
  baseFull (.check_app e22 e2295 e2241 e13 e2240 e13 e2342 (h408 s) (.inl rfl) (h319 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2295] rfl e2240 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h419 (s : Reads G) : Core.Check G.1 G.2 e2317 e2338 :=
  baseFull (.check_app e2301 e2311 e2342 e2295 e2341 e2295 e2338 (h415 s) (.inl rfl) (h360 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2311] rfl e2341 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h421 (s : Reads G) : Core.Check G.1 G.2 e2332 e0 :=
  baseFull (.check_app e2331 e2317 e2339 e2338 e0 e2338 e0 (h397 s) (.inl rfl) (h419 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2317] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h433 (s : Reads G) : Core.Check G.1 G.2 e2344 e2295 :=
  baseFull (.check_fvar 3 e2295 ⟨by decide, by decide⟩)

private theorem h435 (s : Reads G) : Core.Check G.1 G.2 e2345 e3 :=
  baseFull (.check_app e2312 e2344 e2326 e2295 e3 e2295 e3 (h362 s) (.inl rfl) (h433 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2344] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h442 (s : Reads G) : Core.Check G.1 G.2 e2346 e2351 :=
  baseFull (.check_app e2330 e2344 e2315 e2295 e2314 e2295 e2351 (h391 s) (.inl rfl) (h433 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2344] rfl e2314 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h443 (s : Reads G) : Core.Check G.1 G.2 e2349 e2345 :=
  baseFull (.check_fvar 4 e2345 ⟨by decide, by decide⟩)

private theorem h445 (s : Reads G) : Core.Check G.1 G.2 e2350 e0 :=
  baseFull (.check_app e2346 e2349 e2351 e2345 e0 e2345 e0 (h442 s) (.inl rfl) (h443 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2349] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11029 (s : Reads G) : Core.Check G.1 G.2 e5316 e0 :=
  baseFull (.check_pi e2332 e2350 e2350 e0 e0 5 (Level.param 0) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e5317] rfl e2350 0 (by decide)) (h421 s) (.inl rfl) (h445 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h11030 (s : Reads G) : Core.Check G.1 G.2 e5315 e0 :=
  baseFull (.check_pi e2345 e5314 e5316 e3 e0 4 Level.zero (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e2349] rfl e5314 0 (by decide)) (h435 s) (.inl rfl) (h11029 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h11031 (s : Reads G) : Core.Check G.1 G.2 e5312 e2352 :=
  baseFull (.check_pi e2295 e5311 e5315 e13 e0 3 (Level.param 1) (Level.param 0) (Level.imax (Level.param 1) (Level.param 0)) (by decide) (by exact plugCorrect [e2344] rfl e5311 0 (by decide)) (h319 s) (.inl rfl) (h11030 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h11034 (s : Reads G) : Core.Check G.1 G.2 e5307 e5318 :=
  baseFull (.check_pi e2315 e5306 e5312 e2329 e2352 2 (Level.max (Level.param 1) (Level.succ (Level.param 0))) (Level.imax (Level.param 1) (Level.param 0)) (Level.imax (Level.max (Level.param 1) (Level.succ (Level.param 0))) (Level.imax (Level.param 1) (Level.param 0))) (by decide) (by exact plugCorrect [e2330] rfl e5306 0 (by decide)) (h374 s) (.inl rfl) (h11031 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h11038 (s : Reads G) : Core.Check G.1 G.2 e5301 e5319 :=
  baseFull (.check_pi e2295 e5300 e5307 e13 e5318 1 (Level.param 1) (Level.imax (Level.max (Level.param 1) (Level.succ (Level.param 0))) (Level.imax (Level.param 1) (Level.param 0))) (Level.imax (Level.param 1) (Level.imax (Level.max (Level.param 1) (Level.succ (Level.param 0))) (Level.imax (Level.param 1) (Level.param 0)))) (by decide) (by exact plugCorrect [e2311] rfl e5300 0 (by decide)) (h319 s) (.inl rfl) (h11034 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h11042 (s : Reads G) : Core.Check G.1 G.2 e900 e5320 :=
  baseFull (.check_pi e13 e899 e5301 e320 e5319 0 (Level.succ (Level.param 1)) (Level.imax (Level.param 1) (Level.imax (Level.max (Level.param 1) (Level.succ (Level.param 0))) (Level.imax (Level.param 1) (Level.param 0)))) (Level.imax (Level.succ (Level.param 1)) (Level.imax (Level.param 1) (Level.imax (Level.max (Level.param 1) (Level.succ (Level.param 0))) (Level.imax (Level.param 1) (Level.param 0))))) (by decide) (by exact plugCorrect [e2295] rfl e899 0 (by decide)) (h286 s) (.inl rfl) (h11038 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h11100 (s : Reads G) : Core.Check G.1 G.2 e901 e38 :=
  baseFull (.check_const 172 2 0 [(Level.param 0),(Level.param 1)] e38 e38 rfl s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h11101 (s : Reads G) : Core.Check G.1 G.2 e5321 e2310 :=
  baseFull (.check_app e901 e2295 e38 e13 e37 e13 e2310 (h11100 s) (.inl rfl) (h319 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2295] rfl e37 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11102 (s : Reads G) : Core.Check G.1 G.2 e5332 e2322 :=
  baseFull (.check_app e5321 e2311 e2310 e2295 e2309 e2295 e2322 (h11101 s) (.inl rfl) (h360 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2311] rfl e2309 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11103 (s : Reads G) : Core.Check G.1 G.2 e5341 e2337 :=
  baseFull (.check_app e5332 e2330 e2322 e2315 e2321 e2315 e2337 (h11102 s) (.inl rfl) (h391 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2330] rfl e2321 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11104 (s : Reads G) : Core.Check G.1 G.2 e5317 e2332 :=
  baseFull (.check_fvar 5 e2332 ⟨by decide, by decide⟩)

private theorem h11106 (s : Reads G) : Core.Check G.1 G.2 e5354 e2336 :=
  baseFull (.check_app e5341 e5317 e2337 e2332 e2336 e2332 e2336 (h11103 s) (.inl rfl) (h11104 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5317] rfl e2336 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11107 (s : Reads G) : Core.Check G.1 G.2 e5355 e2348 :=
  baseFull (.check_app e5354 e2344 e2336 e2295 e2335 e2295 e2348 (h11106 s) (.inl rfl) (h433 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2344] rfl e2335 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11108 (s : Reads G) : Core.Check G.1 G.2 e5356 e2350 :=
  baseFull (.check_app e5355 e2349 e2348 e2345 e2347 e2345 e2350 (h11107 s) (.inl rfl) (h443 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2349] rfl e2347 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11110 (s : Reads G) : Core.Check G.1 G.2 e5353 e5316 :=
  baseFull (.check_lam e2332 e5352 e5356 e2350 e2350 e0 5 (Level.param 0) (by decide) (by exact plugCorrect [e5317] rfl e5352 0 (by decide)) (h421 s) (.inl rfl) (h11108 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11116 (s : Reads G) : Core.Check G.1 G.2 e5351 e5315 :=
  baseFull (.check_lam e2345 e5350 e5353 e5316 e5314 e3 4 Level.zero (by decide) (by exact plugCorrect [e2349] rfl e5350 0 (by decide)) (h435 s) (.inl rfl) (h11110 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11128 (s : Reads G) : Core.Check G.1 G.2 e5347 e5312 :=
  baseFull (.check_lam e2295 e5346 e5351 e5315 e5311 e13 3 (Level.param 1) (by decide) (by exact plugCorrect [e2344] rfl e5346 0 (by decide)) (h319 s) (.inl rfl) (h11116 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11144 (s : Reads G) : Core.Check G.1 G.2 e5340 e5307 :=
  baseFull (.check_lam e2315 e5339 e5347 e5312 e5306 e2329 2 (Level.max (Level.param 1) (Level.succ (Level.param 0))) (by decide) (by exact plugCorrect [e2330] rfl e5339 0 (by decide)) (h374 s) (.inl rfl) (h11128 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11171 (s : Reads G) : Core.Check G.1 G.2 e5331 e5301 :=
  baseFull (.check_lam e2295 e5330 e5340 e5307 e5300 e13 1 (Level.param 1) (by decide) (by exact plugCorrect [e2311] rfl e5330 0 (by decide)) (h319 s) (.inl rfl) (h11144 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11204 (s : Reads G) : Core.Check G.1 G.2 e913 e900 :=
  baseFull (.check_lam e13 e912 e5331 e5301 e899 e320 0 (Level.succ (Level.param 1)) (by decide) (by exact plugCorrect [e2295] rfl e912 0 (by decide)) (h286 s) (.inl rfl) (h11171 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e900
def declValue : Expr := e913
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "casesOn"),2,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 2; decide⟩ (Level.imax (Level.succ (Level.param 1)) (Level.imax (Level.param 1) (Level.imax (Level.max (Level.param 1) (Level.succ (Level.param 0))) (Level.imax (Level.param 1) (Level.param 0)))))
    ⟨_,h11042 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 2; decide⟩,_,h11204 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 172 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "rec")
  | 171 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "refl")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 953).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 953)) := by decide

end VLean.TermAdmission.NatProofEqCasesOn

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofEqNdrec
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
private abbrev e13 : Expr := (Expr.sort (Level.param 1))
private abbrev e14 : Expr := (Expr.const 170 [(Level.param 1)])
private abbrev e15 : Expr := (Expr.bvar 2)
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
private abbrev e26 : Expr := (Expr.bvar 3)
private abbrev e27 : Expr := (Expr.bvar 4)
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
private abbrev e320 : Expr := (Expr.sort (Level.succ (Level.param 1)))
private abbrev e2295 : Expr := (Expr.fvar 0 e13)
private abbrev e2216 : Expr := (Expr.pi e13 e5)
private abbrev e2326 : Expr := (Expr.pi e2295 e3)
private abbrev e2327 : Expr := (Expr.pi e2295 e2326)
private abbrev e2296 : Expr := (Expr.app e14 e2295)
private abbrev e2311 : Expr := (Expr.fvar 1 e2295)
private abbrev e2312 : Expr := (Expr.app e2296 e2311)
private abbrev e2344 : Expr := (Expr.fvar 3 e2295)
private abbrev e2345 : Expr := (Expr.app e2312 e2344)
private abbrev e901 : Expr := (Expr.const 172 [(Level.param 0),(Level.param 1)])
private abbrev e2297 : Expr := (Expr.app e2296 e2)
private abbrev e2298 : Expr := (Expr.app e2297 e1)
private abbrev e2299 : Expr := (Expr.pi e2298 e0)
private abbrev e2300 : Expr := (Expr.pi e2295 e2299)
private abbrev e2301 : Expr := (Expr.app e22 e2295)
private abbrev e2302 : Expr := (Expr.app e2301 e2)
private abbrev e2303 : Expr := (Expr.app e21 e2302)
private abbrev e2304 : Expr := (Expr.app e2296 e26)
private abbrev e2305 : Expr := (Expr.app e2304 e1)
private abbrev e2306 : Expr := (Expr.pi e2305 e32)
private abbrev e2307 : Expr := (Expr.pi e2295 e2306)
private abbrev e2308 : Expr := (Expr.pi e2303 e2307)
private abbrev e2309 : Expr := (Expr.pi e2300 e2308)
private abbrev e2310 : Expr := (Expr.pi e2295 e2309)
private abbrev e5321 : Expr := (Expr.app e901 e2295)
private abbrev e2313 : Expr := (Expr.app e2312 e1)
private abbrev e2314 : Expr := (Expr.pi e2313 e0)
private abbrev e2315 : Expr := (Expr.pi e2295 e2314)
private abbrev e2316 : Expr := (Expr.app e1 e2311)
private abbrev e2317 : Expr := (Expr.app e2301 e2311)
private abbrev e2318 : Expr := (Expr.app e2316 e2317)
private abbrev e2319 : Expr := (Expr.pi e2313 e32)
private abbrev e2320 : Expr := (Expr.pi e2295 e2319)
private abbrev e2321 : Expr := (Expr.pi e2318 e2320)
private abbrev e2322 : Expr := (Expr.pi e2315 e2321)
private abbrev e5332 : Expr := (Expr.app e5321 e2311)
private abbrev e2329 : Expr := (Expr.sort (Level.max (Level.param 1) (Level.succ (Level.param 0))))
private abbrev e8636 : Expr := (Expr.pi e2295 e0)
private abbrev e8646 : Expr := (Expr.fvar 2 e8636)
private abbrev e8647 : Expr := (Expr.app e8646 e2311)
private abbrev e8653 : Expr := (Expr.app e8646 e2344)
private abbrev e8654 : Expr := (Expr.pi e2345 e8653)
private abbrev e2349 : Expr := (Expr.fvar 4 e2345)
private abbrev e2352 : Expr := (Expr.sort (Level.imax (Level.param 1) (Level.param 0)))
private abbrev e8648 : Expr := (Expr.app e8646 e2)
private abbrev e8649 : Expr := (Expr.pi e2313 e8648)
private abbrev e8650 : Expr := (Expr.pi e2295 e8649)
private abbrev e2353 : Expr := (Expr.sort (Level.imax (Level.param 0) (Level.imax (Level.param 1) (Level.param 0))))
private abbrev e8651 : Expr := (Expr.pi e8647 e8650)
private abbrev e8652 : Expr := (Expr.fvar 3 e8647)
private abbrev e2354 : Expr := (Expr.sort (Level.imax (Level.max (Level.param 1) (Level.succ (Level.param 0))) (Level.imax (Level.param 0) (Level.imax (Level.param 1) (Level.param 0)))))
private abbrev e8642 : Expr := (Expr.pi e2313 e31)
private abbrev e8643 : Expr := (Expr.pi e2295 e8642)
private abbrev e8644 : Expr := (Expr.pi e2316 e8643)
private abbrev e8645 : Expr := (Expr.pi e8636 e8644)
private abbrev e2355 : Expr := (Expr.sort (Level.imax (Level.param 1) (Level.imax (Level.max (Level.param 1) (Level.succ (Level.param 0))) (Level.imax (Level.param 0) (Level.imax (Level.param 1) (Level.param 0))))))
private abbrev e8637 : Expr := (Expr.pi e2305 e31)
private abbrev e8638 : Expr := (Expr.pi e2295 e8637)
private abbrev e8639 : Expr := (Expr.pi e21 e8638)
private abbrev e8640 : Expr := (Expr.pi e8636 e8639)
private abbrev e8641 : Expr := (Expr.pi e2295 e8640)
private abbrev e2356 : Expr := (Expr.sort (Level.imax (Level.succ (Level.param 1)) (Level.imax (Level.param 1) (Level.imax (Level.max (Level.param 1) (Level.succ (Level.param 0))) (Level.imax (Level.param 0) (Level.imax (Level.param 1) (Level.param 0)))))))
private abbrev e1477 : Expr := (Expr.pi e2 e0)
private abbrev e1478 : Expr := (Expr.pi e30 e31)
private abbrev e1479 : Expr := (Expr.pi e26 e1478)
private abbrev e1480 : Expr := (Expr.pi e21 e1479)
private abbrev e1481 : Expr := (Expr.pi e1477 e1480)
private abbrev e1482 : Expr := (Expr.pi e1 e1481)
private abbrev e1483 : Expr := (Expr.pi e13 e1482)
private abbrev e8692 : Expr := (Expr.fvar 4 e2295)
private abbrev e8693 : Expr := (Expr.app e2312 e8692)
private abbrev e2351 : Expr := (Expr.pi e2345 e0)
private abbrev e8699 : Expr := (Expr.lam e2345 e8653)
private abbrev e8678 : Expr := (Expr.lam e2313 e8648)
private abbrev e8679 : Expr := (Expr.lam e2295 e8678)
private abbrev e8700 : Expr := (Expr.app e8679 e2311)
private abbrev e8701 : Expr := (Expr.app e8700 e2317)
private abbrev e8702 : Expr := (Expr.app e8679 e2)
private abbrev e8703 : Expr := (Expr.app e8702 e1)
private abbrev e8704 : Expr := (Expr.pi e2313 e8703)
private abbrev e8705 : Expr := (Expr.pi e2295 e8704)
private abbrev e8706 : Expr := (Expr.pi e8701 e8705)
private abbrev e8680 : Expr := (Expr.app e5332 e8679)
private abbrev e2338 : Expr := (Expr.app e2312 e2311)
private abbrev e8707 : Expr := (Expr.lam e2338 e8647)
private abbrev e8708 : Expr := (Expr.app e8707 e2317)
private abbrev e8687 : Expr := (Expr.app e8680 e8652)
private abbrev e8709 : Expr := (Expr.app e8679 e8692)
private abbrev e8710 : Expr := (Expr.app e8709 e1)
private abbrev e8711 : Expr := (Expr.pi e8693 e8710)
private abbrev e8694 : Expr := (Expr.app e8687 e8692)
private abbrev e8697 : Expr := (Expr.fvar 5 e8693)
private abbrev e8712 : Expr := (Expr.app e8709 e8697)
private abbrev e8698 : Expr := (Expr.app e8694 e8697)
private abbrev e8695 : Expr := (Expr.app e8694 e1)
private abbrev e8696 : Expr := (Expr.lam e8693 e8695)
private abbrev e8688 : Expr := (Expr.app e8687 e2)
private abbrev e8689 : Expr := (Expr.app e8688 e1)
private abbrev e8690 : Expr := (Expr.lam e2313 e8689)
private abbrev e8691 : Expr := (Expr.lam e2295 e8690)
private abbrev e8713 : Expr := (Expr.pi e8647 e8705)
private abbrev e8681 : Expr := (Expr.app e8680 e15)
private abbrev e8682 : Expr := (Expr.app e8681 e2)
private abbrev e8683 : Expr := (Expr.app e8682 e1)
private abbrev e8684 : Expr := (Expr.lam e2313 e8683)
private abbrev e8685 : Expr := (Expr.lam e2295 e8684)
private abbrev e8686 : Expr := (Expr.lam e8647 e8685)
private abbrev e210 : Expr := (Expr.bvar 5)
private abbrev e392 : Expr := (Expr.app e210 e2)
private abbrev e8668 : Expr := (Expr.lam e2313 e392)
private abbrev e8669 : Expr := (Expr.lam e2295 e8668)
private abbrev e8714 : Expr := (Expr.app e8669 e2)
private abbrev e8715 : Expr := (Expr.app e8714 e1)
private abbrev e8716 : Expr := (Expr.pi e2313 e8715)
private abbrev e8717 : Expr := (Expr.pi e2295 e8716)
private abbrev e8718 : Expr := (Expr.pi e2316 e8717)
private abbrev e8719 : Expr := (Expr.pi e8636 e8718)
private abbrev e8670 : Expr := (Expr.app e5332 e8669)
private abbrev e8671 : Expr := (Expr.app e8670 e15)
private abbrev e8672 : Expr := (Expr.app e8671 e2)
private abbrev e8673 : Expr := (Expr.app e8672 e1)
private abbrev e8674 : Expr := (Expr.lam e2313 e8673)
private abbrev e8675 : Expr := (Expr.lam e2295 e8674)
private abbrev e8676 : Expr := (Expr.lam e2316 e8675)
private abbrev e8677 : Expr := (Expr.lam e8636 e8676)
private abbrev e8655 : Expr := (Expr.app e2296 e210)
private abbrev e8656 : Expr := (Expr.app e8655 e1)
private abbrev e8657 : Expr := (Expr.lam e8656 e392)
private abbrev e8658 : Expr := (Expr.lam e2295 e8657)
private abbrev e8720 : Expr := (Expr.app e8658 e2)
private abbrev e8721 : Expr := (Expr.app e8720 e1)
private abbrev e8722 : Expr := (Expr.pi e2305 e8721)
private abbrev e8723 : Expr := (Expr.pi e2295 e8722)
private abbrev e8724 : Expr := (Expr.pi e21 e8723)
private abbrev e8725 : Expr := (Expr.pi e8636 e8724)
private abbrev e8726 : Expr := (Expr.pi e2295 e8725)
private abbrev e5322 : Expr := (Expr.app e5321 e27)
private abbrev e8659 : Expr := (Expr.app e5322 e8658)
private abbrev e8660 : Expr := (Expr.app e8659 e15)
private abbrev e8661 : Expr := (Expr.app e8660 e2)
private abbrev e8662 : Expr := (Expr.app e8661 e1)
private abbrev e8663 : Expr := (Expr.lam e2305 e8662)
private abbrev e8664 : Expr := (Expr.lam e2295 e8663)
private abbrev e8665 : Expr := (Expr.lam e21 e8664)
private abbrev e8666 : Expr := (Expr.lam e8636 e8665)
private abbrev e8667 : Expr := (Expr.lam e2295 e8666)
private abbrev e219 : Expr := (Expr.bvar 6)
private abbrev e1029 : Expr := (Expr.app e14 e219)
private abbrev e1484 : Expr := (Expr.app e1029 e210)
private abbrev e1485 : Expr := (Expr.app e1484 e1)
private abbrev e1486 : Expr := (Expr.lam e1485 e392)
private abbrev e1487 : Expr := (Expr.lam e210 e1486)
private abbrev e8727 : Expr := (Expr.app e1487 e2)
private abbrev e8728 : Expr := (Expr.app e8727 e1)
private abbrev e8729 : Expr := (Expr.pi e30 e8728)
private abbrev e8730 : Expr := (Expr.pi e26 e8729)
private abbrev e8731 : Expr := (Expr.pi e21 e8730)
private abbrev e8732 : Expr := (Expr.pi e1477 e8731)
private abbrev e8733 : Expr := (Expr.pi e1 e8732)
private abbrev e8734 : Expr := (Expr.pi e13 e8733)
private abbrev e902 : Expr := (Expr.app e901 e210)
private abbrev e903 : Expr := (Expr.app e902 e27)
private abbrev e1488 : Expr := (Expr.app e903 e1487)
private abbrev e1489 : Expr := (Expr.app e1488 e15)
private abbrev e1490 : Expr := (Expr.app e1489 e2)
private abbrev e1491 : Expr := (Expr.app e1490 e1)
private abbrev e1492 : Expr := (Expr.lam e30 e1491)
private abbrev e1493 : Expr := (Expr.lam e26 e1492)
private abbrev e1494 : Expr := (Expr.lam e21 e1493)
private abbrev e1495 : Expr := (Expr.lam e1477 e1494)
private abbrev e1496 : Expr := (Expr.lam e1 e1495)
private abbrev e1497 : Expr := (Expr.lam e13 e1496)
private abbrev e8735 : Expr := (Expr.app e8679 e2344)
private abbrev e8739 : Expr := (Expr.app e8699 e2349)
private abbrev e8738 : Expr := (Expr.app e8735 e2349)
private abbrev e8736 : Expr := (Expr.app e8735 e1)
private abbrev e8737 : Expr := (Expr.pi e2345 e8736)

structure Reads (G : Context) : Prop where
  c0 : G.1.constType 170 1 e6 0
  c2 : G.1.constType 172 2 e38 0

private theorem h7 (s : Reads G) : Core.Check G.1 G.2 e0 e311 :=
  baseFull (.check_sort (Level.param 0) ⟨by decide, by decide⟩)

private theorem h286 (s : Reads G) : Core.Check G.1 G.2 e13 e320 :=
  baseFull (.check_sort (Level.param 1) ⟨by decide, by decide⟩)

private theorem h319 (s : Reads G) : Core.Check G.1 G.2 e2295 e13 :=
  baseFull (.check_fvar 0 e13 ⟨by decide, by decide⟩)

private theorem h355 (s : Reads G) : Core.Check G.1 G.2 e14 e2216 :=
  baseFull (.check_const 170 1 0 [(Level.param 1)] e6 e2216 rfl s.c0 (by lv) ⟨by decide, by decide⟩)

private theorem h359 (s : Reads G) : Core.Check G.1 G.2 e2296 e2327 :=
  baseFull (.check_app e14 e2295 e2216 e13 e5 e13 e2327 (h355 s) (.inl rfl) (h319 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2295] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h360 (s : Reads G) : Core.Check G.1 G.2 e2311 e2295 :=
  baseFull (.check_fvar 1 e2295 ⟨by decide, by decide⟩)

private theorem h362 (s : Reads G) : Core.Check G.1 G.2 e2312 e2326 :=
  baseFull (.check_app e2296 e2311 e2327 e2295 e2326 e2295 e2326 (h359 s) (.inl rfl) (h360 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2311] rfl e2326 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h433 (s : Reads G) : Core.Check G.1 G.2 e2344 e2295 :=
  baseFull (.check_fvar 3 e2295 ⟨by decide, by decide⟩)

private theorem h435 (s : Reads G) : Core.Check G.1 G.2 e2345 e3 :=
  baseFull (.check_app e2312 e2344 e2326 e2295 e3 e2295 e3 (h362 s) (.inl rfl) (h433 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2344] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11100 (s : Reads G) : Core.Check G.1 G.2 e901 e38 :=
  baseFull (.check_const 172 2 0 [(Level.param 0),(Level.param 1)] e38 e38 rfl s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h11101 (s : Reads G) : Core.Check G.1 G.2 e5321 e2310 :=
  baseFull (.check_app e901 e2295 e38 e13 e37 e13 e2310 (h11100 s) (.inl rfl) (h319 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2295] rfl e37 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11102 (s : Reads G) : Core.Check G.1 G.2 e5332 e2322 :=
  baseFull (.check_app e5321 e2311 e2310 e2295 e2309 e2295 e2322 (h11101 s) (.inl rfl) (h360 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2311] rfl e2309 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20724 (s : Reads G) : Core.Check G.1 G.2 e8636 e2329 :=
  baseFull (.check_pi e2295 e0 e0 e13 e311 1 (Level.param 1) (Level.succ (Level.param 0)) (Level.max (Level.param 1) (Level.succ (Level.param 0))) (by decide) (by exact plugCorrect [e2311] rfl e0 0 (by decide)) (h319 s) (.inl rfl) (h7 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20737 (s : Reads G) : Core.Check G.1 G.2 e8646 e8636 :=
  baseFull (.check_fvar 2 e8636 ⟨by decide, by decide⟩)

private theorem h20738 (s : Reads G) : Core.Check G.1 G.2 e8647 e0 :=
  baseFull (.check_app e8646 e2311 e8636 e2295 e0 e2295 e0 (h20737 s) (.inl rfl) (h360 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2311] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20745 (s : Reads G) : Core.Check G.1 G.2 e8653 e0 :=
  baseFull (.check_app e8646 e2344 e8636 e2295 e0 e2295 e0 (h20737 s) (.inl rfl) (h433 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2344] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20746 (s : Reads G) : Core.Check G.1 G.2 e8654 e0 :=
  baseFull (.check_pi e2345 e8653 e8653 e3 e0 4 Level.zero (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e2349] rfl e8653 0 (by decide)) (h435 s) (.inl rfl) (h20745 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20747 (s : Reads G) : Core.Check G.1 G.2 e8650 e2352 :=
  baseFull (.check_pi e2295 e8649 e8654 e13 e0 3 (Level.param 1) (Level.param 0) (Level.imax (Level.param 1) (Level.param 0)) (by decide) (by exact plugCorrect [e2344] rfl e8649 0 (by decide)) (h319 s) (.inl rfl) (h20746 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20748 (s : Reads G) : Core.Check G.1 G.2 e8651 e2353 :=
  baseFull (.check_pi e8647 e8650 e8650 e0 e2352 3 (Level.param 0) (Level.imax (Level.param 1) (Level.param 0)) (Level.imax (Level.param 0) (Level.imax (Level.param 1) (Level.param 0))) (by decide) (by exact plugCorrect [e8652] rfl e8650 0 (by decide)) (h20738 s) (.inl rfl) (h20747 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20749 (s : Reads G) : Core.Check G.1 G.2 e8645 e2354 :=
  baseFull (.check_pi e8636 e8644 e8651 e2329 e2353 2 (Level.max (Level.param 1) (Level.succ (Level.param 0))) (Level.imax (Level.param 0) (Level.imax (Level.param 1) (Level.param 0))) (Level.imax (Level.max (Level.param 1) (Level.succ (Level.param 0))) (Level.imax (Level.param 0) (Level.imax (Level.param 1) (Level.param 0)))) (by decide) (by exact plugCorrect [e8646] rfl e8644 0 (by decide)) (h20724 s) (.inl rfl) (h20748 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20750 (s : Reads G) : Core.Check G.1 G.2 e8641 e2355 :=
  baseFull (.check_pi e2295 e8640 e8645 e13 e2354 1 (Level.param 1) (Level.imax (Level.max (Level.param 1) (Level.succ (Level.param 0))) (Level.imax (Level.param 0) (Level.imax (Level.param 1) (Level.param 0)))) (Level.imax (Level.param 1) (Level.imax (Level.max (Level.param 1) (Level.succ (Level.param 0))) (Level.imax (Level.param 0) (Level.imax (Level.param 1) (Level.param 0))))) (by decide) (by exact plugCorrect [e2311] rfl e8640 0 (by decide)) (h319 s) (.inl rfl) (h20749 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20751 (s : Reads G) : Core.Check G.1 G.2 e1483 e2356 :=
  baseFull (.check_pi e13 e1482 e8641 e320 e2355 0 (Level.succ (Level.param 1)) (Level.imax (Level.param 1) (Level.imax (Level.max (Level.param 1) (Level.succ (Level.param 0))) (Level.imax (Level.param 0) (Level.imax (Level.param 1) (Level.param 0))))) (Level.imax (Level.succ (Level.param 1)) (Level.imax (Level.param 1) (Level.imax (Level.max (Level.param 1) (Level.succ (Level.param 0))) (Level.imax (Level.param 0) (Level.imax (Level.param 1) (Level.param 0)))))) (by decide) (by exact plugCorrect [e2295] rfl e1482 0 (by decide)) (h286 s) (.inl rfl) (h20750 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20827 (s : Reads G) : Core.Check G.1 G.2 e8692 e2295 :=
  baseFull (.check_fvar 4 e2295 ⟨by decide, by decide⟩)

private theorem h20829 (s : Reads G) : Core.Check G.1 G.2 e8693 e3 :=
  baseFull (.check_app e2312 e8692 e2326 e2295 e3 e2295 e3 (h362 s) (.inl rfl) (h20827 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8692] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20836 (s : Reads G) : Core.Check G.1 G.2 e8699 e2351 :=
  baseFull (.check_lam e2345 e8653 e8653 e0 e0 e3 4 Level.zero (by decide) (by exact plugCorrect [e2349] rfl e8653 0 (by decide)) (h435 s) (.inl rfl) (h20745 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20839 (s : Reads G) : Core.Check G.1 G.2 e8679 e2315 :=
  baseFull (.check_lam e2295 e8678 e8699 e2351 e2314 e13 3 (Level.param 1) (by decide) (by exact plugCorrect [e2344] rfl e8678 0 (by decide)) (h319 s) (.inl rfl) (h20836 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20856 (s : Reads G) : Core.Check G.1 G.2 e8680 e8706 :=
  baseFull (.check_app e5332 e8679 e2322 e2315 e2321 e2315 e8706 (h11102 s) (.inl rfl) (h20839 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8679] rfl e2321 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20857 (s : Reads G) : Core.Check G.1 G.2 e8652 e8647 :=
  baseFull (.check_fvar 3 e8647 ⟨by decide, by decide⟩)

private theorem h20861 (s : Reads G) : Core.Red G.1 G.2 e8700 e8707 :=
  baseFull (.red_beta e2295 e8678 e2311 e8707 (by exact plugCorrect [e2311] rfl e8678 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20862 (s : Reads G) : Core.Red G.1 G.2 e8701 e8708 :=
  baseFull (.red_app e8700 e8707 e2317 (h20861 s) ⟨by decide, by decide⟩)

private theorem h20864 (s : Reads G) : Core.Red G.1 G.2 e8708 e8647 :=
  baseFull (.red_beta e2338 e8647 e2317 e8647 (by exact plugCorrect [e2317] rfl e8647 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20865 (s : Reads G) : Core.Red G.1 G.2 e8701 e8647 :=
  baseFull (.red_trans e8701 e8708 e8647 (h20862 s) (h20864 s) ⟨by decide, by decide⟩)

private theorem h20869 (s : Reads G) : Core.DefEq G.1 G.2 e8701 e8647 true :=
  baseFull (.defeq_red e8701 e8647 e8647 true true false (h20865 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e8646 [e2311] (Spine.spine_app _ e2311 _ [] (Spine.spine_head e8646 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20870 (s : Reads G) : Core.DefEq G.1 G.2 e8647 e8701 true :=
  baseFull (.defeq_symm e8647 e8701 true true (h20869 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20872 (s : Reads G) : Core.Check G.1 G.2 e8687 e8705 :=
  baseFull (.check_app e8680 e8652 e8706 e8701 e8705 e8647 e8705 (h20856 s) (.inl rfl) (h20857 s) (fun _ => h20870 s) (by exact plugCorrect [e8652] rfl e8705 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20877 (s : Reads G) : Core.Check G.1 G.2 e8694 e8711 :=
  baseFull (.check_app e8687 e8692 e8705 e2295 e8704 e2295 e8711 (h20872 s) (.inl rfl) (h20827 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8692] rfl e8704 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20878 (s : Reads G) : Core.Check G.1 G.2 e8697 e8693 :=
  baseFull (.check_fvar 5 e8693 ⟨by decide, by decide⟩)

private theorem h20881 (s : Reads G) : Core.Check G.1 G.2 e8698 e8712 :=
  baseFull (.check_app e8694 e8697 e8711 e8693 e8710 e8693 e8712 (h20877 s) (.inl rfl) (h20878 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8697] rfl e8710 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20885 (s : Reads G) : Core.Check G.1 G.2 e8696 e8711 :=
  baseFull (.check_lam e8693 e8695 e8698 e8712 e8710 e3 5 Level.zero (by decide) (by exact plugCorrect [e8697] rfl e8695 0 (by decide)) (h20829 s) (.inl rfl) (h20881 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20895 (s : Reads G) : Core.Check G.1 G.2 e8691 e8705 :=
  baseFull (.check_lam e2295 e8690 e8696 e8711 e8704 e13 4 (Level.param 1) (by decide) (by exact plugCorrect [e8692] rfl e8690 0 (by decide)) (h319 s) (.inl rfl) (h20885 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20897 (s : Reads G) : Core.Check G.1 G.2 e8686 e8713 :=
  baseFull (.check_lam e8647 e8685 e8691 e8705 e8705 e0 3 (Level.param 0) (by decide) (by exact plugCorrect [e8652] rfl e8685 0 (by decide)) (h20738 s) (.inl rfl) (h20895 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20917 (s : Reads G) : Core.Check G.1 G.2 e8677 e8719 :=
  baseFull (.check_lam e8636 e8676 e8686 e8713 e8718 e2329 2 (Level.max (Level.param 1) (Level.succ (Level.param 0))) (by decide) (by exact plugCorrect [e8646] rfl e8676 0 (by decide)) (h20724 s) (.inl rfl) (h20897 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20942 (s : Reads G) : Core.Check G.1 G.2 e8667 e8726 :=
  baseFull (.check_lam e2295 e8666 e8677 e8719 e8725 e13 1 (Level.param 1) (by decide) (by exact plugCorrect [e2311] rfl e8666 0 (by decide)) (h319 s) (.inl rfl) (h20917 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20971 (s : Reads G) : Core.Check G.1 G.2 e1497 e8734 :=
  baseFull (.check_lam e13 e1496 e8667 e8726 e8733 e320 0 (Level.succ (Level.param 1)) (by decide) (by exact plugCorrect [e2295] rfl e1496 0 (by decide)) (h286 s) (.inl rfl) (h20942 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20996 (s : Reads G) : Core.Red G.1 G.2 e8735 e8699 :=
  baseFull (.red_beta e2295 e8678 e2344 e8699 (by exact plugCorrect [e2344] rfl e8678 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20997 (s : Reads G) : Core.Red G.1 G.2 e8738 e8739 :=
  baseFull (.red_app e8735 e8699 e2349 (h20996 s) ⟨by decide, by decide⟩)

private theorem h20998 (s : Reads G) : Core.Red G.1 G.2 e8739 e8653 :=
  baseFull (.red_beta e2345 e8653 e2349 e8653 (by exact plugCorrect [e2349] rfl e8653 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20999 (s : Reads G) : Core.Red G.1 G.2 e8738 e8653 :=
  baseFull (.red_trans e8738 e8739 e8653 (h20997 s) (h20998 s) ⟨by decide, by decide⟩)

private theorem h21002 (s : Reads G) : Core.DefEq G.1 G.2 e8738 e8653 true :=
  baseFull (.defeq_red e8738 e8653 e8653 true true false (h20999 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e8646 [e2344] (Spine.spine_app _ e2344 _ [] (Spine.spine_head e8646 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21003 (s : Reads G) : Core.DefEq G.1 G.2 e8737 e8654 true :=
  baseFull (.defeq_pi e2345 e2345 e8736 e8653 e8738 e8653 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e2349] rfl e8736 0 (by decide)) (by exact plugCorrect [e2349] rfl e8653 0 (by decide)) (fun _ => h21002 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h21004 (s : Reads G) : Core.DefEq G.1 G.2 e8705 e8650 true :=
  baseFull (.defeq_pi e2295 e2295 e8704 e8649 e8737 e8654 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e2344] rfl e8704 0 (by decide)) (by exact plugCorrect [e2344] rfl e8649 0 (by decide)) (fun _ => h21003 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h21005 (s : Reads G) : Core.DefEq G.1 G.2 e8713 e8651 true :=
  baseFull (.defeq_pi e8647 e8647 e8705 e8650 e8705 e8650 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8652] rfl e8705 0 (by decide)) (by exact plugCorrect [e8652] rfl e8650 0 (by decide)) (fun _ => h21004 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h21006 (s : Reads G) : Core.DefEq G.1 G.2 e8719 e8645 true :=
  baseFull (.defeq_pi e8636 e8636 e8718 e8644 e8713 e8651 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8646] rfl e8718 0 (by decide)) (by exact plugCorrect [e8646] rfl e8644 0 (by decide)) (fun _ => h21005 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h21007 (s : Reads G) : Core.DefEq G.1 G.2 e8726 e8641 true :=
  baseFull (.defeq_pi e2295 e2295 e8725 e8640 e8719 e8645 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e2311] rfl e8725 0 (by decide)) (by exact plugCorrect [e2311] rfl e8640 0 (by decide)) (fun _ => h21006 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h21008 (s : Reads G) : Core.DefEq G.1 G.2 e8734 e1483 true :=
  baseFull (.defeq_pi e13 e13 e8733 e1482 e8726 e8641 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e2295] rfl e8733 0 (by decide)) (by exact plugCorrect [e2295] rfl e1482 0 (by decide)) (fun _ => h21007 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e1483
def declValue : Expr := e1497
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "ndrec"),2,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 2; decide⟩ (Level.imax (Level.succ (Level.param 1)) (Level.imax (Level.param 1) (Level.imax (Level.max (Level.param 1) (Level.succ (Level.param 0))) (Level.imax (Level.param 0) (Level.imax (Level.param 1) (Level.param 0))))))
    ⟨_,h20751 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 2; decide⟩,_,h20971 s,.inr (relax (h21008 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 172 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "rec")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 957).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 957)) := by decide

end VLean.TermAdmission.NatProofEqNdrec

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofEqSymm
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
private abbrev e13 : Expr := (Expr.sort (Level.param 1))
private abbrev e14 : Expr := (Expr.const 170 [(Level.param 1)])
private abbrev e15 : Expr := (Expr.bvar 2)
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
private abbrev e26 : Expr := (Expr.bvar 3)
private abbrev e27 : Expr := (Expr.bvar 4)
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
private abbrev e7 : Expr := (Expr.const 170 [(Level.param 0)])
private abbrev e8 : Expr := (Expr.app e7 e2)
private abbrev e9 : Expr := (Expr.app e8 e1)
private abbrev e10 : Expr := (Expr.app e9 e1)
private abbrev e11 : Expr := (Expr.pi e1 e10)
private abbrev e12 : Expr := (Expr.pi e0 e11)
private abbrev e311 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e2210 : Expr := (Expr.fvar 0 e0)
private abbrev e2211 : Expr := (Expr.pi e2210 e3)
private abbrev e2212 : Expr := (Expr.pi e2210 e2211)
private abbrev e2231 : Expr := (Expr.app e7 e2210)
private abbrev e2213 : Expr := (Expr.fvar 1 e2210)
private abbrev e2235 : Expr := (Expr.app e2231 e2213)
private abbrev e2548 : Expr := (Expr.fvar 2 e2210)
private abbrev e6271 : Expr := (Expr.app e2231 e2548)
private abbrev e1498 : Expr := (Expr.app e7 e15)
private abbrev e1499 : Expr := (Expr.app e1498 e2)
private abbrev e1500 : Expr := (Expr.app e1499 e1)
private abbrev e6354 : Expr := (Expr.pi e1500 e3)
private abbrev e6355 : Expr := (Expr.pi e2 e6354)
private abbrev e356 : Expr := (Expr.const 171 [(Level.param 0)])
private abbrev e6356 : Expr := (Expr.app e356 e15)
private abbrev e6357 : Expr := (Expr.app e6356 e2)
private abbrev e6358 : Expr := (Expr.app e21 e6357)
private abbrev e1012 : Expr := (Expr.app e7 e27)
private abbrev e1508 : Expr := (Expr.app e1012 e26)
private abbrev e1509 : Expr := (Expr.app e1508 e1)
private abbrev e6359 : Expr := (Expr.pi e1509 e32)
private abbrev e6360 : Expr := (Expr.pi e26 e6359)
private abbrev e6361 : Expr := (Expr.pi e6358 e6360)
private abbrev e6362 : Expr := (Expr.pi e6355 e6361)
private abbrev e6363 : Expr := (Expr.pi e1 e6362)
private abbrev e6364 : Expr := (Expr.pi e0 e6363)
private abbrev e1023 : Expr := (Expr.const 172 [Level.zero,(Level.param 0)])
private abbrev e6365 : Expr := (Expr.app e2231 e2)
private abbrev e6366 : Expr := (Expr.app e6365 e1)
private abbrev e6367 : Expr := (Expr.pi e6366 e3)
private abbrev e6368 : Expr := (Expr.pi e2210 e6367)
private abbrev e3551 : Expr := (Expr.app e356 e2210)
private abbrev e6369 : Expr := (Expr.app e3551 e2)
private abbrev e6370 : Expr := (Expr.app e21 e6369)
private abbrev e6371 : Expr := (Expr.app e2231 e26)
private abbrev e6372 : Expr := (Expr.app e6371 e1)
private abbrev e6373 : Expr := (Expr.pi e6372 e32)
private abbrev e6374 : Expr := (Expr.pi e2210 e6373)
private abbrev e6375 : Expr := (Expr.pi e6370 e6374)
private abbrev e6376 : Expr := (Expr.pi e6368 e6375)
private abbrev e6377 : Expr := (Expr.pi e2210 e6376)
private abbrev e6295 : Expr := (Expr.app e1023 e2210)
private abbrev e8748 : Expr := (Expr.app e2235 e2548)
private abbrev e8749 : Expr := (Expr.app e6271 e2213)
private abbrev e8750 : Expr := (Expr.pi e8748 e8749)
private abbrev e8751 : Expr := (Expr.fvar 3 e8748)
private abbrev e8744 : Expr := (Expr.app e2235 e1)
private abbrev e8745 : Expr := (Expr.app e6365 e2213)
private abbrev e8746 : Expr := (Expr.pi e8744 e8745)
private abbrev e8747 : Expr := (Expr.pi e2210 e8746)
private abbrev e8740 : Expr := (Expr.app e6365 e15)
private abbrev e8741 : Expr := (Expr.pi e6366 e8740)
private abbrev e8742 : Expr := (Expr.pi e2210 e8741)
private abbrev e8743 : Expr := (Expr.pi e2210 e8742)
private abbrev e1049 : Expr := (Expr.app e7 e26)
private abbrev e1050 : Expr := (Expr.app e1049 e2)
private abbrev e1501 : Expr := (Expr.app e1050 e15)
private abbrev e1502 : Expr := (Expr.pi e1500 e1501)
private abbrev e1503 : Expr := (Expr.pi e2 e1502)
private abbrev e1504 : Expr := (Expr.pi e1 e1503)
private abbrev e1505 : Expr := (Expr.pi e0 e1504)
private abbrev e8779 : Expr := (Expr.pi e8744 e3)
private abbrev e8780 : Expr := (Expr.pi e2210 e8779)
private abbrev e8781 : Expr := (Expr.app e1 e2213)
private abbrev e3554 : Expr := (Expr.app e3551 e2213)
private abbrev e8782 : Expr := (Expr.app e8781 e3554)
private abbrev e8783 : Expr := (Expr.pi e8744 e32)
private abbrev e8784 : Expr := (Expr.pi e2210 e8783)
private abbrev e8785 : Expr := (Expr.pi e8782 e8784)
private abbrev e8786 : Expr := (Expr.pi e8780 e8785)
private abbrev e8765 : Expr := (Expr.app e6295 e2213)
private abbrev e8788 : Expr := (Expr.pi e8748 e3)
private abbrev e8787 : Expr := (Expr.lam e8748 e8749)
private abbrev e8766 : Expr := (Expr.lam e8744 e8745)
private abbrev e8767 : Expr := (Expr.lam e2210 e8766)
private abbrev e8789 : Expr := (Expr.app e8767 e2213)
private abbrev e8790 : Expr := (Expr.app e8789 e3554)
private abbrev e8791 : Expr := (Expr.app e8767 e2)
private abbrev e8792 : Expr := (Expr.app e8791 e1)
private abbrev e8793 : Expr := (Expr.pi e8744 e8792)
private abbrev e8794 : Expr := (Expr.pi e2210 e8793)
private abbrev e8795 : Expr := (Expr.pi e8790 e8794)
private abbrev e8768 : Expr := (Expr.app e8765 e8767)
private abbrev e1516 : Expr := (Expr.const 397 [(Level.param 0)])
private abbrev e2232 : Expr := (Expr.app e2231 e1)
private abbrev e2233 : Expr := (Expr.app e2232 e1)
private abbrev e2234 : Expr := (Expr.pi e2210 e2233)
private abbrev e8757 : Expr := (Expr.app e1516 e2210)
private abbrev e2236 : Expr := (Expr.app e2235 e2213)
private abbrev e8769 : Expr := (Expr.app e8757 e2213)
private abbrev e8796 : Expr := (Expr.lam e2236 e2236)
private abbrev e8797 : Expr := (Expr.app e8796 e3554)
private abbrev e8770 : Expr := (Expr.app e8768 e8769)
private abbrev e8798 : Expr := (Expr.app e8767 e2548)
private abbrev e8799 : Expr := (Expr.app e8798 e1)
private abbrev e8800 : Expr := (Expr.pi e8748 e8799)
private abbrev e8775 : Expr := (Expr.app e8770 e2548)
private abbrev e8801 : Expr := (Expr.app e8798 e8751)
private abbrev e8778 : Expr := (Expr.app e8775 e8751)
private abbrev e8776 : Expr := (Expr.app e8775 e1)
private abbrev e8777 : Expr := (Expr.lam e8748 e8776)
private abbrev e8771 : Expr := (Expr.app e8770 e2)
private abbrev e8772 : Expr := (Expr.app e8771 e1)
private abbrev e8773 : Expr := (Expr.lam e8744 e8772)
private abbrev e8774 : Expr := (Expr.lam e2210 e8773)
private abbrev e8753 : Expr := (Expr.app e6365 e27)
private abbrev e8754 : Expr := (Expr.lam e6372 e8753)
private abbrev e8755 : Expr := (Expr.lam e2210 e8754)
private abbrev e8802 : Expr := (Expr.app e8755 e2)
private abbrev e8803 : Expr := (Expr.app e8802 e1)
private abbrev e8804 : Expr := (Expr.pi e6366 e8803)
private abbrev e8805 : Expr := (Expr.pi e2210 e8804)
private abbrev e8806 : Expr := (Expr.pi e2210 e8805)
private abbrev e8752 : Expr := (Expr.app e6295 e15)
private abbrev e8756 : Expr := (Expr.app e8752 e8755)
private abbrev e8758 : Expr := (Expr.app e8757 e15)
private abbrev e8759 : Expr := (Expr.app e8756 e8758)
private abbrev e8760 : Expr := (Expr.app e8759 e2)
private abbrev e8761 : Expr := (Expr.app e8760 e1)
private abbrev e8762 : Expr := (Expr.lam e6366 e8761)
private abbrev e8763 : Expr := (Expr.lam e2210 e8762)
private abbrev e8764 : Expr := (Expr.lam e2210 e8763)
private abbrev e210 : Expr := (Expr.bvar 5)
private abbrev e1510 : Expr := (Expr.app e7 e210)
private abbrev e1511 : Expr := (Expr.app e1510 e2)
private abbrev e1512 : Expr := (Expr.app e1511 e27)
private abbrev e1513 : Expr := (Expr.lam e1509 e1512)
private abbrev e1514 : Expr := (Expr.lam e26 e1513)
private abbrev e8807 : Expr := (Expr.app e1514 e2)
private abbrev e8808 : Expr := (Expr.app e8807 e1)
private abbrev e8809 : Expr := (Expr.pi e1500 e8808)
private abbrev e8810 : Expr := (Expr.pi e2 e8809)
private abbrev e8811 : Expr := (Expr.pi e1 e8810)
private abbrev e8812 : Expr := (Expr.pi e0 e8811)
private abbrev e1506 : Expr := (Expr.app e1023 e26)
private abbrev e1507 : Expr := (Expr.app e1506 e15)
private abbrev e1515 : Expr := (Expr.app e1507 e1514)
private abbrev e1517 : Expr := (Expr.app e1516 e26)
private abbrev e1518 : Expr := (Expr.app e1517 e15)
private abbrev e1519 : Expr := (Expr.app e1515 e1518)
private abbrev e1520 : Expr := (Expr.app e1519 e2)
private abbrev e1521 : Expr := (Expr.app e1520 e1)
private abbrev e1522 : Expr := (Expr.lam e1500 e1521)
private abbrev e1523 : Expr := (Expr.lam e2 e1522)
private abbrev e1524 : Expr := (Expr.lam e1 e1523)
private abbrev e1525 : Expr := (Expr.lam e0 e1524)
private abbrev e8813 : Expr := (Expr.app e8787 e8751)

structure Reads (G : Context) : Prop where
  c0 : G.1.constType 170 1 e6 0
  c2 : G.1.constType 172 2 e38 0
  c31 : G.1.constType 397 1 e12 0
  plain0 : G.1.natOpClass 170 = 0
  elim0 : G.1.eliminator 170 = false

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

private theorem h13763 (s : Reads G) : Core.Check G.1 G.2 e2548 e2210 :=
  baseFull (.check_fvar 2 e2210 ⟨by decide, by decide⟩)

private theorem h13765 (s : Reads G) : Core.Check G.1 G.2 e6271 e2211 :=
  baseFull (.check_app e2231 e2548 e2212 e2210 e2211 e2210 e2211 (h104 s) (.inl rfl) (h13763 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2548] rfl e2211 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13935 (s : Reads G) : Core.Check G.1 G.2 e1023 e6364 :=
  baseFull (.check_const 172 2 0 [Level.zero,(Level.param 0)] e38 e6364 rfl s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h13957 (s : Reads G) : Core.Check G.1 G.2 e6295 e6377 :=
  baseFull (.check_app e1023 e2210 e6364 e0 e6363 e0 e6377 (h13935 s) (.inl rfl) (h14 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2210] rfl e6363 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21030 (s : Reads G) : Core.Check G.1 G.2 e8748 e3 :=
  baseFull (.check_app e2235 e2548 e2211 e2210 e3 e2210 e3 (h106 s) (.inl rfl) (h13763 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2548] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21032 (s : Reads G) : Core.Check G.1 G.2 e8749 e3 :=
  baseFull (.check_app e6271 e2213 e2211 e2210 e3 e2210 e3 (h13765 s) (.inl rfl) (h105 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2213] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21033 (s : Reads G) : Core.Check G.1 G.2 e8750 e3 :=
  baseFull (.check_pi e8748 e8749 e8749 e3 e3 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8751] rfl e8749 0 (by decide)) (h21030 s) (.inl rfl) (h21032 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21034 (s : Reads G) : Core.Check G.1 G.2 e8747 e3 :=
  baseFull (.check_pi e2210 e8746 e8750 e0 e3 2 (Level.param 0) Level.zero Level.zero (by decide) (by exact plugCorrect [e2548] rfl e8746 0 (by decide)) (h14 s) (.inl rfl) (h21033 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21035 (s : Reads G) : Core.Check G.1 G.2 e8743 e3 :=
  baseFull (.check_pi e2210 e8742 e8747 e0 e3 1 (Level.param 0) Level.zero Level.zero (by decide) (by exact plugCorrect [e2213] rfl e8742 0 (by decide)) (h14 s) (.inl rfl) (h21034 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21036 (s : Reads G) : Core.Check G.1 G.2 e1505 e3 :=
  baseFull (.check_pi e0 e1504 e8743 e311 e3 0 (Level.succ (Level.param 0)) Level.zero Level.zero (by decide) (by exact plugCorrect [e2210] rfl e1504 0 (by decide)) (h7 s) (.inl rfl) (h21035 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21101 (s : Reads G) : Core.Check G.1 G.2 e8765 e8786 :=
  baseFull (.check_app e6295 e2213 e6377 e2210 e6376 e2210 e8786 (h13957 s) (.inl rfl) (h105 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2213] rfl e6376 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21104 (s : Reads G) : Core.Check G.1 G.2 e8787 e8788 :=
  baseFull (.check_lam e8748 e8749 e8749 e3 e3 e3 3 Level.zero (by decide) (by exact plugCorrect [e8751] rfl e8749 0 (by decide)) (h21030 s) (.inl rfl) (h21032 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h21110 (s : Reads G) : Core.Check G.1 G.2 e8767 e8780 :=
  baseFull (.check_lam e2210 e8766 e8787 e8788 e8779 e0 2 (Level.param 0) (by decide) (by exact plugCorrect [e2548] rfl e8766 0 (by decide)) (h14 s) (.inl rfl) (h21104 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h21127 (s : Reads G) : Core.Check G.1 G.2 e8768 e8795 :=
  baseFull (.check_app e8765 e8767 e8786 e8780 e8785 e8780 e8795 (h21101 s) (.inl rfl) (h21110 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8767] rfl e8785 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21128 (s : Reads G) : Core.Check G.1 G.2 e1516 e12 :=
  baseFull (.check_const 397 1 0 [(Level.param 0)] e12 e12 rfl s.c31 (by lv) ⟨by decide, by decide⟩)

private theorem h21129 (s : Reads G) : Core.Check G.1 G.2 e8757 e2234 :=
  baseFull (.check_app e1516 e2210 e12 e0 e11 e0 e2234 (h21128 s) (.inl rfl) (h14 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2210] rfl e11 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21130 (s : Reads G) : Core.Check G.1 G.2 e8769 e2236 :=
  baseFull (.check_app e8757 e2213 e2234 e2210 e2233 e2210 e2236 (h21129 s) (.inl rfl) (h105 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2213] rfl e2233 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21136 (s : Reads G) : Core.Red G.1 G.2 e8789 e8796 :=
  baseFull (.red_beta e2210 e8766 e2213 e8796 (by exact plugCorrect [e2213] rfl e8766 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21137 (s : Reads G) : Core.Red G.1 G.2 e8790 e8797 :=
  baseFull (.red_app e8789 e8796 e3554 (h21136 s) ⟨by decide, by decide⟩)

private theorem h21139 (s : Reads G) : Core.Red G.1 G.2 e8797 e2236 :=
  baseFull (.red_beta e2236 e2236 e3554 e2236 (by exact plugCorrect [e3554] rfl e2236 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21140 (s : Reads G) : Core.Red G.1 G.2 e8790 e2236 :=
  baseFull (.red_trans e8790 e8797 e2236 (h21137 s) (h21139 s) ⟨by decide, by decide⟩)

private theorem h21146 (s : Reads G) : Core.DefEq G.1 G.2 e8790 e2236 true :=
  baseFull (.defeq_red e8790 e2236 e2236 true true false (h21140 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.param 0)] [e2210,e2213,e2213]) s.elim0 s.plain0) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21147 (s : Reads G) : Core.DefEq G.1 G.2 e2236 e8790 true :=
  baseFull (.defeq_symm e2236 e8790 true true (h21146 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21149 (s : Reads G) : Core.Check G.1 G.2 e8770 e8794 :=
  baseFull (.check_app e8768 e8769 e8795 e8790 e8794 e2236 e8794 (h21127 s) (.inl rfl) (h21130 s) (fun _ => h21147 s) (by exact plugCorrect [e8769] rfl e8794 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21154 (s : Reads G) : Core.Check G.1 G.2 e8775 e8800 :=
  baseFull (.check_app e8770 e2548 e8794 e2210 e8793 e2210 e8800 (h21149 s) (.inl rfl) (h13763 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2548] rfl e8793 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21155 (s : Reads G) : Core.Check G.1 G.2 e8751 e8748 :=
  baseFull (.check_fvar 3 e8748 ⟨by decide, by decide⟩)

private theorem h21158 (s : Reads G) : Core.Check G.1 G.2 e8778 e8801 :=
  baseFull (.check_app e8775 e8751 e8800 e8748 e8799 e8748 e8801 (h21154 s) (.inl rfl) (h21155 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8751] rfl e8799 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21162 (s : Reads G) : Core.Check G.1 G.2 e8777 e8800 :=
  baseFull (.check_lam e8748 e8776 e8778 e8801 e8799 e3 3 Level.zero (by decide) (by exact plugCorrect [e8751] rfl e8776 0 (by decide)) (h21030 s) (.inl rfl) (h21158 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h21167 (s : Reads G) : Core.Check G.1 G.2 e8774 e8794 :=
  baseFull (.check_lam e2210 e8773 e8777 e8800 e8793 e0 2 (Level.param 0) (by decide) (by exact plugCorrect [e2548] rfl e8773 0 (by decide)) (h14 s) (.inl rfl) (h21162 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h21191 (s : Reads G) : Core.Check G.1 G.2 e8764 e8806 :=
  baseFull (.check_lam e2210 e8763 e8774 e8794 e8805 e0 1 (Level.param 0) (by decide) (by exact plugCorrect [e2213] rfl e8763 0 (by decide)) (h14 s) (.inl rfl) (h21167 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h21212 (s : Reads G) : Core.Check G.1 G.2 e1525 e8812 :=
  baseFull (.check_lam e0 e1524 e8764 e8806 e8811 e311 0 (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e2210] rfl e1524 0 (by decide)) (h7 s) (.inl rfl) (h21191 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h21222 (s : Reads G) : Core.Red G.1 G.2 e8798 e8787 :=
  baseFull (.red_beta e2210 e8766 e2548 e8787 (by exact plugCorrect [e2548] rfl e8766 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21223 (s : Reads G) : Core.Red G.1 G.2 e8801 e8813 :=
  baseFull (.red_app e8798 e8787 e8751 (h21222 s) ⟨by decide, by decide⟩)

private theorem h21224 (s : Reads G) : Core.Red G.1 G.2 e8813 e8749 :=
  baseFull (.red_beta e8748 e8749 e8751 e8749 (by exact plugCorrect [e8751] rfl e8749 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21225 (s : Reads G) : Core.Red G.1 G.2 e8801 e8749 :=
  baseFull (.red_trans e8801 e8813 e8749 (h21223 s) (h21224 s) ⟨by decide, by decide⟩)

private theorem h21229 (s : Reads G) : Core.DefEq G.1 G.2 e8801 e8749 true :=
  baseFull (.defeq_red e8801 e8749 e8749 true true false (h21225 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.param 0)] [e2210,e2548,e2213]) s.elim0 s.plain0) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21230 (s : Reads G) : Core.DefEq G.1 G.2 e8800 e8750 true :=
  baseFull (.defeq_pi e8748 e8748 e8799 e8749 e8801 e8749 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8751] rfl e8799 0 (by decide)) (by exact plugCorrect [e8751] rfl e8749 0 (by decide)) (fun _ => h21229 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h21231 (s : Reads G) : Core.DefEq G.1 G.2 e8794 e8747 true :=
  baseFull (.defeq_pi e2210 e2210 e8793 e8746 e8800 e8750 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e2548] rfl e8793 0 (by decide)) (by exact plugCorrect [e2548] rfl e8746 0 (by decide)) (fun _ => h21230 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h21232 (s : Reads G) : Core.DefEq G.1 G.2 e8806 e8743 true :=
  baseFull (.defeq_pi e2210 e2210 e8805 e8742 e8794 e8747 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e2213] rfl e8805 0 (by decide)) (by exact plugCorrect [e2213] rfl e8742 0 (by decide)) (fun _ => h21231 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h21233 (s : Reads G) : Core.DefEq G.1 G.2 e8812 e1505 true :=
  baseFull (.defeq_pi e0 e0 e8811 e1504 e8806 e8743 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e2210] rfl e8811 0 (by decide)) (by exact plugCorrect [e2210] rfl e1504 0 (by decide)) (fun _ => h21232 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e1505
def declValue : Expr := e1525
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "symm"),1,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 1; decide⟩ Level.zero
    ⟨_,h21036 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 1; decide⟩,_,h21212 s,.inr (relax (h21233 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 172 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "rec")
  | 397 => (ConLeche.Name.str .anonymous "rfl")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 964).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 964)) := by decide

end VLean.TermAdmission.NatProofEqSymm

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofCast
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
private abbrev e13 : Expr := (Expr.sort (Level.param 1))
private abbrev e14 : Expr := (Expr.const 170 [(Level.param 1)])
private abbrev e15 : Expr := (Expr.bvar 2)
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
private abbrev e26 : Expr := (Expr.bvar 3)
private abbrev e27 : Expr := (Expr.bvar 4)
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
private abbrev e6279 : Expr := (Expr.fvar 3 e2210)
private abbrev e8823 : Expr := (Expr.pi e311 e5)
private abbrev e1526 : Expr := (Expr.const 170 [(Level.succ (Level.param 0))])
private abbrev e8824 : Expr := (Expr.pi e0 e3)
private abbrev e8825 : Expr := (Expr.pi e0 e8824)
private abbrev e1527 : Expr := (Expr.app e1526 e0)
private abbrev e8814 : Expr := (Expr.app e1527 e2210)
private abbrev e8819 : Expr := (Expr.fvar 1 e0)
private abbrev e8820 : Expr := (Expr.app e8814 e8819)
private abbrev e8821 : Expr := (Expr.pi e2210 e8819)
private abbrev e2548 : Expr := (Expr.fvar 2 e2210)
private abbrev e8822 : Expr := (Expr.pi e8820 e8821)
private abbrev e8826 : Expr := (Expr.fvar 2 e8820)
private abbrev e4133 : Expr := (Expr.sort (Level.imax (Level.succ (Level.param 0)) (Level.param 0)))
private abbrev e8815 : Expr := (Expr.app e8814 e1)
private abbrev e8816 : Expr := (Expr.pi e2210 e15)
private abbrev e8817 : Expr := (Expr.pi e8815 e8816)
private abbrev e8818 : Expr := (Expr.pi e0 e8817)
private abbrev e8827 : Expr := (Expr.sort (Level.imax (Level.succ (Level.param 0)) (Level.imax (Level.succ (Level.param 0)) (Level.param 0))))
private abbrev e1528 : Expr := (Expr.app e1527 e2)
private abbrev e1529 : Expr := (Expr.app e1528 e1)
private abbrev e1530 : Expr := (Expr.pi e15 e15)
private abbrev e1531 : Expr := (Expr.pi e1529 e1530)
private abbrev e1532 : Expr := (Expr.pi e0 e1531)
private abbrev e1533 : Expr := (Expr.pi e0 e1532)
private abbrev e8847 : Expr := (Expr.app e1526 e15)
private abbrev e8848 : Expr := (Expr.app e8847 e2)
private abbrev e8849 : Expr := (Expr.app e8848 e1)
private abbrev e8850 : Expr := (Expr.pi e8849 e0)
private abbrev e8851 : Expr := (Expr.pi e2 e8850)
private abbrev e8852 : Expr := (Expr.const 171 [(Level.succ (Level.param 0))])
private abbrev e8853 : Expr := (Expr.app e8852 e15)
private abbrev e8854 : Expr := (Expr.app e8853 e2)
private abbrev e8855 : Expr := (Expr.app e21 e8854)
private abbrev e8856 : Expr := (Expr.app e1526 e27)
private abbrev e8857 : Expr := (Expr.app e8856 e26)
private abbrev e8858 : Expr := (Expr.app e8857 e1)
private abbrev e8859 : Expr := (Expr.pi e8858 e32)
private abbrev e8860 : Expr := (Expr.pi e26 e8859)
private abbrev e8861 : Expr := (Expr.pi e8855 e8860)
private abbrev e8862 : Expr := (Expr.pi e8851 e8861)
private abbrev e8863 : Expr := (Expr.pi e1 e8862)
private abbrev e8864 : Expr := (Expr.pi e311 e8863)
private abbrev e1534 : Expr := (Expr.const 172 [(Level.param 0),(Level.succ (Level.param 0))])
private abbrev e8865 : Expr := (Expr.pi e1529 e0)
private abbrev e8866 : Expr := (Expr.pi e0 e8865)
private abbrev e8867 : Expr := (Expr.app e8852 e0)
private abbrev e8868 : Expr := (Expr.app e8867 e2)
private abbrev e8869 : Expr := (Expr.app e21 e8868)
private abbrev e8870 : Expr := (Expr.app e1527 e26)
private abbrev e8871 : Expr := (Expr.app e8870 e1)
private abbrev e8872 : Expr := (Expr.pi e8871 e32)
private abbrev e8873 : Expr := (Expr.pi e0 e8872)
private abbrev e8874 : Expr := (Expr.pi e8869 e8873)
private abbrev e8875 : Expr := (Expr.pi e8866 e8874)
private abbrev e8876 : Expr := (Expr.pi e0 e8875)
private abbrev e1535 : Expr := (Expr.app e1534 e0)
private abbrev e8877 : Expr := (Expr.pi e8815 e0)
private abbrev e8878 : Expr := (Expr.pi e0 e8877)
private abbrev e8879 : Expr := (Expr.app e1 e2210)
private abbrev e8880 : Expr := (Expr.app e8867 e2210)
private abbrev e8881 : Expr := (Expr.app e8879 e8880)
private abbrev e8882 : Expr := (Expr.pi e8815 e32)
private abbrev e8883 : Expr := (Expr.pi e0 e8882)
private abbrev e8884 : Expr := (Expr.pi e8881 e8883)
private abbrev e8885 : Expr := (Expr.pi e8878 e8884)
private abbrev e8828 : Expr := (Expr.app e1535 e2210)
private abbrev e8887 : Expr := (Expr.pi e8820 e0)
private abbrev e8886 : Expr := (Expr.lam e8820 e8819)
private abbrev e8829 : Expr := (Expr.lam e8815 e2)
private abbrev e8830 : Expr := (Expr.lam e0 e8829)
private abbrev e8888 : Expr := (Expr.app e8830 e2210)
private abbrev e8889 : Expr := (Expr.app e8888 e8880)
private abbrev e8890 : Expr := (Expr.app e8830 e2)
private abbrev e8891 : Expr := (Expr.app e8890 e1)
private abbrev e8892 : Expr := (Expr.pi e8815 e8891)
private abbrev e8893 : Expr := (Expr.pi e0 e8892)
private abbrev e8894 : Expr := (Expr.pi e8889 e8893)
private abbrev e8831 : Expr := (Expr.app e8828 e8830)
private abbrev e8895 : Expr := (Expr.app e8814 e2210)
private abbrev e8896 : Expr := (Expr.lam e8895 e2210)
private abbrev e8897 : Expr := (Expr.app e8896 e8880)
private abbrev e8844 : Expr := (Expr.app e8831 e6279)
private abbrev e8898 : Expr := (Expr.app e8830 e8819)
private abbrev e8899 : Expr := (Expr.app e8898 e1)
private abbrev e8900 : Expr := (Expr.pi e8820 e8899)
private abbrev e8845 : Expr := (Expr.app e8844 e8819)
private abbrev e8901 : Expr := (Expr.app e8898 e8826)
private abbrev e8846 : Expr := (Expr.app e8845 e8826)
private abbrev e8902 : Expr := (Expr.pi e2210 e8901)
private abbrev e8832 : Expr := (Expr.app e8831 e1)
private abbrev e8838 : Expr := (Expr.app e8832 e8819)
private abbrev e8842 : Expr := (Expr.app e8838 e8826)
private abbrev e8843 : Expr := (Expr.lam e2210 e8842)
private abbrev e8903 : Expr := (Expr.app e8898 e2)
private abbrev e8904 : Expr := (Expr.pi e2210 e8903)
private abbrev e8905 : Expr := (Expr.pi e8820 e8904)
private abbrev e8839 : Expr := (Expr.app e8838 e2)
private abbrev e8840 : Expr := (Expr.lam e2210 e8839)
private abbrev e8841 : Expr := (Expr.lam e8820 e8840)
private abbrev e8906 : Expr := (Expr.app e8830 e15)
private abbrev e8907 : Expr := (Expr.app e8906 e2)
private abbrev e8908 : Expr := (Expr.pi e2210 e8907)
private abbrev e8909 : Expr := (Expr.pi e8815 e8908)
private abbrev e8910 : Expr := (Expr.pi e0 e8909)
private abbrev e8833 : Expr := (Expr.app e8832 e15)
private abbrev e8834 : Expr := (Expr.app e8833 e2)
private abbrev e8835 : Expr := (Expr.lam e2210 e8834)
private abbrev e8836 : Expr := (Expr.lam e8815 e8835)
private abbrev e8837 : Expr := (Expr.lam e0 e8836)
private abbrev e1537 : Expr := (Expr.app e1527 e27)
private abbrev e1538 : Expr := (Expr.app e1537 e1)
private abbrev e1539 : Expr := (Expr.lam e1538 e2)
private abbrev e1540 : Expr := (Expr.lam e0 e1539)
private abbrev e8911 : Expr := (Expr.app e1540 e15)
private abbrev e8912 : Expr := (Expr.app e8911 e2)
private abbrev e8913 : Expr := (Expr.pi e15 e8912)
private abbrev e8914 : Expr := (Expr.pi e1529 e8913)
private abbrev e8915 : Expr := (Expr.pi e0 e8914)
private abbrev e8916 : Expr := (Expr.pi e0 e8915)
private abbrev e1536 : Expr := (Expr.app e1535 e26)
private abbrev e1541 : Expr := (Expr.app e1536 e1540)
private abbrev e1542 : Expr := (Expr.app e1541 e1)
private abbrev e1543 : Expr := (Expr.app e1542 e15)
private abbrev e1544 : Expr := (Expr.app e1543 e2)
private abbrev e1545 : Expr := (Expr.lam e15 e1544)
private abbrev e1546 : Expr := (Expr.lam e1529 e1545)
private abbrev e1547 : Expr := (Expr.lam e0 e1546)
private abbrev e1548 : Expr := (Expr.lam e0 e1547)
private abbrev e8917 : Expr := (Expr.app e8886 e8826)

structure Reads (G : Context) : Prop where
  c0 : G.1.constType 170 1 e6 0
  c2 : G.1.constType 172 2 e38 0

private theorem h7 (s : Reads G) : Core.Check G.1 G.2 e0 e311 :=
  baseFull (.check_sort (Level.param 0) ⟨by decide, by decide⟩)

private theorem h14 (s : Reads G) : Core.Check G.1 G.2 e2210 e0 :=
  baseFull (.check_fvar 0 e0 ⟨by decide, by decide⟩)

private theorem h13766 (s : Reads G) : Core.Check G.1 G.2 e6279 e2210 :=
  baseFull (.check_fvar 3 e2210 ⟨by decide, by decide⟩)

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

private theorem h21270 (s : Reads G) : Core.Check G.1 G.2 e8821 e0 :=
  baseFull (.check_pi e2210 e8819 e8819 e0 e0 2 (Level.param 0) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e2548] rfl e8819 0 (by decide)) (h14 s) (.inl rfl) (h21265 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21271 (s : Reads G) : Core.Check G.1 G.2 e8822 e0 :=
  baseFull (.check_pi e8820 e8821 e8821 e3 e0 2 Level.zero (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e8826] rfl e8821 0 (by decide)) (h21267 s) (.inl rfl) (h21270 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21272 (s : Reads G) : Core.Check G.1 G.2 e8818 e4133 :=
  baseFull (.check_pi e0 e8817 e8822 e311 e0 1 (Level.succ (Level.param 0)) (Level.param 0) (Level.imax (Level.succ (Level.param 0)) (Level.param 0)) (by decide) (by exact plugCorrect [e8819] rfl e8817 0 (by decide)) (h7 s) (.inl rfl) (h21271 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21276 (s : Reads G) : Core.Check G.1 G.2 e1533 e8827 :=
  baseFull (.check_pi e0 e1532 e8818 e311 e4133 0 (Level.succ (Level.param 0)) (Level.imax (Level.succ (Level.param 0)) (Level.param 0)) (Level.imax (Level.succ (Level.param 0)) (Level.imax (Level.succ (Level.param 0)) (Level.param 0))) (by decide) (by exact plugCorrect [e2210] rfl e1532 0 (by decide)) (h7 s) (.inl rfl) (h21272 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21344 (s : Reads G) : Core.Check G.1 G.2 e1534 e8864 :=
  baseFull (.check_const 172 2 0 [(Level.param 0),(Level.succ (Level.param 0))] e38 e8864 rfl s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h21374 (s : Reads G) : Core.Check G.1 G.2 e1535 e8876 :=
  baseFull (.check_app e1534 e0 e8864 e311 e8863 e311 e8876 (h21344 s) (.inl rfl) (h7 s) (fun h => (h rfl).elim) (by exact plugCorrect [e0] rfl e8863 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21390 (s : Reads G) : Core.Check G.1 G.2 e8828 e8885 :=
  baseFull (.check_app e1535 e2210 e8876 e0 e8875 e0 e8885 (h21374 s) (.inl rfl) (h14 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2210] rfl e8875 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21395 (s : Reads G) : Core.Check G.1 G.2 e8886 e8887 :=
  baseFull (.check_lam e8820 e8819 e8819 e0 e0 e3 2 Level.zero (by decide) (by exact plugCorrect [e8826] rfl e8819 0 (by decide)) (h21267 s) (.inl rfl) (h21265 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h21401 (s : Reads G) : Core.Check G.1 G.2 e8830 e8878 :=
  baseFull (.check_lam e0 e8829 e8886 e8887 e8877 e311 1 (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e8819] rfl e8829 0 (by decide)) (h7 s) (.inl rfl) (h21395 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h21418 (s : Reads G) : Core.Check G.1 G.2 e8831 e8894 :=
  baseFull (.check_app e8828 e8830 e8885 e8878 e8884 e8878 e8894 (h21390 s) (.inl rfl) (h21401 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8830] rfl e8884 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21422 (s : Reads G) : Core.Red G.1 G.2 e8888 e8896 :=
  baseFull (.red_beta e0 e8829 e2210 e8896 (by exact plugCorrect [e2210] rfl e8829 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21423 (s : Reads G) : Core.Red G.1 G.2 e8889 e8897 :=
  baseFull (.red_app e8888 e8896 e8880 (h21422 s) ⟨by decide, by decide⟩)

private theorem h21425 (s : Reads G) : Core.Red G.1 G.2 e8897 e2210 :=
  baseFull (.red_beta e8895 e2210 e8880 e2210 (by exact plugCorrect [e8880] rfl e2210 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21426 (s : Reads G) : Core.Red G.1 G.2 e8889 e2210 :=
  baseFull (.red_trans e8889 e8897 e2210 (h21423 s) (h21425 s) ⟨by decide, by decide⟩)

private theorem h21427 (s : Reads G) : Core.DefEq G.1 G.2 e8889 e2210 true :=
  baseFull (.defeq_red e8889 e2210 e2210 true true false (h21426 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e2210 [] (Spine.spine_head e2210 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21428 (s : Reads G) : Core.DefEq G.1 G.2 e2210 e8889 true :=
  baseFull (.defeq_symm e2210 e8889 true true (h21427 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21430 (s : Reads G) : Core.Check G.1 G.2 e8844 e8893 :=
  baseFull (.check_app e8831 e6279 e8894 e8889 e8893 e2210 e8893 (h21418 s) (.inl rfl) (h13766 s) (fun _ => h21428 s) (by exact plugCorrect [e6279] rfl e8893 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21436 (s : Reads G) : Core.Check G.1 G.2 e8845 e8900 :=
  baseFull (.check_app e8844 e8819 e8893 e0 e8892 e0 e8900 (h21430 s) (.inl rfl) (h21265 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8819] rfl e8892 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21437 (s : Reads G) : Core.Check G.1 G.2 e8826 e8820 :=
  baseFull (.check_fvar 2 e8820 ⟨by decide, by decide⟩)

private theorem h21441 (s : Reads G) : Core.Check G.1 G.2 e8846 e8901 :=
  baseFull (.check_app e8845 e8826 e8900 e8820 e8899 e8820 e8901 (h21436 s) (.inl rfl) (h21437 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8826] rfl e8899 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21443 (s : Reads G) : Core.Check G.1 G.2 e8843 e8902 :=
  baseFull (.check_lam e2210 e8842 e8846 e8901 e8901 e0 3 (Level.param 0) (by decide) (by exact plugCorrect [e6279] rfl e8842 0 (by decide)) (h14 s) (.inl rfl) (h21441 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h21449 (s : Reads G) : Core.Check G.1 G.2 e8841 e8905 :=
  baseFull (.check_lam e8820 e8840 e8843 e8902 e8904 e3 2 Level.zero (by decide) (by exact plugCorrect [e8826] rfl e8840 0 (by decide)) (h21267 s) (.inl rfl) (h21443 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h21458 (s : Reads G) : Core.Check G.1 G.2 e8837 e8910 :=
  baseFull (.check_lam e0 e8836 e8841 e8905 e8909 e311 1 (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e8819] rfl e8836 0 (by decide)) (h7 s) (.inl rfl) (h21449 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h21475 (s : Reads G) : Core.Check G.1 G.2 e1548 e8916 :=
  baseFull (.check_lam e0 e1547 e8837 e8910 e8915 e311 0 (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e2210] rfl e1547 0 (by decide)) (h7 s) (.inl rfl) (h21458 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h21490 (s : Reads G) : Core.Red G.1 G.2 e8898 e8886 :=
  baseFull (.red_beta e0 e8829 e8819 e8886 (by exact plugCorrect [e8819] rfl e8829 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21491 (s : Reads G) : Core.Red G.1 G.2 e8901 e8917 :=
  baseFull (.red_app e8898 e8886 e8826 (h21490 s) ⟨by decide, by decide⟩)

private theorem h21492 (s : Reads G) : Core.Red G.1 G.2 e8917 e8819 :=
  baseFull (.red_beta e8820 e8819 e8826 e8819 (by exact plugCorrect [e8826] rfl e8819 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21493 (s : Reads G) : Core.Red G.1 G.2 e8901 e8819 :=
  baseFull (.red_trans e8901 e8917 e8819 (h21491 s) (h21492 s) ⟨by decide, by decide⟩)

private theorem h21496 (s : Reads G) : Core.DefEq G.1 G.2 e8901 e8819 true :=
  baseFull (.defeq_red e8901 e8819 e8819 true true false (h21493 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e8819 [] (Spine.spine_head e8819 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21497 (s : Reads G) : Core.DefEq G.1 G.2 e8902 e8821 true :=
  baseFull (.defeq_pi e2210 e2210 e8901 e8819 e8901 e8819 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6279] rfl e8901 0 (by decide)) (by exact plugCorrect [e6279] rfl e8819 0 (by decide)) (fun _ => h21496 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h21498 (s : Reads G) : Core.DefEq G.1 G.2 e8905 e8822 true :=
  baseFull (.defeq_pi e8820 e8820 e8904 e8821 e8902 e8821 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8826] rfl e8904 0 (by decide)) (by exact plugCorrect [e8826] rfl e8821 0 (by decide)) (fun _ => h21497 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h21499 (s : Reads G) : Core.DefEq G.1 G.2 e8910 e8818 true :=
  baseFull (.defeq_pi e0 e0 e8909 e8817 e8905 e8822 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8819] rfl e8909 0 (by decide)) (by exact plugCorrect [e8819] rfl e8817 0 (by decide)) (fun _ => h21498 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h21500 (s : Reads G) : Core.DefEq G.1 G.2 e8916 e1533 true :=
  baseFull (.defeq_pi e0 e0 e8915 e1532 e8910 e8818 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e2210] rfl e8915 0 (by decide)) (by exact plugCorrect [e2210] rfl e1532 0 (by decide)) (fun _ => h21499 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e1533
def declValue : Expr := e1548
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str .anonymous "cast"),1,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 1; decide⟩ (Level.imax (Level.succ (Level.param 0)) (Level.imax (Level.succ (Level.param 0)) (Level.param 0)))
    ⟨_,h21276 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 1; decide⟩,_,h21475 s,.inr (relax (h21500 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 172 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "rec")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 968).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 968)) := by decide

end VLean.TermAdmission.NatProofCast

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatDecEqMatch_1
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
private abbrev e41 : Expr := (Expr.pi e40 e0)
private abbrev e42 : Expr := (Expr.const 16 [])
private abbrev e563 : Expr := (Expr.app e2 e42)
private abbrev e15 : Expr := (Expr.bvar 2)
private abbrev e44 : Expr := (Expr.const 17 [])
private abbrev e564 : Expr := (Expr.app e15 e44)
private abbrev e26 : Expr := (Expr.bvar 3)
private abbrev e184 : Expr := (Expr.app e26 e15)
private abbrev e565 : Expr := (Expr.pi e564 e184)
private abbrev e566 : Expr := (Expr.pi e563 e565)
private abbrev e567 : Expr := (Expr.pi e40 e566)
private abbrev e568 : Expr := (Expr.pi e41 e567)
private abbrev e2378 : Expr := (Expr.fvar 1 e40)
private abbrev e3555 : Expr := (Expr.pi e39 e5)
private abbrev e361 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e849 : Expr := (Expr.pi e40 e3)
private abbrev e3556 : Expr := (Expr.pi e40 e849)
private abbrev e362 : Expr := (Expr.app e361 e40)
private abbrev e4263 : Expr := (Expr.fvar 2 e40)
private abbrev e2367 : Expr := (Expr.fvar 0 e40)
private abbrev e5209 : Expr := (Expr.app e362 e2378)
private abbrev e5210 : Expr := (Expr.app e5209 e44)
private abbrev e5200 : Expr := (Expr.fvar 0 e849)
private abbrev e5201 : Expr := (Expr.app e5200 e44)
private abbrev e5211 : Expr := (Expr.pi e5210 e5201)
private abbrev e5217 : Expr := (Expr.fvar 2 e5210)
private abbrev e5212 : Expr := (Expr.app e5209 e42)
private abbrev e5203 : Expr := (Expr.app e5200 e42)
private abbrev e5213 : Expr := (Expr.pi e5212 e5203)
private abbrev e5219 : Expr := (Expr.fvar 2 e5212)
private abbrev e5214 : Expr := (Expr.app e5200 e2378)
private abbrev e5215 : Expr := (Expr.pi e5213 e5214)
private abbrev e5220 : Expr := (Expr.fvar 2 e5213)
private abbrev e5216 : Expr := (Expr.pi e5211 e5215)
private abbrev e5218 : Expr := (Expr.fvar 2 e5211)
private abbrev e850 : Expr := (Expr.app e362 e1)
private abbrev e851 : Expr := (Expr.app e850 e44)
private abbrev e5202 : Expr := (Expr.pi e851 e5201)
private abbrev e853 : Expr := (Expr.app e362 e2)
private abbrev e854 : Expr := (Expr.app e853 e42)
private abbrev e5204 : Expr := (Expr.pi e854 e5203)
private abbrev e5205 : Expr := (Expr.app e5200 e15)
private abbrev e5206 : Expr := (Expr.pi e5204 e5205)
private abbrev e5207 : Expr := (Expr.pi e5202 e5206)
private abbrev e5208 : Expr := (Expr.pi e40 e5207)
private abbrev e852 : Expr := (Expr.pi e851 e564)
private abbrev e580 : Expr := (Expr.app e26 e42)
private abbrev e855 : Expr := (Expr.pi e854 e580)
private abbrev e856 : Expr := (Expr.pi e855 e184)
private abbrev e857 : Expr := (Expr.pi e852 e856)
private abbrev e858 : Expr := (Expr.pi e40 e857)
private abbrev e859 : Expr := (Expr.pi e849 e858)
private abbrev e5262 : Expr := (Expr.pi e849 e567)
private abbrev e860 : Expr := (Expr.const 157 [Level.zero])
private abbrev e5263 : Expr := (Expr.app e5209 e4263)
private abbrev e5264 : Expr := (Expr.app e5200 e4263)
private abbrev e5265 : Expr := (Expr.pi e5263 e5264)
private abbrev e5266 : Expr := (Expr.fvar 3 e5263)
private abbrev e5234 : Expr := (Expr.app e5209 e1)
private abbrev e5221 : Expr := (Expr.app e5200 e2)
private abbrev e5235 : Expr := (Expr.pi e5234 e5221)
private abbrev e5236 : Expr := (Expr.lam e40 e5235)
private abbrev e5267 : Expr := (Expr.app e5236 e42)
private abbrev e5268 : Expr := (Expr.app e5236 e44)
private abbrev e5269 : Expr := (Expr.app e5236 e15)
private abbrev e5270 : Expr := (Expr.pi e5268 e5269)
private abbrev e5271 : Expr := (Expr.pi e5267 e5270)
private abbrev e5272 : Expr := (Expr.pi e40 e5271)
private abbrev e5237 : Expr := (Expr.app e860 e5236)
private abbrev e5258 : Expr := (Expr.fvar 4 e40)
private abbrev e5273 : Expr := (Expr.app e5236 e5258)
private abbrev e5274 : Expr := (Expr.pi e5268 e5273)
private abbrev e5275 : Expr := (Expr.pi e5267 e5274)
private abbrev e5259 : Expr := (Expr.app e5237 e5258)
private abbrev e5252 : Expr := (Expr.fvar 3 e5213)
private abbrev e5260 : Expr := (Expr.app e5259 e5252)
private abbrev e5261 : Expr := (Expr.app e5260 e5218)
private abbrev e5276 : Expr := (Expr.app e5236 e1)
private abbrev e5277 : Expr := (Expr.pi e40 e5276)
private abbrev e5238 : Expr := (Expr.app e5237 e1)
private abbrev e5253 : Expr := (Expr.app e5238 e5252)
private abbrev e5254 : Expr := (Expr.app e5253 e5218)
private abbrev e5255 : Expr := (Expr.lam e40 e5254)
private abbrev e5278 : Expr := (Expr.app e5236 e2378)
private abbrev e5256 : Expr := (Expr.app e5255 e2378)
private abbrev e5279 : Expr := (Expr.app e5209 e2378)
private abbrev e5280 : Expr := (Expr.pi e5279 e5214)
private abbrev e3566 : Expr := (Expr.app e361 e2)
private abbrev e3567 : Expr := (Expr.app e3566 e1)
private abbrev e3568 : Expr := (Expr.app e3567 e1)
private abbrev e3569 : Expr := (Expr.pi e1 e3568)
private abbrev e3570 : Expr := (Expr.pi e39 e3569)
private abbrev e872 : Expr := (Expr.const 171 [(Level.succ Level.zero)])
private abbrev e3571 : Expr := (Expr.app e850 e1)
private abbrev e3572 : Expr := (Expr.pi e40 e3571)
private abbrev e873 : Expr := (Expr.app e872 e40)
private abbrev e5243 : Expr := (Expr.app e873 e2378)
private abbrev e5257 : Expr := (Expr.app e5256 e5243)
private abbrev e5239 : Expr := (Expr.app e5238 e2)
private abbrev e5247 : Expr := (Expr.app e5239 e5218)
private abbrev e5248 : Expr := (Expr.lam e40 e5247)
private abbrev e5249 : Expr := (Expr.app e5248 e2378)
private abbrev e5250 : Expr := (Expr.app e5249 e5243)
private abbrev e5251 : Expr := (Expr.lam e5213 e5250)
private abbrev e5240 : Expr := (Expr.app e5239 e15)
private abbrev e5241 : Expr := (Expr.lam e40 e5240)
private abbrev e5242 : Expr := (Expr.app e5241 e2378)
private abbrev e5244 : Expr := (Expr.app e5242 e5243)
private abbrev e5245 : Expr := (Expr.lam e5213 e5244)
private abbrev e5246 : Expr := (Expr.lam e5211 e5245)
private abbrev e27 : Expr := (Expr.bvar 4)
private abbrev e861 : Expr := (Expr.app e362 e27)
private abbrev e862 : Expr := (Expr.app e861 e1)
private abbrev e5222 : Expr := (Expr.pi e862 e5221)
private abbrev e5223 : Expr := (Expr.lam e40 e5222)
private abbrev e5224 : Expr := (Expr.app e860 e5223)
private abbrev e5225 : Expr := (Expr.app e5224 e1)
private abbrev e5226 : Expr := (Expr.app e5225 e2)
private abbrev e5227 : Expr := (Expr.app e5226 e15)
private abbrev e5228 : Expr := (Expr.lam e40 e5227)
private abbrev e5229 : Expr := (Expr.app e5228 e15)
private abbrev e874 : Expr := (Expr.app e873 e15)
private abbrev e5230 : Expr := (Expr.app e5229 e874)
private abbrev e5231 : Expr := (Expr.lam e5204 e5230)
private abbrev e5232 : Expr := (Expr.lam e5202 e5231)
private abbrev e5233 : Expr := (Expr.lam e40 e5232)
private abbrev e219 : Expr := (Expr.bvar 6)
private abbrev e863 : Expr := (Expr.app e219 e2)
private abbrev e864 : Expr := (Expr.pi e862 e863)
private abbrev e865 : Expr := (Expr.lam e40 e864)
private abbrev e866 : Expr := (Expr.app e860 e865)
private abbrev e867 : Expr := (Expr.app e866 e1)
private abbrev e868 : Expr := (Expr.app e867 e2)
private abbrev e869 : Expr := (Expr.app e868 e15)
private abbrev e870 : Expr := (Expr.lam e40 e869)
private abbrev e871 : Expr := (Expr.app e870 e15)
private abbrev e875 : Expr := (Expr.app e871 e874)
private abbrev e876 : Expr := (Expr.lam e855 e875)
private abbrev e877 : Expr := (Expr.lam e852 e876)
private abbrev e878 : Expr := (Expr.lam e40 e877)
private abbrev e879 : Expr := (Expr.lam e849 e878)

structure Reads (G : Context) : Prop where
  c0 : G.1.constType 170 1 e6 0
  c1 : G.1.constType 171 1 e12 0
  c3 : G.1.constType 15 0 e39 0
  c4 : G.1.constType 16 0 e40 0
  c5 : G.1.constType 17 0 e40 0
  c47 : G.1.constType 157 1 e568 0

private theorem h17 (s : Reads G) : Core.Check G.1 G.2 e3 e39 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h641 (s : Reads G) : Core.Check G.1 G.2 e40 e39 :=
  baseFull (.check_const 15 0 0 [] e39 e39 rfl s.c3 (by lv) ⟨by decide, by decide⟩)

private theorem h662 (s : Reads G) : Core.Check G.1 G.2 e42 e40 :=
  baseFull (.check_const 16 0 0 [] e40 e40 rfl s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h666 (s : Reads G) : Core.Check G.1 G.2 e44 e40 :=
  baseFull (.check_const 17 0 0 [] e40 e40 rfl s.c5 (by lv) ⟨by decide, by decide⟩)

private theorem h674 (s : Reads G) : Core.Check G.1 G.2 e2378 e40 :=
  baseFull (.check_fvar 1 e40 ⟨by decide, by decide⟩)

private theorem h5114 (s : Reads G) : Core.Check G.1 G.2 e361 e3555 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e6 e3555 rfl s.c0 (by lv) ⟨by decide, by decide⟩)

private theorem h5121 (s : Reads G) : Core.Check G.1 G.2 e362 e3556 :=
  baseFull (.check_app e361 e40 e3555 e39 e5 e39 e3556 (h5114 s) (.inl rfl) (h641 s) (fun h => (h rfl).elim) (by exact plugCorrect [e40] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7449 (s : Reads G) : Core.Check G.1 G.2 e4263 e40 :=
  baseFull (.check_fvar 2 e40 ⟨by decide, by decide⟩)

private theorem h10659 (s : Reads G) : Core.Check G.1 G.2 e849 e39 :=
  baseFull (.check_pi e40 e3 e3 e39 e39 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e2367] rfl e3 0 (by decide)) (h641 s) (.inl rfl) (h17 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10695 (s : Reads G) : Core.Check G.1 G.2 e5209 e849 :=
  baseFull (.check_app e362 e2378 e3556 e40 e849 e40 e849 (h5121 s) (.inl rfl) (h674 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2378] rfl e849 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10696 (s : Reads G) : Core.Check G.1 G.2 e5210 e3 :=
  baseFull (.check_app e5209 e44 e849 e40 e3 e40 e3 (h10695 s) (.inl rfl) (h666 s) (fun h => (h rfl).elim) (by exact plugCorrect [e44] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10698 (s : Reads G) : Core.Check G.1 G.2 e5200 e849 :=
  baseFull (.check_fvar 0 e849 ⟨by decide, by decide⟩)

private theorem h10699 (s : Reads G) : Core.Check G.1 G.2 e5201 e3 :=
  baseFull (.check_app e5200 e44 e849 e40 e3 e40 e3 (h10698 s) (.inl rfl) (h666 s) (fun h => (h rfl).elim) (by exact plugCorrect [e44] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10700 (s : Reads G) : Core.Check G.1 G.2 e5211 e3 :=
  baseFull (.check_pi e5210 e5201 e5201 e3 e3 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5217] rfl e5201 0 (by decide)) (h10696 s) (.inl rfl) (h10699 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10702 (s : Reads G) : Core.Check G.1 G.2 e5212 e3 :=
  baseFull (.check_app e5209 e42 e849 e40 e3 e40 e3 (h10695 s) (.inl rfl) (h662 s) (fun h => (h rfl).elim) (by exact plugCorrect [e42] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10704 (s : Reads G) : Core.Check G.1 G.2 e5203 e3 :=
  baseFull (.check_app e5200 e42 e849 e40 e3 e40 e3 (h10698 s) (.inl rfl) (h662 s) (fun h => (h rfl).elim) (by exact plugCorrect [e42] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10705 (s : Reads G) : Core.Check G.1 G.2 e5213 e3 :=
  baseFull (.check_pi e5212 e5203 e5203 e3 e3 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5219] rfl e5203 0 (by decide)) (h10702 s) (.inl rfl) (h10704 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10707 (s : Reads G) : Core.Check G.1 G.2 e5214 e3 :=
  baseFull (.check_app e5200 e2378 e849 e40 e3 e40 e3 (h10698 s) (.inl rfl) (h674 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2378] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10708 (s : Reads G) : Core.Check G.1 G.2 e5215 e3 :=
  baseFull (.check_pi e5213 e5214 e5214 e3 e3 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5220] rfl e5214 0 (by decide)) (h10705 s) (.inl rfl) (h10707 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10709 (s : Reads G) : Core.Check G.1 G.2 e5216 e3 :=
  baseFull (.check_pi e5211 e5215 e5215 e3 e3 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5218] rfl e5215 0 (by decide)) (h10700 s) (.inl rfl) (h10708 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10710 (s : Reads G) : Core.Check G.1 G.2 e5208 e3 :=
  baseFull (.check_pi e40 e5207 e5216 e39 e3 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e2378] rfl e5207 0 (by decide)) (h641 s) (.inl rfl) (h10709 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10711 (s : Reads G) : Core.Check G.1 G.2 e859 e3 :=
  baseFull (.check_pi e849 e858 e5208 e39 e3 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e5200] rfl e858 0 (by decide)) (h10659 s) (.inl rfl) (h10710 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10796 (s : Reads G) : Core.Check G.1 G.2 e860 e5262 :=
  baseFull (.check_const 157 1 0 [Level.zero] e568 e5262 rfl s.c47 (by lv) ⟨by decide, by decide⟩)

private theorem h10803 (s : Reads G) : Core.Check G.1 G.2 e5263 e3 :=
  baseFull (.check_app e5209 e4263 e849 e40 e3 e40 e3 (h10695 s) (.inl rfl) (h7449 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4263] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10805 (s : Reads G) : Core.Check G.1 G.2 e5264 e3 :=
  baseFull (.check_app e5200 e4263 e849 e40 e3 e40 e3 (h10698 s) (.inl rfl) (h7449 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4263] rfl e3 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10806 (s : Reads G) : Core.Check G.1 G.2 e5265 e3 :=
  baseFull (.check_pi e5263 e5264 e5264 e3 e3 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5266] rfl e5264 0 (by decide)) (h10803 s) (.inl rfl) (h10805 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10808 (s : Reads G) : Core.Check G.1 G.2 e5236 e849 :=
  baseFull (.check_lam e40 e5235 e5265 e3 e3 e39 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4263] rfl e5235 0 (by decide)) (h641 s) (.inl rfl) (h10806 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10823 (s : Reads G) : Core.Check G.1 G.2 e5237 e5272 :=
  baseFull (.check_app e860 e5236 e5262 e849 e567 e849 e5272 (h10796 s) (.inl rfl) (h10808 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5236] rfl e567 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10824 (s : Reads G) : Core.Check G.1 G.2 e5258 e40 :=
  baseFull (.check_fvar 4 e40 ⟨by decide, by decide⟩)

private theorem h10832 (s : Reads G) : Core.Check G.1 G.2 e5259 e5275 :=
  baseFull (.check_app e5237 e5258 e5272 e40 e5271 e40 e5275 (h10823 s) (.inl rfl) (h10824 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5258] rfl e5271 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10833 (s : Reads G) : Core.Check G.1 G.2 e5252 e5213 :=
  baseFull (.check_fvar 3 e5213 ⟨by decide, by decide⟩)

private theorem h10839 (s : Reads G) : Core.Red G.1 G.2 e5267 e5213 :=
  baseFull (.red_beta e40 e5235 e42 e5213 (by exact plugCorrect [e42] rfl e5235 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10842 (s : Reads G) : Core.DefEq G.1 G.2 e5267 e5213 true :=
  baseFull (.defeq_red e5267 e5213 e5213 true true false (h10839 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e5213 [] (Spine.spine_head e5213 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10843 (s : Reads G) : Core.DefEq G.1 G.2 e5213 e5267 true :=
  baseFull (.defeq_symm e5213 e5267 true true (h10842 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10845 (s : Reads G) : Core.Check G.1 G.2 e5260 e5274 :=
  baseFull (.check_app e5259 e5252 e5275 e5267 e5274 e5213 e5274 (h10832 s) (.inl rfl) (h10833 s) (fun _ => h10843 s) (by exact plugCorrect [e5252] rfl e5274 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10846 (s : Reads G) : Core.Check G.1 G.2 e5218 e5211 :=
  baseFull (.check_fvar 2 e5211 ⟨by decide, by decide⟩)

private theorem h10852 (s : Reads G) : Core.Red G.1 G.2 e5268 e5211 :=
  baseFull (.red_beta e40 e5235 e44 e5211 (by exact plugCorrect [e44] rfl e5235 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10855 (s : Reads G) : Core.DefEq G.1 G.2 e5268 e5211 true :=
  baseFull (.defeq_red e5268 e5211 e5211 true true false (h10852 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e5211 [] (Spine.spine_head e5211 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10856 (s : Reads G) : Core.DefEq G.1 G.2 e5211 e5268 true :=
  baseFull (.defeq_symm e5211 e5268 true true (h10855 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10858 (s : Reads G) : Core.Check G.1 G.2 e5261 e5273 :=
  baseFull (.check_app e5260 e5218 e5274 e5268 e5273 e5211 e5273 (h10845 s) (.inl rfl) (h10846 s) (fun _ => h10856 s) (by exact plugCorrect [e5218] rfl e5273 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10862 (s : Reads G) : Core.Check G.1 G.2 e5255 e5277 :=
  baseFull (.check_lam e40 e5254 e5261 e5273 e5276 e39 4 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5258] rfl e5254 0 (by decide)) (h641 s) (.inl rfl) (h10858 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10865 (s : Reads G) : Core.Check G.1 G.2 e5256 e5278 :=
  baseFull (.check_app e5255 e2378 e5277 e40 e5276 e40 e5278 (h10862 s) (.inl rfl) (h674 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2378] rfl e5276 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10871 (s : Reads G) : Core.Red G.1 G.2 e5278 e5280 :=
  baseFull (.red_beta e40 e5235 e2378 e5280 (by exact plugCorrect [e2378] rfl e5235 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10872 (s : Reads G) : Core.Check G.1 G.2 e872 e3570 :=
  baseFull (.check_const 171 1 0 [(Level.succ Level.zero)] e12 e3570 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h10873 (s : Reads G) : Core.Check G.1 G.2 e873 e3572 :=
  baseFull (.check_app e872 e40 e3570 e39 e3569 e39 e3572 (h10872 s) (.inl rfl) (h641 s) (fun h => (h rfl).elim) (by exact plugCorrect [e40] rfl e3569 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10875 (s : Reads G) : Core.Check G.1 G.2 e5243 e5279 :=
  baseFull (.check_app e873 e2378 e3572 e40 e3571 e40 e5279 (h10873 s) (.inl rfl) (h674 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2378] rfl e3571 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10877 (s : Reads G) : Core.Check G.1 G.2 e5257 e5214 :=
  baseFull (.check_app e5256 e5243 e5278 e5279 e5214 e5279 e5214 (h10865 s) (.inr (h10871 s)) (h10875 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5243] rfl e5214 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10879 (s : Reads G) : Core.Check G.1 G.2 e5251 e5215 :=
  baseFull (.check_lam e5213 e5250 e5257 e5214 e5214 e3 3 Level.zero (by decide) (by exact plugCorrect [e5252] rfl e5250 0 (by decide)) (h10705 s) (.inl rfl) (h10877 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10881 (s : Reads G) : Core.Check G.1 G.2 e5246 e5216 :=
  baseFull (.check_lam e5211 e5245 e5251 e5215 e5215 e3 2 Level.zero (by decide) (by exact plugCorrect [e5218] rfl e5245 0 (by decide)) (h10700 s) (.inl rfl) (h10879 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10900 (s : Reads G) : Core.Check G.1 G.2 e5233 e5208 :=
  baseFull (.check_lam e40 e5232 e5246 e5216 e5207 e39 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e2378] rfl e5232 0 (by decide)) (h641 s) (.inl rfl) (h10881 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10917 (s : Reads G) : Core.Check G.1 G.2 e879 e859 :=
  baseFull (.check_lam e849 e878 e5233 e5208 e858 e39 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5200] rfl e878 0 (by decide)) (h10659 s) (.inl rfl) (h10900 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e859
def declValue : Expr := e879
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "decEq") "match_1"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h10711 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h10917 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 15 => (ConLeche.Name.str .anonymous "Bool")
  | 157 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "casesOn")
  | 16 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "false")
  | 17 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "true")
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 171 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "refl")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 949).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 949)) := by decide

end VLean.TermAdmission.NatProofNatDecEqMatch_1

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofBoolCtorIdx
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


private abbrev e39 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e40 : Expr := (Expr.const 15 [])
private abbrev e0 : Expr := (Expr.sort (Level.param 0))
private abbrev e41 : Expr := (Expr.pi e40 e0)
private abbrev e2 : Expr := (Expr.bvar 1)
private abbrev e42 : Expr := (Expr.const 16 [])
private abbrev e563 : Expr := (Expr.app e2 e42)
private abbrev e15 : Expr := (Expr.bvar 2)
private abbrev e44 : Expr := (Expr.const 17 [])
private abbrev e564 : Expr := (Expr.app e15 e44)
private abbrev e26 : Expr := (Expr.bvar 3)
private abbrev e184 : Expr := (Expr.app e26 e15)
private abbrev e565 : Expr := (Expr.pi e564 e184)
private abbrev e566 : Expr := (Expr.pi e563 e565)
private abbrev e567 : Expr := (Expr.pi e40 e566)
private abbrev e568 : Expr := (Expr.pi e41 e567)
private abbrev e51 : Expr := (Expr.const 0 [])
private abbrev e386 : Expr := (Expr.natLit 0)
private abbrev e2367 : Expr := (Expr.fvar 0 e40)
private abbrev e1088 : Expr := (Expr.pi e40 e51)
private abbrev e4396 : Expr := (Expr.pi e40 e39)
private abbrev e6682 : Expr := (Expr.pi e4396 e567)
private abbrev e1089 : Expr := (Expr.const 157 [(Level.succ Level.zero)])
private abbrev e1090 : Expr := (Expr.lam e40 e51)
private abbrev e6683 : Expr := (Expr.app e1090 e42)
private abbrev e6684 : Expr := (Expr.app e1090 e44)
private abbrev e6685 : Expr := (Expr.app e1090 e15)
private abbrev e6686 : Expr := (Expr.pi e6684 e6685)
private abbrev e6687 : Expr := (Expr.pi e6683 e6686)
private abbrev e6688 : Expr := (Expr.pi e40 e6687)
private abbrev e1091 : Expr := (Expr.app e1089 e1090)
private abbrev e6689 : Expr := (Expr.app e1090 e2367)
private abbrev e6690 : Expr := (Expr.pi e6684 e6689)
private abbrev e6691 : Expr := (Expr.pi e6683 e6690)
private abbrev e6679 : Expr := (Expr.app e1091 e2367)
private abbrev e6680 : Expr := (Expr.app e6679 e386)
private abbrev e1094 : Expr := (Expr.natLit 1)
private abbrev e6681 : Expr := (Expr.app e6680 e1094)
private abbrev e1 : Expr := (Expr.bvar 0)
private abbrev e6692 : Expr := (Expr.app e1090 e1)
private abbrev e6693 : Expr := (Expr.pi e40 e6692)
private abbrev e1092 : Expr := (Expr.app e1091 e1)
private abbrev e1093 : Expr := (Expr.app e1092 e386)
private abbrev e1095 : Expr := (Expr.app e1093 e1094)
private abbrev e1096 : Expr := (Expr.lam e40 e1095)

structure Reads (G : Context) : Prop where
  c3 : G.1.constType 15 0 e39 0
  c7 : G.1.constType 0 0 e39 0
  c47 : G.1.constType 157 1 e568 0
  plain7 : G.1.natOpClass 0 = 0
  elim7 : G.1.eliminator 0 = false
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true

private theorem h641 (s : Reads G) : Core.Check G.1 G.2 e40 e39 :=
  baseFull (.check_const 15 0 0 [] e39 e39 rfl s.c3 (by lv) ⟨by decide, by decide⟩)

private theorem h866 (s : Reads G) : Core.Check G.1 G.2 e51 e39 :=
  baseFull (.check_const 0 0 0 [] e39 e39 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h5330 (s : Reads G) : Core.Check G.1 G.2 e386 e51 :=
  baseFull (.check_nat 0 0 0 e39 (by unfold natBounded; decide) s.natAddr s.c7 s.nat ⟨by decide, by decide⟩)

private theorem h7068 (s : Reads G) : Core.Check G.1 G.2 e2367 e40 :=
  baseFull (.check_fvar 0 e40 ⟨by decide, by decide⟩)

private theorem h14899 (s : Reads G) : Core.Check G.1 G.2 e1088 e39 :=
  baseFull (.check_pi e40 e51 e51 e39 e39 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e2367] rfl e51 0 (by decide)) (h641 s) (.inl rfl) (h866 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h14909 (s : Reads G) : Core.Check G.1 G.2 e1089 e6682 :=
  baseFull (.check_const 157 1 0 [(Level.succ Level.zero)] e568 e6682 rfl s.c47 (by lv) ⟨by decide, by decide⟩)

private theorem h14910 (s : Reads G) : Core.Check G.1 G.2 e1090 e4396 :=
  baseFull (.check_lam e40 e51 e51 e39 e39 e39 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e2367] rfl e51 0 (by decide)) (h641 s) (.inl rfl) (h866 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14925 (s : Reads G) : Core.Check G.1 G.2 e1091 e6688 :=
  baseFull (.check_app e1089 e1090 e6682 e4396 e567 e4396 e6688 (h14909 s) (.inl rfl) (h14910 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1090] rfl e567 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14933 (s : Reads G) : Core.Check G.1 G.2 e6679 e6691 :=
  baseFull (.check_app e1091 e2367 e6688 e40 e6687 e40 e6691 (h14925 s) (.inl rfl) (h7068 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2367] rfl e6687 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14935 (s : Reads G) : Core.Red G.1 G.2 e6683 e51 :=
  baseFull (.red_beta e40 e51 e42 e51 (by exact plugCorrect [e42] rfl e51 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14936 (s : Reads G) : Core.DefEq G.1 G.2 e6683 e51 true :=
  baseFull (.defeq_red e6683 e51 e51 true true false (h14935 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 0 [] []) s.elim7 s.plain7) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14937 (s : Reads G) : Core.DefEq G.1 G.2 e51 e6683 true :=
  baseFull (.defeq_symm e51 e6683 true true (h14936 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14939 (s : Reads G) : Core.Check G.1 G.2 e6680 e6690 :=
  baseFull (.check_app e6679 e386 e6691 e6683 e6690 e51 e6690 (h14933 s) (.inl rfl) (h5330 s) (fun _ => h14937 s) (by exact plugCorrect [e386] rfl e6690 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14940 (s : Reads G) : Core.Check G.1 G.2 e1094 e51 :=
  baseFull (.check_nat 1 0 0 e39 (by unfold natBounded; decide) s.natAddr s.c7 s.nat ⟨by decide, by decide⟩)

private theorem h14942 (s : Reads G) : Core.Red G.1 G.2 e6684 e51 :=
  baseFull (.red_beta e40 e51 e44 e51 (by exact plugCorrect [e44] rfl e51 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14943 (s : Reads G) : Core.DefEq G.1 G.2 e6684 e51 true :=
  baseFull (.defeq_red e6684 e51 e51 true true false (h14942 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 0 [] []) s.elim7 s.plain7) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14944 (s : Reads G) : Core.DefEq G.1 G.2 e51 e6684 true :=
  baseFull (.defeq_symm e51 e6684 true true (h14943 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14946 (s : Reads G) : Core.Check G.1 G.2 e6681 e6689 :=
  baseFull (.check_app e6680 e1094 e6690 e6684 e6689 e51 e6689 (h14939 s) (.inl rfl) (h14940 s) (fun _ => h14944 s) (by exact plugCorrect [e1094] rfl e6689 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14950 (s : Reads G) : Core.Check G.1 G.2 e1096 e6693 :=
  baseFull (.check_lam e40 e1095 e6681 e6689 e6692 e39 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e2367] rfl e1095 0 (by decide)) (h641 s) (.inl rfl) (h14946 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14953 (s : Reads G) : Core.Red G.1 G.2 e6689 e51 :=
  baseFull (.red_beta e40 e51 e2367 e51 (by exact plugCorrect [e2367] rfl e51 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14954 (s : Reads G) : Core.DefEq G.1 G.2 e6689 e51 true :=
  baseFull (.defeq_red e6689 e51 e51 true true false (h14953 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 0 [] []) s.elim7 s.plain7) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14955 (s : Reads G) : Core.DefEq G.1 G.2 e6693 e1088 true :=
  baseFull (.defeq_pi e40 e40 e6692 e51 e6689 e51 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e2367] rfl e6692 0 (by decide)) (by exact plugCorrect [e2367] rfl e51 0 (by decide)) (fun _ => h14954 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e1088
def declValue : Expr := e1096
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "ctorIdx"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ (Level.succ Level.zero)
    ⟨_,h14899 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h14950 s,.inr (relax (h14955 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 15 => (ConLeche.Name.str .anonymous "Bool")
  | 157 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "casesOn")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 952).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 952)) := by decide

end VLean.TermAdmission.NatProofBoolCtorIdx

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofBoolNoConfusionType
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
private abbrev e577 : Expr := (Expr.const 15 [])
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e1432 : Expr := (Expr.pi e577 e256)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e641 : Expr := (Expr.const 16 [])
private abbrev e1528 : Expr := (Expr.app e7 e641)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e636 : Expr := (Expr.const 17 [])
private abbrev e1529 : Expr := (Expr.app e8 e636)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e79 : Expr := (Expr.app e45 e8)
private abbrev e1530 : Expr := (Expr.pi e1529 e79)
private abbrev e1531 : Expr := (Expr.pi e1528 e1530)
private abbrev e1532 : Expr := (Expr.pi e577 e1531)
private abbrev e1533 : Expr := (Expr.pi e1432 e1532)
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e10755 : Expr := (Expr.sort (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))))
private abbrev e10754 : Expr := (Expr.fvar 0 e577)
private abbrev e1712 : Expr := (Expr.pi e577 e1432)
private abbrev e1713 : Expr := (Expr.pi e256 e1712)
private abbrev e10753 : Expr := (Expr.fvar 0 e256)
private abbrev e10778 : Expr := (Expr.pi e577 e2)
private abbrev e10779 : Expr := (Expr.pi e10778 e1532)
private abbrev e1714 : Expr := (Expr.const 157 [(Level.succ (Level.param 0))])
private abbrev e1715 : Expr := (Expr.lam e577 e256)
private abbrev e10780 : Expr := (Expr.app e1715 e641)
private abbrev e10781 : Expr := (Expr.app e1715 e636)
private abbrev e10782 : Expr := (Expr.app e1715 e8)
private abbrev e10783 : Expr := (Expr.pi e10781 e10782)
private abbrev e10784 : Expr := (Expr.pi e10780 e10783)
private abbrev e10785 : Expr := (Expr.pi e577 e10784)
private abbrev e1716 : Expr := (Expr.app e1714 e1715)
private abbrev e10765 : Expr := (Expr.fvar 1 e577)
private abbrev e10786 : Expr := (Expr.app e1715 e10765)
private abbrev e10787 : Expr := (Expr.pi e10781 e10786)
private abbrev e10788 : Expr := (Expr.pi e10780 e10787)
private abbrev e10766 : Expr := (Expr.app e1716 e10765)
private abbrev e10770 : Expr := (Expr.fvar 2 e577)
private abbrev e10789 : Expr := (Expr.app e1715 e10770)
private abbrev e10790 : Expr := (Expr.pi e10781 e10789)
private abbrev e10791 : Expr := (Expr.pi e10780 e10790)
private abbrev e10771 : Expr := (Expr.app e1716 e10770)
private abbrev e10756 : Expr := (Expr.pi e10753 e10753)
private abbrev e10792 : Expr := (Expr.fvar 1 e10753)
private abbrev e10772 : Expr := (Expr.app e10771 e10756)
private abbrev e10773 : Expr := (Expr.app e10772 e10753)
private abbrev e10774 : Expr := (Expr.app e10766 e10773)
private abbrev e10775 : Expr := (Expr.app e10771 e10753)
private abbrev e10776 : Expr := (Expr.app e10775 e10756)
private abbrev e10777 : Expr := (Expr.app e10774 e10776)
private abbrev e10793 : Expr := (Expr.pi e577 e10786)
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e1718 : Expr := (Expr.app e1716 e5)
private abbrev e10757 : Expr := (Expr.app e1718 e10756)
private abbrev e10758 : Expr := (Expr.app e10757 e10753)
private abbrev e10767 : Expr := (Expr.app e10766 e10758)
private abbrev e10760 : Expr := (Expr.app e1718 e10753)
private abbrev e10761 : Expr := (Expr.app e10760 e10756)
private abbrev e10768 : Expr := (Expr.app e10767 e10761)
private abbrev e10769 : Expr := (Expr.lam e577 e10768)
private abbrev e10794 : Expr := (Expr.app e1715 e7)
private abbrev e10795 : Expr := (Expr.pi e577 e10794)
private abbrev e10796 : Expr := (Expr.pi e577 e10795)
private abbrev e1717 : Expr := (Expr.app e1716 e7)
private abbrev e10759 : Expr := (Expr.app e1717 e10758)
private abbrev e10762 : Expr := (Expr.app e10759 e10761)
private abbrev e10763 : Expr := (Expr.lam e577 e10762)
private abbrev e10764 : Expr := (Expr.lam e577 e10763)
private abbrev e10797 : Expr := (Expr.pi e256 e10796)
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
private abbrev e10798 : Expr := (Expr.app e1715 e10754)
private abbrev e10799 : Expr := (Expr.pi e577 e10798)

structure Reads (G : Context) : Prop where
  c44 : G.1.constType 15 0 e0 0
  c80 : G.1.constType 157 1 e1533 0

private theorem h2468 (s : Reads G) : Core.Check G.1 G.2 e577 e0 :=
  baseFull (.check_const 15 0 0 [] e0 e0 rfl s.c44 (by lv) ⟨by decide, by decide⟩)

private theorem h4270 (s : Reads G) : Core.Check G.1 G.2 e256 e2 :=
  baseFull (.check_sort (Level.param 0) ⟨by decide, by decide⟩)

private theorem h14918 (s : Reads G) : Core.Check G.1 G.2 e1432 e10755 :=
  baseFull (.check_pi e577 e256 e256 e0 e2 0 (Level.succ Level.zero) (Level.succ (Level.param 0)) (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (by decide) (by exact plugCorrect [e10754] rfl e256 0 (by decide)) (h2468 s) (.inl rfl) (h4270 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h14921 (s : Reads G) : Core.Check G.1 G.2 e1712 e10755 :=
  baseFull (.check_pi e577 e1432 e1432 e0 e10755 0 (Level.succ Level.zero) (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (by decide) (by exact plugCorrect [e10754] rfl e1432 0 (by decide)) (h2468 s) (.inl rfl) (h14918 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h14924 (s : Reads G) : Core.Check G.1 G.2 e1713 e10755 :=
  baseFull (.check_pi e256 e1712 e1712 e2 e10755 0 (Level.succ (Level.param 0)) (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (by decide) (by exact plugCorrect [e10753] rfl e1712 0 (by decide)) (h4270 s) (.inl rfl) (h14921 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h14971 (s : Reads G) : Core.Check G.1 G.2 e1714 e10779 :=
  baseFull (.check_const 157 1 0 [(Level.succ (Level.param 0))] e1533 e10779 rfl s.c80 (by lv) ⟨by decide, by decide⟩)

private theorem h14973 (s : Reads G) : Core.Check G.1 G.2 e1715 e10778 :=
  baseFull (.check_lam e577 e256 e256 e2 e2 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e10754] rfl e256 0 (by decide)) (h2468 s) (.inl rfl) (h4270 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14988 (s : Reads G) : Core.Check G.1 G.2 e1716 e10785 :=
  baseFull (.check_app e1714 e1715 e10779 e10778 e1532 e10778 e10785 (h14971 s) (.inl rfl) (h14973 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1715] rfl e1532 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14989 (s : Reads G) : Core.Check G.1 G.2 e10765 e577 :=
  baseFull (.check_fvar 1 e577 ⟨by decide, by decide⟩)

private theorem h14997 (s : Reads G) : Core.Check G.1 G.2 e10766 e10788 :=
  baseFull (.check_app e1716 e10765 e10785 e577 e10784 e577 e10788 (h14988 s) (.inl rfl) (h14989 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10765] rfl e10784 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14998 (s : Reads G) : Core.Check G.1 G.2 e10770 e577 :=
  baseFull (.check_fvar 2 e577 ⟨by decide, by decide⟩)

private theorem h15006 (s : Reads G) : Core.Check G.1 G.2 e10771 e10791 :=
  baseFull (.check_app e1716 e10770 e10785 e577 e10784 e577 e10791 (h14988 s) (.inl rfl) (h14998 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10770] rfl e10784 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15007 (s : Reads G) : Core.Check G.1 G.2 e10753 e256 :=
  baseFull (.check_fvar 0 e256 ⟨by decide, by decide⟩)

private theorem h15010 (s : Reads G) : Core.Check G.1 G.2 e10756 e256 :=
  baseFull (.check_pi e10753 e10753 e10753 e256 e256 1 (Level.param 0) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e10792] rfl e10753 0 (by decide)) (h15007 s) (.inl rfl) (h15007 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15012 (s : Reads G) : Core.Red G.1 G.2 e10780 e256 :=
  baseFull (.red_beta e577 e256 e641 e256 (by exact plugCorrect [e641] rfl e256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15015 (s : Reads G) : Core.DefEq G.1 G.2 e10780 e256 true :=
  baseFull (.defeq_red e10780 e256 e256 true true false (h15012 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e256 [] (Spine.spine_head e256 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15016 (s : Reads G) : Core.DefEq G.1 G.2 e256 e10780 true :=
  baseFull (.defeq_symm e256 e10780 true true (h15015 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15018 (s : Reads G) : Core.Check G.1 G.2 e10772 e10790 :=
  baseFull (.check_app e10771 e10756 e10791 e10780 e10790 e256 e10790 (h15006 s) (.inl rfl) (h15010 s) (fun _ => h15016 s) (by exact plugCorrect [e10756] rfl e10790 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15020 (s : Reads G) : Core.Red G.1 G.2 e10781 e256 :=
  baseFull (.red_beta e577 e256 e636 e256 (by exact plugCorrect [e636] rfl e256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15021 (s : Reads G) : Core.DefEq G.1 G.2 e10781 e256 true :=
  baseFull (.defeq_red e10781 e256 e256 true true false (h15020 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e256 [] (Spine.spine_head e256 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15022 (s : Reads G) : Core.DefEq G.1 G.2 e256 e10781 true :=
  baseFull (.defeq_symm e256 e10781 true true (h15021 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15024 (s : Reads G) : Core.Check G.1 G.2 e10773 e10789 :=
  baseFull (.check_app e10772 e10753 e10790 e10781 e10789 e256 e10789 (h15018 s) (.inl rfl) (h15007 s) (fun _ => h15022 s) (by exact plugCorrect [e10753] rfl e10789 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15026 (s : Reads G) : Core.Red G.1 G.2 e10789 e256 :=
  baseFull (.red_beta e577 e256 e10770 e256 (by exact plugCorrect [e10770] rfl e256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15027 (s : Reads G) : Core.DefEq G.1 G.2 e10789 e10780 true :=
  baseFull (.defeq_red e10789 e256 e10780 true true true (h15026 s) (fun _ => h15016 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15029 (s : Reads G) : Core.Check G.1 G.2 e10774 e10787 :=
  baseFull (.check_app e10766 e10773 e10788 e10780 e10787 e10789 e10787 (h14997 s) (.inl rfl) (h15024 s) (fun _ => h15027 s) (by exact plugCorrect [e10773] rfl e10787 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15031 (s : Reads G) : Core.Check G.1 G.2 e10775 e10790 :=
  baseFull (.check_app e10771 e10753 e10791 e10780 e10790 e256 e10790 (h15006 s) (.inl rfl) (h15007 s) (fun _ => h15016 s) (by exact plugCorrect [e10753] rfl e10790 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15033 (s : Reads G) : Core.Check G.1 G.2 e10776 e10789 :=
  baseFull (.check_app e10775 e10756 e10790 e10781 e10789 e256 e10789 (h15031 s) (.inl rfl) (h15010 s) (fun _ => h15022 s) (by exact plugCorrect [e10756] rfl e10789 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15034 (s : Reads G) : Core.DefEq G.1 G.2 e10789 e10781 true :=
  baseFull (.defeq_red e10789 e256 e10781 true true true (h15026 s) (fun _ => h15022 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15036 (s : Reads G) : Core.Check G.1 G.2 e10777 e10786 :=
  baseFull (.check_app e10774 e10776 e10787 e10781 e10786 e10789 e10786 (h15029 s) (.inl rfl) (h15033 s) (fun _ => h15034 s) (by exact plugCorrect [e10776] rfl e10786 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15038 (s : Reads G) : Core.Check G.1 G.2 e10769 e10793 :=
  baseFull (.check_lam e577 e10768 e10777 e10786 e10786 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e10770] rfl e10768 0 (by decide)) (h2468 s) (.inl rfl) (h15036 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15044 (s : Reads G) : Core.Check G.1 G.2 e10764 e10796 :=
  baseFull (.check_lam e577 e10763 e10769 e10793 e10795 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e10765] rfl e10763 0 (by decide)) (h2468 s) (.inl rfl) (h15038 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15046 (s : Reads G) : Core.Check G.1 G.2 e1727 e10797 :=
  baseFull (.check_lam e256 e1726 e10764 e10796 e10796 e2 0 (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e10753] rfl e1726 0 (by decide)) (h4270 s) (.inl rfl) (h15044 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15056 (s : Reads G) : Core.Red G.1 G.2 e10798 e256 :=
  baseFull (.red_beta e577 e256 e10754 e256 (by exact plugCorrect [e10754] rfl e256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15057 (s : Reads G) : Core.DefEq G.1 G.2 e10798 e256 true :=
  baseFull (.defeq_red e10798 e256 e256 true true false (h15056 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e256 [] (Spine.spine_head e256 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15058 (s : Reads G) : Core.DefEq G.1 G.2 e10799 e1432 true :=
  baseFull (.defeq_pi e577 e577 e10798 e256 e10798 e256 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e10765] rfl e10798 0 (by decide)) (by exact plugCorrect [e10765] rfl e256 0 (by decide)) (fun _ => h15057 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h15059 (s : Reads G) : Core.DefEq G.1 G.2 e10796 e1712 true :=
  baseFull (.defeq_pi e577 e577 e10795 e1432 e10799 e1432 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e10754] rfl e10795 0 (by decide)) (by exact plugCorrect [e10754] rfl e1432 0 (by decide)) (fun _ => h15058 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h15060 (s : Reads G) : Core.DefEq G.1 G.2 e10797 e1713 true :=
  baseFull (.defeq_pi e256 e256 e10796 e1712 e10796 e1712 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e10753] rfl e10796 0 (by decide)) (by exact plugCorrect [e10753] rfl e1712 0 (by decide)) (fun _ => h15059 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e1713
def declValue : Expr := e1727
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "noConfusionType"),1,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 1; decide⟩ (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0)))
    ⟨_,h14924 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 1; decide⟩,_,h15046 s,.inr (relax (h15060 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 15 => (ConLeche.Name.str .anonymous "Bool")
  | 157 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "casesOn")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 951).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 951)) := by decide

end VLean.TermAdmission.NatProofBoolNoConfusionType

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofBoolNoConfusion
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


private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e575 : Expr := (Expr.pi e256 e22)
private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e355 : Expr := (Expr.sort (Level.param 1))
private abbrev e887 : Expr := (Expr.pi e7 e256)
private abbrev e777 : Expr := (Expr.app e5 e7)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e888 : Expr := (Expr.const 170 [(Level.param 1)])
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e889 : Expr := (Expr.app e888 e50)
private abbrev e890 : Expr := (Expr.app e889 e45)
private abbrev e891 : Expr := (Expr.app e890 e5)
private abbrev e360 : Expr := (Expr.app e45 e7)
private abbrev e892 : Expr := (Expr.pi e891 e360)
private abbrev e893 : Expr := (Expr.pi e45 e892)
private abbrev e894 : Expr := (Expr.pi e777 e893)
private abbrev e895 : Expr := (Expr.pi e887 e894)
private abbrev e896 : Expr := (Expr.pi e5 e895)
private abbrev e897 : Expr := (Expr.pi e355 e896)
private abbrev e577 : Expr := (Expr.const 15 [])
private abbrev e1432 : Expr := (Expr.pi e577 e256)
private abbrev e641 : Expr := (Expr.const 16 [])
private abbrev e1528 : Expr := (Expr.app e7 e641)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e636 : Expr := (Expr.const 17 [])
private abbrev e1529 : Expr := (Expr.app e8 e636)
private abbrev e79 : Expr := (Expr.app e45 e8)
private abbrev e1530 : Expr := (Expr.pi e1529 e79)
private abbrev e1531 : Expr := (Expr.pi e1528 e1530)
private abbrev e1532 : Expr := (Expr.pi e577 e1531)
private abbrev e1533 : Expr := (Expr.pi e1432 e1532)
private abbrev e1712 : Expr := (Expr.pi e577 e1432)
private abbrev e1713 : Expr := (Expr.pi e256 e1712)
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
private abbrev e5950 : Expr := (Expr.pi e0 e22)
private abbrev e576 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e1808 : Expr := (Expr.pi e577 e9)
private abbrev e4145 : Expr := (Expr.pi e577 e1808)
private abbrev e578 : Expr := (Expr.app e576 e577)
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e10765 : Expr := (Expr.fvar 1 e577)
private abbrev e10770 : Expr := (Expr.fvar 2 e577)
private abbrev e10753 : Expr := (Expr.fvar 0 e256)
private abbrev e10806 : Expr := (Expr.app e578 e10765)
private abbrev e10812 : Expr := (Expr.app e10806 e10770)
private abbrev e1730 : Expr := (Expr.const 951 [(Level.param 0)])
private abbrev e10800 : Expr := (Expr.app e1730 e10753)
private abbrev e10808 : Expr := (Expr.app e10800 e10765)
private abbrev e10813 : Expr := (Expr.app e10808 e10770)
private abbrev e10814 : Expr := (Expr.pi e10812 e10813)
private abbrev e10815 : Expr := (Expr.fvar 3 e10812)
private abbrev e10807 : Expr := (Expr.app e10806 e5)
private abbrev e10809 : Expr := (Expr.app e10808 e7)
private abbrev e10810 : Expr := (Expr.pi e10807 e10809)
private abbrev e10811 : Expr := (Expr.pi e577 e10810)
private abbrev e1728 : Expr := (Expr.app e578 e7)
private abbrev e1729 : Expr := (Expr.app e1728 e5)
private abbrev e10801 : Expr := (Expr.app e10800 e8)
private abbrev e10802 : Expr := (Expr.app e10801 e7)
private abbrev e10803 : Expr := (Expr.pi e1729 e10802)
private abbrev e10804 : Expr := (Expr.pi e577 e10803)
private abbrev e10805 : Expr := (Expr.pi e577 e10804)
private abbrev e6648 : Expr := (Expr.sort (Level.imax (Level.succ (Level.param 0)) (Level.param 0)))
private abbrev e1731 : Expr := (Expr.app e1730 e45)
private abbrev e1732 : Expr := (Expr.app e1731 e8)
private abbrev e1733 : Expr := (Expr.app e1732 e7)
private abbrev e1734 : Expr := (Expr.pi e1729 e1733)
private abbrev e1735 : Expr := (Expr.pi e577 e1734)
private abbrev e1736 : Expr := (Expr.pi e577 e1735)
private abbrev e1737 : Expr := (Expr.pi e256 e1736)
private abbrev e7717 : Expr := (Expr.app e576 e50)
private abbrev e7718 : Expr := (Expr.app e7717 e45)
private abbrev e7719 : Expr := (Expr.app e7718 e5)
private abbrev e7720 : Expr := (Expr.pi e7719 e360)
private abbrev e7721 : Expr := (Expr.pi e45 e7720)
private abbrev e7722 : Expr := (Expr.pi e777 e7721)
private abbrev e10850 : Expr := (Expr.pi e887 e7722)
private abbrev e10851 : Expr := (Expr.pi e5 e10850)
private abbrev e10852 : Expr := (Expr.pi e0 e10851)
private abbrev e1738 : Expr := (Expr.const 957 [(Level.param 0),(Level.succ Level.zero)])
private abbrev e10853 : Expr := (Expr.app e578 e45)
private abbrev e10854 : Expr := (Expr.app e10853 e5)
private abbrev e10855 : Expr := (Expr.pi e10854 e360)
private abbrev e10856 : Expr := (Expr.pi e577 e10855)
private abbrev e10857 : Expr := (Expr.pi e777 e10856)
private abbrev e10858 : Expr := (Expr.pi e1432 e10857)
private abbrev e10859 : Expr := (Expr.pi e577 e10858)
private abbrev e1739 : Expr := (Expr.app e1738 e577)
private abbrev e10860 : Expr := (Expr.app e5 e10765)
private abbrev e10861 : Expr := (Expr.pi e10807 e360)
private abbrev e10862 : Expr := (Expr.pi e577 e10861)
private abbrev e10863 : Expr := (Expr.pi e10860 e10862)
private abbrev e10864 : Expr := (Expr.pi e1432 e10863)
private abbrev e10834 : Expr := (Expr.app e1739 e10765)
private abbrev e10835 : Expr := (Expr.app e10808 e5)
private abbrev e10836 : Expr := (Expr.lam e577 e10835)
private abbrev e10865 : Expr := (Expr.app e10836 e10765)
private abbrev e10866 : Expr := (Expr.app e10836 e7)
private abbrev e10867 : Expr := (Expr.pi e10807 e10866)
private abbrev e10868 : Expr := (Expr.pi e577 e10867)
private abbrev e10869 : Expr := (Expr.pi e10865 e10868)
private abbrev e10837 : Expr := (Expr.app e10834 e10836)
private abbrev e1746 : Expr := (Expr.const 157 [(Level.param 0)])
private abbrev e10870 : Expr := (Expr.app e10808 e10765)
private abbrev e10820 : Expr := (Expr.app e10800 e5)
private abbrev e10821 : Expr := (Expr.app e10820 e5)
private abbrev e10822 : Expr := (Expr.lam e577 e10821)
private abbrev e10871 : Expr := (Expr.app e10822 e641)
private abbrev e10872 : Expr := (Expr.app e10822 e636)
private abbrev e10873 : Expr := (Expr.app e10822 e8)
private abbrev e10874 : Expr := (Expr.pi e10872 e10873)
private abbrev e10875 : Expr := (Expr.pi e10871 e10874)
private abbrev e10876 : Expr := (Expr.pi e577 e10875)
private abbrev e10823 : Expr := (Expr.app e1746 e10822)
private abbrev e10877 : Expr := (Expr.app e10822 e10765)
private abbrev e10878 : Expr := (Expr.pi e10872 e10877)
private abbrev e10879 : Expr := (Expr.pi e10871 e10878)
private abbrev e10838 : Expr := (Expr.app e10823 e10765)
private abbrev e10792 : Expr := (Expr.fvar 1 e10753)
private abbrev e10756 : Expr := (Expr.pi e10753 e10753)
private abbrev e10825 : Expr := (Expr.lam e10753 e5)
private abbrev e10880 : Expr := (Expr.app e10800 e641)
private abbrev e10881 : Expr := (Expr.app e10880 e641)
private abbrev e10882 : Expr := (Expr.app e1727 e10753)
private abbrev e10883 : Expr := (Expr.app e10882 e641)
private abbrev e10884 : Expr := (Expr.app e10883 e641)
private abbrev e10757 : Expr := (Expr.app e1718 e10756)
private abbrev e10758 : Expr := (Expr.app e10757 e10753)
private abbrev e10759 : Expr := (Expr.app e1717 e10758)
private abbrev e10760 : Expr := (Expr.app e1718 e10753)
private abbrev e10761 : Expr := (Expr.app e10760 e10756)
private abbrev e10762 : Expr := (Expr.app e10759 e10761)
private abbrev e10763 : Expr := (Expr.lam e577 e10762)
private abbrev e10764 : Expr := (Expr.lam e577 e10763)
private abbrev e10885 : Expr := (Expr.app e10764 e641)
private abbrev e10886 : Expr := (Expr.app e1716 e641)
private abbrev e10887 : Expr := (Expr.app e10886 e10758)
private abbrev e10888 : Expr := (Expr.app e10887 e10761)
private abbrev e10889 : Expr := (Expr.lam e577 e10888)
private abbrev e10890 : Expr := (Expr.app e10889 e641)
private abbrev e10891 : Expr := (Expr.app e10886 e10756)
private abbrev e10892 : Expr := (Expr.app e10891 e10753)
private abbrev e10893 : Expr := (Expr.app e10886 e10892)
private abbrev e10894 : Expr := (Expr.app e10886 e10753)
private abbrev e10895 : Expr := (Expr.app e10894 e10756)
private abbrev e10896 : Expr := (Expr.app e10893 e10895)
private abbrev e10778 : Expr := (Expr.pi e577 e2)
private abbrev e10897 : Expr := (Expr.const 18 [(Level.succ (Level.param 0))])
private abbrev e10898 : Expr := (Expr.app e10897 e45)
private abbrev e10899 : Expr := (Expr.app e10898 e7)
private abbrev e10900 : Expr := (Expr.app e10899 e5)
private abbrev e10901 : Expr := (Expr.app e10900 e8)
private abbrev e10902 : Expr := (Expr.lam e1529 e10901)
private abbrev e10903 : Expr := (Expr.lam e1528 e10902)
private abbrev e10904 : Expr := (Expr.lam e577 e10903)
private abbrev e10905 : Expr := (Expr.lam e10778 e10904)
private abbrev e10906 : Expr := (Expr.app e10905 e1715)
private abbrev e10907 : Expr := (Expr.app e10906 e641)
private abbrev e10908 : Expr := (Expr.app e10907 e10892)
private abbrev e10909 : Expr := (Expr.app e10908 e10895)
private abbrev e10780 : Expr := (Expr.app e1715 e641)
private abbrev e10781 : Expr := (Expr.app e1715 e636)
private abbrev e10910 : Expr := (Expr.app e10897 e1715)
private abbrev e10911 : Expr := (Expr.app e10910 e7)
private abbrev e10912 : Expr := (Expr.app e10911 e5)
private abbrev e10913 : Expr := (Expr.app e10912 e8)
private abbrev e10914 : Expr := (Expr.lam e10781 e10913)
private abbrev e10915 : Expr := (Expr.lam e10780 e10914)
private abbrev e10916 : Expr := (Expr.lam e577 e10915)
private abbrev e10917 : Expr := (Expr.app e10916 e641)
private abbrev e10918 : Expr := (Expr.app e10912 e641)
private abbrev e10919 : Expr := (Expr.lam e10781 e10918)
private abbrev e10920 : Expr := (Expr.lam e10780 e10919)
private abbrev e10921 : Expr := (Expr.app e10920 e10892)
private abbrev e10922 : Expr := (Expr.app e10910 e10892)
private abbrev e10923 : Expr := (Expr.app e10922 e5)
private abbrev e10924 : Expr := (Expr.app e10923 e641)
private abbrev e10925 : Expr := (Expr.lam e10781 e10924)
private abbrev e10926 : Expr := (Expr.app e10925 e10895)
private abbrev e10927 : Expr := (Expr.app e10922 e10895)
private abbrev e10928 : Expr := (Expr.app e10927 e641)
private abbrev e1433 : Expr := (Expr.app e5 e641)
private abbrev e1434 : Expr := (Expr.app e7 e636)
private abbrev e9876 : Expr := (Expr.lam e1434 e7)
private abbrev e9877 : Expr := (Expr.lam e1433 e9876)
private abbrev e10929 : Expr := (Expr.lam e10778 e9877)
private abbrev e10930 : Expr := (Expr.app e10929 e1715)
private abbrev e10931 : Expr := (Expr.app e10930 e10892)
private abbrev e10932 : Expr := (Expr.app e10931 e10895)
private abbrev e10933 : Expr := (Expr.lam e10781 e7)
private abbrev e10934 : Expr := (Expr.lam e10780 e10933)
private abbrev e10935 : Expr := (Expr.app e10934 e10892)
private abbrev e10936 : Expr := (Expr.lam e10781 e10892)
private abbrev e10937 : Expr := (Expr.app e10936 e10895)
private abbrev e10938 : Expr := (Expr.app e10907 e10756)
private abbrev e10939 : Expr := (Expr.app e10938 e10753)
private abbrev e10940 : Expr := (Expr.app e10920 e10756)
private abbrev e10941 : Expr := (Expr.app e10910 e10756)
private abbrev e10942 : Expr := (Expr.app e10941 e5)
private abbrev e10943 : Expr := (Expr.app e10942 e641)
private abbrev e10944 : Expr := (Expr.lam e10781 e10943)
private abbrev e10945 : Expr := (Expr.app e10944 e10753)
private abbrev e10946 : Expr := (Expr.app e10941 e10753)
private abbrev e10947 : Expr := (Expr.app e10946 e641)
private abbrev e10948 : Expr := (Expr.app e10930 e10756)
private abbrev e10949 : Expr := (Expr.app e10948 e10753)
private abbrev e10950 : Expr := (Expr.app e10934 e10756)
private abbrev e10951 : Expr := (Expr.lam e10781 e10756)
private abbrev e10952 : Expr := (Expr.app e10951 e10753)
private abbrev e10839 : Expr := (Expr.app e10838 e10825)
private abbrev e10953 : Expr := (Expr.app e10800 e636)
private abbrev e10954 : Expr := (Expr.app e10953 e636)
private abbrev e10955 : Expr := (Expr.app e10882 e636)
private abbrev e10956 : Expr := (Expr.app e10955 e636)
private abbrev e10957 : Expr := (Expr.app e10764 e636)
private abbrev e10958 : Expr := (Expr.app e1716 e636)
private abbrev e10959 : Expr := (Expr.app e10958 e10758)
private abbrev e10960 : Expr := (Expr.app e10959 e10761)
private abbrev e10961 : Expr := (Expr.lam e577 e10960)
private abbrev e10962 : Expr := (Expr.app e10961 e636)
private abbrev e10963 : Expr := (Expr.app e10958 e10756)
private abbrev e10964 : Expr := (Expr.app e10963 e10753)
private abbrev e10965 : Expr := (Expr.app e10958 e10964)
private abbrev e10966 : Expr := (Expr.app e10958 e10753)
private abbrev e10967 : Expr := (Expr.app e10966 e10756)
private abbrev e10968 : Expr := (Expr.app e10965 e10967)
private abbrev e10969 : Expr := (Expr.app e10906 e636)
private abbrev e10970 : Expr := (Expr.app e10969 e10964)
private abbrev e10971 : Expr := (Expr.app e10970 e10967)
private abbrev e10972 : Expr := (Expr.app e10916 e636)
private abbrev e10973 : Expr := (Expr.app e10912 e636)
private abbrev e10974 : Expr := (Expr.lam e10781 e10973)
private abbrev e10975 : Expr := (Expr.lam e10780 e10974)
private abbrev e10976 : Expr := (Expr.app e10975 e10964)
private abbrev e10977 : Expr := (Expr.app e10910 e10964)
private abbrev e10978 : Expr := (Expr.app e10977 e5)
private abbrev e10979 : Expr := (Expr.app e10978 e636)
private abbrev e10980 : Expr := (Expr.lam e10781 e10979)
private abbrev e10981 : Expr := (Expr.app e10980 e10967)
private abbrev e10982 : Expr := (Expr.app e10977 e10967)
private abbrev e10983 : Expr := (Expr.app e10982 e636)
private abbrev e9849 : Expr := (Expr.lam e1434 e5)
private abbrev e9850 : Expr := (Expr.lam e1433 e9849)
private abbrev e10984 : Expr := (Expr.lam e10778 e9850)
private abbrev e10985 : Expr := (Expr.app e10984 e1715)
private abbrev e10986 : Expr := (Expr.app e10985 e10964)
private abbrev e10987 : Expr := (Expr.app e10986 e10967)
private abbrev e10988 : Expr := (Expr.lam e10781 e5)
private abbrev e10989 : Expr := (Expr.lam e10780 e10988)
private abbrev e10990 : Expr := (Expr.app e10989 e10964)
private abbrev e10991 : Expr := (Expr.app e10988 e10967)
private abbrev e10992 : Expr := (Expr.app e10969 e10753)
private abbrev e10993 : Expr := (Expr.app e10992 e10756)
private abbrev e10994 : Expr := (Expr.app e10975 e10753)
private abbrev e10995 : Expr := (Expr.app e10910 e10753)
private abbrev e10996 : Expr := (Expr.app e10995 e5)
private abbrev e10997 : Expr := (Expr.app e10996 e636)
private abbrev e10998 : Expr := (Expr.lam e10781 e10997)
private abbrev e10999 : Expr := (Expr.app e10998 e10756)
private abbrev e11000 : Expr := (Expr.app e10995 e10756)
private abbrev e11001 : Expr := (Expr.app e11000 e636)
private abbrev e11002 : Expr := (Expr.app e10985 e10753)
private abbrev e11003 : Expr := (Expr.app e11002 e10756)
private abbrev e11004 : Expr := (Expr.app e10989 e10753)
private abbrev e11005 : Expr := (Expr.app e10988 e10756)
private abbrev e10840 : Expr := (Expr.app e10839 e10825)
private abbrev e10841 : Expr := (Expr.app e10837 e10840)
private abbrev e11006 : Expr := (Expr.app e10836 e10770)
private abbrev e11007 : Expr := (Expr.pi e10812 e11006)
private abbrev e10846 : Expr := (Expr.app e10841 e10770)
private abbrev e10849 : Expr := (Expr.app e10846 e10815)
private abbrev e10847 : Expr := (Expr.app e10846 e5)
private abbrev e10848 : Expr := (Expr.lam e10812 e10847)
private abbrev e10842 : Expr := (Expr.app e10841 e7)
private abbrev e10843 : Expr := (Expr.app e10842 e5)
private abbrev e10844 : Expr := (Expr.lam e10807 e10843)
private abbrev e10845 : Expr := (Expr.lam e577 e10844)
private abbrev e10816 : Expr := (Expr.app e10800 e45)
private abbrev e10817 : Expr := (Expr.app e10816 e5)
private abbrev e10818 : Expr := (Expr.lam e577 e10817)
private abbrev e11008 : Expr := (Expr.app e10818 e7)
private abbrev e11009 : Expr := (Expr.pi e1729 e11008)
private abbrev e11010 : Expr := (Expr.pi e577 e11009)
private abbrev e11011 : Expr := (Expr.pi e577 e11010)
private abbrev e1740 : Expr := (Expr.app e1739 e8)
private abbrev e10819 : Expr := (Expr.app e1740 e10818)
private abbrev e10824 : Expr := (Expr.app e10823 e8)
private abbrev e10826 : Expr := (Expr.app e10824 e10825)
private abbrev e10827 : Expr := (Expr.app e10826 e10825)
private abbrev e10828 : Expr := (Expr.app e10819 e10827)
private abbrev e10829 : Expr := (Expr.app e10828 e7)
private abbrev e10830 : Expr := (Expr.app e10829 e5)
private abbrev e10831 : Expr := (Expr.lam e1729 e10830)
private abbrev e10832 : Expr := (Expr.lam e577 e10831)
private abbrev e10833 : Expr := (Expr.lam e577 e10832)
private abbrev e1741 : Expr := (Expr.app e1730 e50)
private abbrev e1742 : Expr := (Expr.app e1741 e45)
private abbrev e1743 : Expr := (Expr.app e1742 e5)
private abbrev e1744 : Expr := (Expr.lam e577 e1743)
private abbrev e11012 : Expr := (Expr.app e1744 e7)
private abbrev e11013 : Expr := (Expr.pi e1729 e11012)
private abbrev e11014 : Expr := (Expr.pi e577 e11013)
private abbrev e11015 : Expr := (Expr.pi e577 e11014)
private abbrev e11016 : Expr := (Expr.pi e256 e11015)
private abbrev e1745 : Expr := (Expr.app e1740 e1744)
private abbrev e1747 : Expr := (Expr.app e1741 e5)
private abbrev e1748 : Expr := (Expr.app e1747 e5)
private abbrev e1749 : Expr := (Expr.lam e577 e1748)
private abbrev e1750 : Expr := (Expr.app e1746 e1749)
private abbrev e1751 : Expr := (Expr.app e1750 e8)
private abbrev e1752 : Expr := (Expr.lam e45 e5)
private abbrev e1753 : Expr := (Expr.app e1751 e1752)
private abbrev e1754 : Expr := (Expr.app e1753 e1752)
private abbrev e1755 : Expr := (Expr.app e1745 e1754)
private abbrev e1756 : Expr := (Expr.app e1755 e7)
private abbrev e1757 : Expr := (Expr.app e1756 e5)
private abbrev e1758 : Expr := (Expr.lam e1729 e1757)
private abbrev e1759 : Expr := (Expr.lam e577 e1758)
private abbrev e1760 : Expr := (Expr.lam e577 e1759)
private abbrev e1761 : Expr := (Expr.lam e256 e1760)

structure Reads (G : Context) : Prop where
  c43 : G.1.constType 170 1 e575 0
  c44 : G.1.constType 15 0 e0 0
  c60 : G.1.constType 957 2 e897 0
  c80 : G.1.constType 157 1 e1533 0
  c85 : G.1.constType 951 1 e1713 0
  v80 : G.1.constValue 157 e1542 0
  v85 : G.1.constValue 951 e1727 0
  plain80 : G.1.natOpClass 157 = 0
  elim80 : G.1.eliminator 157 = false
  plain85 : G.1.natOpClass 951 = 0
  elim85 : G.1.eliminator 951 = false
  bool : NatReflectsReduction.BoolColumns G

private theorem h2467 (s : Reads G) : Core.Check G.1 G.2 e576 e5950 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e575 e5950 rfl s.c43 (by lv) ⟨by decide, by decide⟩)

private theorem h2468 (s : Reads G) : Core.Check G.1 G.2 e577 e0 :=
  baseFull (.check_const 15 0 0 [] e0 e0 rfl s.c44 (by lv) ⟨by decide, by decide⟩)

private theorem h2475 (s : Reads G) : Core.Check G.1 G.2 e578 e4145 :=
  baseFull (.check_app e576 e577 e5950 e0 e22 e0 e4145 (h2467 s) (.inl rfl) (h2468 s) (fun h => (h rfl).elim) (by exact plugCorrect [e577] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4270 (s : Reads G) : Core.Check G.1 G.2 e256 e2 :=
  baseFull (.check_sort (Level.param 0) ⟨by decide, by decide⟩)

private theorem h14989 (s : Reads G) : Core.Check G.1 G.2 e10765 e577 :=
  baseFull (.check_fvar 1 e577 ⟨by decide, by decide⟩)

private theorem h14998 (s : Reads G) : Core.Check G.1 G.2 e10770 e577 :=
  baseFull (.check_fvar 2 e577 ⟨by decide, by decide⟩)

private theorem h15007 (s : Reads G) : Core.Check G.1 G.2 e10753 e256 :=
  baseFull (.check_fvar 0 e256 ⟨by decide, by decide⟩)

private theorem h15089 (s : Reads G) : Core.Check G.1 G.2 e10806 e1808 :=
  baseFull (.check_app e578 e10765 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h14989 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10765] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15091 (s : Reads G) : Core.Check G.1 G.2 e10812 e9 :=
  baseFull (.check_app e10806 e10770 e1808 e577 e9 e577 e9 (h15089 s) (.inl rfl) (h14998 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10770] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15097 (s : Reads G) : Core.Check G.1 G.2 e1730 e1713 :=
  baseFull (.check_const 951 1 0 [(Level.param 0)] e1713 e1713 rfl s.c85 (by lv) ⟨by decide, by decide⟩)

private theorem h15098 (s : Reads G) : Core.Check G.1 G.2 e10800 e1712 :=
  baseFull (.check_app e1730 e10753 e1713 e256 e1712 e256 e1712 (h15097 s) (.inl rfl) (h15007 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10753] rfl e1712 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15100 (s : Reads G) : Core.Check G.1 G.2 e10808 e1432 :=
  baseFull (.check_app e10800 e10765 e1712 e577 e1432 e577 e1432 (h15098 s) (.inl rfl) (h14989 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10765] rfl e1432 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15101 (s : Reads G) : Core.Check G.1 G.2 e10813 e256 :=
  baseFull (.check_app e10808 e10770 e1432 e577 e256 e577 e256 (h15100 s) (.inl rfl) (h14998 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10770] rfl e256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15102 (s : Reads G) : Core.Check G.1 G.2 e10814 e256 :=
  baseFull (.check_pi e10812 e10813 e10813 e9 e256 3 Level.zero (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e10815] rfl e10813 0 (by decide)) (h15091 s) (.inl rfl) (h15101 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15104 (s : Reads G) : Core.Check G.1 G.2 e10811 e256 :=
  baseFull (.check_pi e577 e10810 e10814 e0 e256 2 (Level.succ Level.zero) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e10770] rfl e10810 0 (by decide)) (h2468 s) (.inl rfl) (h15102 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15105 (s : Reads G) : Core.Check G.1 G.2 e10805 e256 :=
  baseFull (.check_pi e577 e10804 e10811 e0 e256 1 (Level.succ Level.zero) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e10765] rfl e10804 0 (by decide)) (h2468 s) (.inl rfl) (h15104 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15106 (s : Reads G) : Core.Check G.1 G.2 e1737 e6648 :=
  baseFull (.check_pi e256 e1736 e10805 e2 e256 0 (Level.succ (Level.param 0)) (Level.param 0) (Level.imax (Level.succ (Level.param 0)) (Level.param 0)) (by decide) (by exact plugCorrect [e10753] rfl e1736 0 (by decide)) (h4270 s) (.inl rfl) (h15105 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h15189 (s : Reads G) : Core.Check G.1 G.2 e1738 e10852 :=
  baseFull (.check_const 957 2 0 [(Level.param 0),(Level.succ Level.zero)] e897 e10852 rfl s.c60 (by lv) ⟨by decide, by decide⟩)

private theorem h15204 (s : Reads G) : Core.Check G.1 G.2 e1739 e10859 :=
  baseFull (.check_app e1738 e577 e10852 e0 e10851 e0 e10859 (h15189 s) (.inl rfl) (h2468 s) (fun h => (h rfl).elim) (by exact plugCorrect [e577] rfl e10851 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15214 (s : Reads G) : Core.Check G.1 G.2 e10834 e10864 :=
  baseFull (.check_app e1739 e10765 e10859 e577 e10858 e577 e10864 (h15204 s) (.inl rfl) (h14989 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10765] rfl e10858 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15218 (s : Reads G) : Core.Check G.1 G.2 e10836 e1432 :=
  baseFull (.check_lam e577 e10835 e10813 e256 e256 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e10770] rfl e10835 0 (by decide)) (h2468 s) (.inl rfl) (h15101 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15231 (s : Reads G) : Core.Check G.1 G.2 e10837 e10869 :=
  baseFull (.check_app e10834 e10836 e10864 e1432 e10863 e1432 e10869 (h15214 s) (.inl rfl) (h15218 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10836] rfl e10863 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15234 (s : Reads G) : Core.Check G.1 G.2 e1746 e1533 :=
  baseFull (.check_const 157 1 0 [(Level.param 0)] e1533 e1533 rfl s.c80 (by lv) ⟨by decide, by decide⟩)

private theorem h15239 (s : Reads G) : Core.Check G.1 G.2 e10870 e256 :=
  baseFull (.check_app e10808 e10765 e1432 e577 e256 e577 e256 (h15100 s) (.inl rfl) (h14989 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10765] rfl e256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15241 (s : Reads G) : Core.Check G.1 G.2 e10822 e1432 :=
  baseFull (.check_lam e577 e10821 e10870 e256 e256 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e10765] rfl e10821 0 (by decide)) (h2468 s) (.inl rfl) (h15239 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15256 (s : Reads G) : Core.Check G.1 G.2 e10823 e10876 :=
  baseFull (.check_app e1746 e10822 e1533 e1432 e1532 e1432 e10876 (h15234 s) (.inl rfl) (h15241 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10822] rfl e1532 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15263 (s : Reads G) : Core.Check G.1 G.2 e10838 e10879 :=
  baseFull (.check_app e10823 e10765 e10876 e577 e10875 e577 e10879 (h15256 s) (.inl rfl) (h14989 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10765] rfl e10875 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15266 (s : Reads G) : Core.Check G.1 G.2 e10792 e10753 :=
  baseFull (.check_fvar 1 e10753 ⟨by decide, by decide⟩)

private theorem h15268 (s : Reads G) : Core.Check G.1 G.2 e10825 e10756 :=
  baseFull (.check_lam e10753 e5 e10792 e10753 e10753 e256 1 (Level.param 0) (by decide) (by exact plugCorrect [e10792] rfl e5 0 (by decide)) (h15007 s) (.inl rfl) (h15266 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15272 (s : Reads G) : Core.Red G.1 G.2 e10871 e10881 :=
  baseFull (.red_beta e577 e10821 e641 e10881 (by exact plugCorrect [e641] rfl e10821 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15294 (s : Reads G) : Core.Red G.1 G.2 e1730 e1727 :=
  baseFull (.red_delta 951 1 0 [(Level.param 0)] e1727 e1713 e1727 rfl s.plain85 s.elim85 s.v85 s.c85 (by lv) ⟨by decide, by decide⟩)

private theorem h15295 (s : Reads G) : Core.Red G.1 G.2 e10800 e10882 :=
  baseFull (.red_app e1730 e1727 e10753 (h15294 s) ⟨by decide, by decide⟩)

private theorem h15296 (s : Reads G) : Core.Red G.1 G.2 e10880 e10883 :=
  baseFull (.red_app e10800 e10882 e641 (h15295 s) ⟨by decide, by decide⟩)

private theorem h15297 (s : Reads G) : Core.Red G.1 G.2 e10881 e10884 :=
  baseFull (.red_app e10880 e10883 e641 (h15296 s) ⟨by decide, by decide⟩)

private theorem h15298 (s : Reads G) : Core.Red G.1 G.2 e10882 e10764 :=
  baseFull (.red_beta e256 e1726 e10753 e10764 (by exact plugCorrect [e10753] rfl e1726 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15299 (s : Reads G) : Core.Red G.1 G.2 e10883 e10885 :=
  baseFull (.red_app e10882 e10764 e641 (h15298 s) ⟨by decide, by decide⟩)

private theorem h15308 (s : Reads G) : Core.Red G.1 G.2 e10885 e10889 :=
  baseFull (.red_beta e577 e10763 e641 e10889 (by exact plugCorrect [e641] rfl e10763 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15309 (s : Reads G) : Core.Red G.1 G.2 e10883 e10889 :=
  baseFull (.red_trans e10883 e10885 e10889 (h15299 s) (h15308 s) ⟨by decide, by decide⟩)

private theorem h15310 (s : Reads G) : Core.Red G.1 G.2 e10884 e10890 :=
  baseFull (.red_app e10883 e10889 e641 (h15309 s) ⟨by decide, by decide⟩)

private theorem h15322 (s : Reads G) : Core.Red G.1 G.2 e10890 e10896 :=
  baseFull (.red_beta e577 e10888 e641 e10896 (by exact plugCorrect [e641] rfl e10888 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15323 (s : Reads G) : Core.Red G.1 G.2 e10884 e10896 :=
  baseFull (.red_trans e10884 e10890 e10896 (h15310 s) (h15322 s) ⟨by decide, by decide⟩)

private theorem h15341 (s : Reads G) : Core.Red G.1 G.2 e1714 e10905 :=
  baseFull (.red_delta 157 1 0 [(Level.succ (Level.param 0))] e1542 e1533 e10905 rfl s.plain80 s.elim80 s.v80 s.c80 (by lv) ⟨by decide, by decide⟩)

private theorem h15342 (s : Reads G) : Core.Red G.1 G.2 e1716 e10906 :=
  baseFull (.red_app e1714 e10905 e1715 (h15341 s) ⟨by decide, by decide⟩)

private theorem h15343 (s : Reads G) : Core.Red G.1 G.2 e10886 e10907 :=
  baseFull (.red_app e1716 e10906 e641 (h15342 s) ⟨by decide, by decide⟩)

private theorem h15344 (s : Reads G) : Core.Red G.1 G.2 e10893 e10908 :=
  baseFull (.red_app e10886 e10907 e10892 (h15343 s) ⟨by decide, by decide⟩)

private theorem h15345 (s : Reads G) : Core.Red G.1 G.2 e10896 e10909 :=
  baseFull (.red_app e10893 e10908 e10895 (h15344 s) ⟨by decide, by decide⟩)

private theorem h15356 (s : Reads G) : Core.Red G.1 G.2 e10906 e10916 :=
  baseFull (.red_beta e10778 e10904 e1715 e10916 (by exact plugCorrect [e1715] rfl e10904 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15357 (s : Reads G) : Core.Red G.1 G.2 e10907 e10917 :=
  baseFull (.red_app e10906 e10916 e641 (h15356 s) ⟨by decide, by decide⟩)

private theorem h15364 (s : Reads G) : Core.Red G.1 G.2 e10917 e10920 :=
  baseFull (.red_beta e577 e10915 e641 e10920 (by exact plugCorrect [e641] rfl e10915 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15365 (s : Reads G) : Core.Red G.1 G.2 e10907 e10920 :=
  baseFull (.red_trans e10907 e10917 e10920 (h15357 s) (h15364 s) ⟨by decide, by decide⟩)

private theorem h15366 (s : Reads G) : Core.Red G.1 G.2 e10908 e10921 :=
  baseFull (.red_app e10907 e10920 e10892 (h15365 s) ⟨by decide, by decide⟩)

private theorem h15377 (s : Reads G) : Core.Red G.1 G.2 e10921 e10925 :=
  baseFull (.red_beta e10780 e10919 e10892 e10925 (by exact plugCorrect [e10892] rfl e10919 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15378 (s : Reads G) : Core.Red G.1 G.2 e10908 e10925 :=
  baseFull (.red_trans e10908 e10921 e10925 (h15366 s) (h15377 s) ⟨by decide, by decide⟩)

private theorem h15379 (s : Reads G) : Core.Red G.1 G.2 e10909 e10926 :=
  baseFull (.red_app e10908 e10925 e10895 (h15378 s) ⟨by decide, by decide⟩)

private theorem h15386 (s : Reads G) : Core.Red G.1 G.2 e10926 e10928 :=
  baseFull (.red_beta e10781 e10924 e10895 e10928 (by exact plugCorrect [e10895] rfl e10924 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15401 (s : Reads G) : Core.Red G.1 G.2 e10928 e10932 :=
  NatBoolDispatchAt.dispatchReduced s.bool _ false (.inl rfl) rfl rfl rfl rfl

private theorem h15410 (s : Reads G) : Core.Red G.1 G.2 e10930 e10934 :=
  baseFull (.red_beta e10778 e9877 e1715 e10934 (by exact plugCorrect [e1715] rfl e9877 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15411 (s : Reads G) : Core.Red G.1 G.2 e10931 e10935 :=
  baseFull (.red_app e10930 e10934 e10892 (h15410 s) ⟨by decide, by decide⟩)

private theorem h15413 (s : Reads G) : Core.Red G.1 G.2 e10935 e10936 :=
  baseFull (.red_beta e10780 e10933 e10892 e10936 (by exact plugCorrect [e10892] rfl e10933 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15414 (s : Reads G) : Core.Red G.1 G.2 e10931 e10936 :=
  baseFull (.red_trans e10931 e10935 e10936 (h15411 s) (h15413 s) ⟨by decide, by decide⟩)

private theorem h15415 (s : Reads G) : Core.Red G.1 G.2 e10932 e10937 :=
  baseFull (.red_app e10931 e10936 e10895 (h15414 s) ⟨by decide, by decide⟩)

private theorem h15417 (s : Reads G) : Core.Red G.1 G.2 e10937 e10892 :=
  baseFull (.red_beta e10781 e10892 e10895 e10892 (by exact plugCorrect [e10895] rfl e10892 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15418 (s : Reads G) : Core.Red G.1 G.2 e10932 e10892 :=
  baseFull (.red_trans e10932 e10937 e10892 (h15415 s) (h15417 s) ⟨by decide, by decide⟩)

private theorem h15419 (s : Reads G) : Core.Red G.1 G.2 e10928 e10892 :=
  baseFull (.red_trans e10928 e10932 e10892 (h15401 s) (h15418 s) ⟨by decide, by decide⟩)

private theorem h15420 (s : Reads G) : Core.Red G.1 G.2 e10926 e10892 :=
  baseFull (.red_trans e10926 e10928 e10892 (h15386 s) (h15419 s) ⟨by decide, by decide⟩)

private theorem h15421 (s : Reads G) : Core.Red G.1 G.2 e10909 e10892 :=
  baseFull (.red_trans e10909 e10926 e10892 (h15379 s) (h15420 s) ⟨by decide, by decide⟩)

private theorem h15422 (s : Reads G) : Core.Red G.1 G.2 e10891 e10938 :=
  baseFull (.red_app e10886 e10907 e10756 (h15343 s) ⟨by decide, by decide⟩)

private theorem h15423 (s : Reads G) : Core.Red G.1 G.2 e10892 e10939 :=
  baseFull (.red_app e10891 e10938 e10753 (h15422 s) ⟨by decide, by decide⟩)

private theorem h15424 (s : Reads G) : Core.Red G.1 G.2 e10938 e10940 :=
  baseFull (.red_app e10907 e10920 e10756 (h15365 s) ⟨by decide, by decide⟩)

private theorem h15435 (s : Reads G) : Core.Red G.1 G.2 e10940 e10944 :=
  baseFull (.red_beta e10780 e10919 e10756 e10944 (by exact plugCorrect [e10756] rfl e10919 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15436 (s : Reads G) : Core.Red G.1 G.2 e10938 e10944 :=
  baseFull (.red_trans e10938 e10940 e10944 (h15424 s) (h15435 s) ⟨by decide, by decide⟩)

private theorem h15437 (s : Reads G) : Core.Red G.1 G.2 e10939 e10945 :=
  baseFull (.red_app e10938 e10944 e10753 (h15436 s) ⟨by decide, by decide⟩)

private theorem h15443 (s : Reads G) : Core.Red G.1 G.2 e10945 e10947 :=
  baseFull (.red_beta e10781 e10943 e10753 e10947 (by exact plugCorrect [e10753] rfl e10943 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15452 (s : Reads G) : Core.Red G.1 G.2 e10947 e10949 :=
  NatBoolDispatchAt.dispatchReduced s.bool _ false (.inl rfl) rfl rfl rfl rfl

private theorem h15453 (s : Reads G) : Core.Red G.1 G.2 e10948 e10950 :=
  baseFull (.red_app e10930 e10934 e10756 (h15410 s) ⟨by decide, by decide⟩)

private theorem h15455 (s : Reads G) : Core.Red G.1 G.2 e10950 e10951 :=
  baseFull (.red_beta e10780 e10933 e10756 e10951 (by exact plugCorrect [e10756] rfl e10933 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15456 (s : Reads G) : Core.Red G.1 G.2 e10948 e10951 :=
  baseFull (.red_trans e10948 e10950 e10951 (h15453 s) (h15455 s) ⟨by decide, by decide⟩)

private theorem h15457 (s : Reads G) : Core.Red G.1 G.2 e10949 e10952 :=
  baseFull (.red_app e10948 e10951 e10753 (h15456 s) ⟨by decide, by decide⟩)

private theorem h15459 (s : Reads G) : Core.Red G.1 G.2 e10952 e10756 :=
  baseFull (.red_beta e10781 e10756 e10753 e10756 (by exact plugCorrect [e10753] rfl e10756 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15460 (s : Reads G) : Core.Red G.1 G.2 e10949 e10756 :=
  baseFull (.red_trans e10949 e10952 e10756 (h15457 s) (h15459 s) ⟨by decide, by decide⟩)

private theorem h15461 (s : Reads G) : Core.Red G.1 G.2 e10947 e10756 :=
  baseFull (.red_trans e10947 e10949 e10756 (h15452 s) (h15460 s) ⟨by decide, by decide⟩)

private theorem h15462 (s : Reads G) : Core.Red G.1 G.2 e10945 e10756 :=
  baseFull (.red_trans e10945 e10947 e10756 (h15443 s) (h15461 s) ⟨by decide, by decide⟩)

private theorem h15463 (s : Reads G) : Core.Red G.1 G.2 e10939 e10756 :=
  baseFull (.red_trans e10939 e10945 e10756 (h15437 s) (h15462 s) ⟨by decide, by decide⟩)

private theorem h15466 (s : Reads G) : Core.DefEq G.1 G.2 e10939 e10756 true :=
  baseFull (.defeq_red e10939 e10756 e10756 true true false (h15463 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e10756 [] (Spine.spine_head e10756 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15467 (s : Reads G) : Core.DefEq G.1 G.2 e10892 e10756 true :=
  baseFull (.defeq_red e10892 e10939 e10756 true true true (h15423 s) (fun _ => h15466 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15468 (s : Reads G) : Core.DefEq G.1 G.2 e10909 e10756 true :=
  baseFull (.defeq_red e10909 e10892 e10756 true true true (h15421 s) (fun _ => h15467 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15469 (s : Reads G) : Core.DefEq G.1 G.2 e10896 e10756 true :=
  baseFull (.defeq_red e10896 e10909 e10756 true true true (h15345 s) (fun _ => h15468 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15470 (s : Reads G) : Core.DefEq G.1 G.2 e10884 e10756 true :=
  baseFull (.defeq_red e10884 e10896 e10756 true true true (h15323 s) (fun _ => h15469 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15471 (s : Reads G) : Core.DefEq G.1 G.2 e10881 e10756 true :=
  baseFull (.defeq_red e10881 e10884 e10756 true true true (h15297 s) (fun _ => h15470 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15472 (s : Reads G) : Core.DefEq G.1 G.2 e10871 e10756 true :=
  baseFull (.defeq_red e10871 e10881 e10756 true true true (h15272 s) (fun _ => h15471 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15473 (s : Reads G) : Core.DefEq G.1 G.2 e10756 e10871 true :=
  baseFull (.defeq_symm e10756 e10871 true true (h15472 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15475 (s : Reads G) : Core.Check G.1 G.2 e10839 e10878 :=
  baseFull (.check_app e10838 e10825 e10879 e10871 e10878 e10756 e10878 (h15263 s) (.inl rfl) (h15268 s) (fun _ => h15473 s) (by exact plugCorrect [e10825] rfl e10878 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15479 (s : Reads G) : Core.Red G.1 G.2 e10872 e10954 :=
  baseFull (.red_beta e577 e10821 e636 e10954 (by exact plugCorrect [e636] rfl e10821 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15480 (s : Reads G) : Core.Red G.1 G.2 e10953 e10955 :=
  baseFull (.red_app e10800 e10882 e636 (h15295 s) ⟨by decide, by decide⟩)

private theorem h15481 (s : Reads G) : Core.Red G.1 G.2 e10954 e10956 :=
  baseFull (.red_app e10953 e10955 e636 (h15480 s) ⟨by decide, by decide⟩)

private theorem h15482 (s : Reads G) : Core.Red G.1 G.2 e10955 e10957 :=
  baseFull (.red_app e10882 e10764 e636 (h15298 s) ⟨by decide, by decide⟩)

private theorem h15490 (s : Reads G) : Core.Red G.1 G.2 e10957 e10961 :=
  baseFull (.red_beta e577 e10763 e636 e10961 (by exact plugCorrect [e636] rfl e10763 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15491 (s : Reads G) : Core.Red G.1 G.2 e10955 e10961 :=
  baseFull (.red_trans e10955 e10957 e10961 (h15482 s) (h15490 s) ⟨by decide, by decide⟩)

private theorem h15492 (s : Reads G) : Core.Red G.1 G.2 e10956 e10962 :=
  baseFull (.red_app e10955 e10961 e636 (h15491 s) ⟨by decide, by decide⟩)

private theorem h15504 (s : Reads G) : Core.Red G.1 G.2 e10962 e10968 :=
  baseFull (.red_beta e577 e10960 e636 e10968 (by exact plugCorrect [e636] rfl e10960 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15505 (s : Reads G) : Core.Red G.1 G.2 e10956 e10968 :=
  baseFull (.red_trans e10956 e10962 e10968 (h15492 s) (h15504 s) ⟨by decide, by decide⟩)

private theorem h15506 (s : Reads G) : Core.Red G.1 G.2 e10958 e10969 :=
  baseFull (.red_app e1716 e10906 e636 (h15342 s) ⟨by decide, by decide⟩)

private theorem h15507 (s : Reads G) : Core.Red G.1 G.2 e10965 e10970 :=
  baseFull (.red_app e10958 e10969 e10964 (h15506 s) ⟨by decide, by decide⟩)

private theorem h15508 (s : Reads G) : Core.Red G.1 G.2 e10968 e10971 :=
  baseFull (.red_app e10965 e10970 e10967 (h15507 s) ⟨by decide, by decide⟩)

private theorem h15509 (s : Reads G) : Core.Red G.1 G.2 e10969 e10972 :=
  baseFull (.red_app e10906 e10916 e636 (h15356 s) ⟨by decide, by decide⟩)

private theorem h15516 (s : Reads G) : Core.Red G.1 G.2 e10972 e10975 :=
  baseFull (.red_beta e577 e10915 e636 e10975 (by exact plugCorrect [e636] rfl e10915 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15517 (s : Reads G) : Core.Red G.1 G.2 e10969 e10975 :=
  baseFull (.red_trans e10969 e10972 e10975 (h15509 s) (h15516 s) ⟨by decide, by decide⟩)

private theorem h15518 (s : Reads G) : Core.Red G.1 G.2 e10970 e10976 :=
  baseFull (.red_app e10969 e10975 e10964 (h15517 s) ⟨by decide, by decide⟩)

private theorem h15529 (s : Reads G) : Core.Red G.1 G.2 e10976 e10980 :=
  baseFull (.red_beta e10780 e10974 e10964 e10980 (by exact plugCorrect [e10964] rfl e10974 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15530 (s : Reads G) : Core.Red G.1 G.2 e10970 e10980 :=
  baseFull (.red_trans e10970 e10976 e10980 (h15518 s) (h15529 s) ⟨by decide, by decide⟩)

private theorem h15531 (s : Reads G) : Core.Red G.1 G.2 e10971 e10981 :=
  baseFull (.red_app e10970 e10980 e10967 (h15530 s) ⟨by decide, by decide⟩)

private theorem h15538 (s : Reads G) : Core.Red G.1 G.2 e10981 e10983 :=
  baseFull (.red_beta e10781 e10979 e10967 e10983 (by exact plugCorrect [e10967] rfl e10979 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15551 (s : Reads G) : Core.Red G.1 G.2 e10983 e10987 :=
  NatBoolDispatchAt.dispatchReduced s.bool _ true (.inl rfl) rfl rfl rfl rfl

private theorem h15555 (s : Reads G) : Core.Red G.1 G.2 e10985 e10989 :=
  baseFull (.red_beta e10778 e9850 e1715 e10989 (by exact plugCorrect [e1715] rfl e9850 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15556 (s : Reads G) : Core.Red G.1 G.2 e10986 e10990 :=
  baseFull (.red_app e10985 e10989 e10964 (h15555 s) ⟨by decide, by decide⟩)

private theorem h15558 (s : Reads G) : Core.Red G.1 G.2 e10990 e10988 :=
  baseFull (.red_beta e10780 e10988 e10964 e10988 (by exact plugCorrect [e10964] rfl e10988 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15559 (s : Reads G) : Core.Red G.1 G.2 e10986 e10988 :=
  baseFull (.red_trans e10986 e10990 e10988 (h15556 s) (h15558 s) ⟨by decide, by decide⟩)

private theorem h15560 (s : Reads G) : Core.Red G.1 G.2 e10987 e10991 :=
  baseFull (.red_app e10986 e10988 e10967 (h15559 s) ⟨by decide, by decide⟩)

private theorem h15561 (s : Reads G) : Core.Red G.1 G.2 e10991 e10967 :=
  baseFull (.red_beta e10781 e5 e10967 e10967 (by exact plugCorrect [e10967] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15562 (s : Reads G) : Core.Red G.1 G.2 e10987 e10967 :=
  baseFull (.red_trans e10987 e10991 e10967 (h15560 s) (h15561 s) ⟨by decide, by decide⟩)

private theorem h15563 (s : Reads G) : Core.Red G.1 G.2 e10983 e10967 :=
  baseFull (.red_trans e10983 e10987 e10967 (h15551 s) (h15562 s) ⟨by decide, by decide⟩)

private theorem h15564 (s : Reads G) : Core.Red G.1 G.2 e10981 e10967 :=
  baseFull (.red_trans e10981 e10983 e10967 (h15538 s) (h15563 s) ⟨by decide, by decide⟩)

private theorem h15565 (s : Reads G) : Core.Red G.1 G.2 e10971 e10967 :=
  baseFull (.red_trans e10971 e10981 e10967 (h15531 s) (h15564 s) ⟨by decide, by decide⟩)

private theorem h15566 (s : Reads G) : Core.Red G.1 G.2 e10966 e10992 :=
  baseFull (.red_app e10958 e10969 e10753 (h15506 s) ⟨by decide, by decide⟩)

private theorem h15567 (s : Reads G) : Core.Red G.1 G.2 e10967 e10993 :=
  baseFull (.red_app e10966 e10992 e10756 (h15566 s) ⟨by decide, by decide⟩)

private theorem h15568 (s : Reads G) : Core.Red G.1 G.2 e10992 e10994 :=
  baseFull (.red_app e10969 e10975 e10753 (h15517 s) ⟨by decide, by decide⟩)

private theorem h15578 (s : Reads G) : Core.Red G.1 G.2 e10994 e10998 :=
  baseFull (.red_beta e10780 e10974 e10753 e10998 (by exact plugCorrect [e10753] rfl e10974 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15579 (s : Reads G) : Core.Red G.1 G.2 e10992 e10998 :=
  baseFull (.red_trans e10992 e10994 e10998 (h15568 s) (h15578 s) ⟨by decide, by decide⟩)

private theorem h15580 (s : Reads G) : Core.Red G.1 G.2 e10993 e10999 :=
  baseFull (.red_app e10992 e10998 e10756 (h15579 s) ⟨by decide, by decide⟩)

private theorem h15586 (s : Reads G) : Core.Red G.1 G.2 e10999 e11001 :=
  baseFull (.red_beta e10781 e10997 e10756 e11001 (by exact plugCorrect [e10756] rfl e10997 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15595 (s : Reads G) : Core.Red G.1 G.2 e11001 e11003 :=
  NatBoolDispatchAt.dispatchReduced s.bool _ true (.inl rfl) rfl rfl rfl rfl

private theorem h15596 (s : Reads G) : Core.Red G.1 G.2 e11002 e11004 :=
  baseFull (.red_app e10985 e10989 e10753 (h15555 s) ⟨by decide, by decide⟩)

private theorem h15598 (s : Reads G) : Core.Red G.1 G.2 e11004 e10988 :=
  baseFull (.red_beta e10780 e10988 e10753 e10988 (by exact plugCorrect [e10753] rfl e10988 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15599 (s : Reads G) : Core.Red G.1 G.2 e11002 e10988 :=
  baseFull (.red_trans e11002 e11004 e10988 (h15596 s) (h15598 s) ⟨by decide, by decide⟩)

private theorem h15600 (s : Reads G) : Core.Red G.1 G.2 e11003 e11005 :=
  baseFull (.red_app e11002 e10988 e10756 (h15599 s) ⟨by decide, by decide⟩)

private theorem h15601 (s : Reads G) : Core.Red G.1 G.2 e11005 e10756 :=
  baseFull (.red_beta e10781 e5 e10756 e10756 (by exact plugCorrect [e10756] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15602 (s : Reads G) : Core.Red G.1 G.2 e11003 e10756 :=
  baseFull (.red_trans e11003 e11005 e10756 (h15600 s) (h15601 s) ⟨by decide, by decide⟩)

private theorem h15603 (s : Reads G) : Core.Red G.1 G.2 e11001 e10756 :=
  baseFull (.red_trans e11001 e11003 e10756 (h15595 s) (h15602 s) ⟨by decide, by decide⟩)

private theorem h15604 (s : Reads G) : Core.Red G.1 G.2 e10999 e10756 :=
  baseFull (.red_trans e10999 e11001 e10756 (h15586 s) (h15603 s) ⟨by decide, by decide⟩)

private theorem h15605 (s : Reads G) : Core.Red G.1 G.2 e10993 e10756 :=
  baseFull (.red_trans e10993 e10999 e10756 (h15580 s) (h15604 s) ⟨by decide, by decide⟩)

private theorem h15606 (s : Reads G) : Core.DefEq G.1 G.2 e10993 e10756 true :=
  baseFull (.defeq_red e10993 e10756 e10756 true true false (h15605 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e10756 [] (Spine.spine_head e10756 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15607 (s : Reads G) : Core.DefEq G.1 G.2 e10967 e10756 true :=
  baseFull (.defeq_red e10967 e10993 e10756 true true true (h15567 s) (fun _ => h15606 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15608 (s : Reads G) : Core.DefEq G.1 G.2 e10971 e10756 true :=
  baseFull (.defeq_red e10971 e10967 e10756 true true true (h15565 s) (fun _ => h15607 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15609 (s : Reads G) : Core.DefEq G.1 G.2 e10968 e10756 true :=
  baseFull (.defeq_red e10968 e10971 e10756 true true true (h15508 s) (fun _ => h15608 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15610 (s : Reads G) : Core.DefEq G.1 G.2 e10956 e10756 true :=
  baseFull (.defeq_red e10956 e10968 e10756 true true true (h15505 s) (fun _ => h15609 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15611 (s : Reads G) : Core.DefEq G.1 G.2 e10954 e10756 true :=
  baseFull (.defeq_red e10954 e10956 e10756 true true true (h15481 s) (fun _ => h15610 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15612 (s : Reads G) : Core.DefEq G.1 G.2 e10872 e10756 true :=
  baseFull (.defeq_red e10872 e10954 e10756 true true true (h15479 s) (fun _ => h15611 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15613 (s : Reads G) : Core.DefEq G.1 G.2 e10756 e10872 true :=
  baseFull (.defeq_symm e10756 e10872 true true (h15612 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15615 (s : Reads G) : Core.Check G.1 G.2 e10840 e10877 :=
  baseFull (.check_app e10839 e10825 e10878 e10872 e10877 e10756 e10877 (h15475 s) (.inl rfl) (h15268 s) (fun _ => h15613 s) (by exact plugCorrect [e10825] rfl e10877 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15616 (s : Reads G) : Core.Red G.1 G.2 e10877 e10870 :=
  baseFull (.red_beta e577 e10821 e10765 e10870 (by exact plugCorrect [e10765] rfl e10821 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15619 (s : Reads G) : Core.Red G.1 G.2 e10865 e10870 :=
  baseFull (.red_beta e577 e10835 e10765 e10870 (by exact plugCorrect [e10765] rfl e10835 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15625 (s : Reads G) : Core.DefEq G.1 G.2 e10865 e10870 true :=
  baseFull (.defeq_red e10865 e10870 e10870 true true false (h15619 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 951 [(Level.param 0)] [e10753,e10765,e10765]) s.elim85 s.plain85) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15626 (s : Reads G) : Core.DefEq G.1 G.2 e10870 e10865 true :=
  baseFull (.defeq_symm e10870 e10865 true true (h15625 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15627 (s : Reads G) : Core.DefEq G.1 G.2 e10877 e10865 true :=
  baseFull (.defeq_red e10877 e10870 e10865 true true true (h15616 s) (fun _ => h15626 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15629 (s : Reads G) : Core.Check G.1 G.2 e10841 e10868 :=
  baseFull (.check_app e10837 e10840 e10869 e10865 e10868 e10877 e10868 (h15231 s) (.inl rfl) (h15615 s) (fun _ => h15627 s) (by exact plugCorrect [e10840] rfl e10868 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15633 (s : Reads G) : Core.Check G.1 G.2 e10846 e11007 :=
  baseFull (.check_app e10841 e10770 e10868 e577 e10867 e577 e11007 (h15629 s) (.inl rfl) (h14998 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10770] rfl e10867 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15634 (s : Reads G) : Core.Check G.1 G.2 e10815 e10812 :=
  baseFull (.check_fvar 3 e10812 ⟨by decide, by decide⟩)

private theorem h15636 (s : Reads G) : Core.Check G.1 G.2 e10849 e11006 :=
  baseFull (.check_app e10846 e10815 e11007 e10812 e11006 e10812 e11006 (h15633 s) (.inl rfl) (h15634 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10815] rfl e11006 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15638 (s : Reads G) : Core.Check G.1 G.2 e10848 e11007 :=
  baseFull (.check_lam e10812 e10847 e10849 e11006 e11006 e9 3 Level.zero (by decide) (by exact plugCorrect [e10815] rfl e10847 0 (by decide)) (h15091 s) (.inl rfl) (h15636 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15646 (s : Reads G) : Core.Check G.1 G.2 e10845 e10868 :=
  baseFull (.check_lam e577 e10844 e10848 e11007 e10867 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e10770] rfl e10844 0 (by decide)) (h2468 s) (.inl rfl) (h15638 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15662 (s : Reads G) : Core.Check G.1 G.2 e10833 e11011 :=
  baseFull (.check_lam e577 e10832 e10845 e10868 e11010 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e10765] rfl e10832 0 (by decide)) (h2468 s) (.inl rfl) (h15646 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15680 (s : Reads G) : Core.Check G.1 G.2 e1761 e11016 :=
  baseFull (.check_lam e256 e1760 e10833 e11011 e11015 e2 0 (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e10753] rfl e1760 0 (by decide)) (h4270 s) (.inl rfl) (h15662 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15688 (s : Reads G) : Core.Red G.1 G.2 e11006 e10813 :=
  baseFull (.red_beta e577 e10835 e10770 e10813 (by exact plugCorrect [e10770] rfl e10835 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15691 (s : Reads G) : Core.DefEq G.1 G.2 e11006 e10813 true :=
  baseFull (.defeq_red e11006 e10813 e10813 true true false (h15688 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 951 [(Level.param 0)] [e10753,e10765,e10770]) s.elim85 s.plain85) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15692 (s : Reads G) : Core.DefEq G.1 G.2 e11007 e10814 true :=
  baseFull (.defeq_pi e10812 e10812 e11006 e10813 e11006 e10813 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e10815] rfl e11006 0 (by decide)) (by exact plugCorrect [e10815] rfl e10813 0 (by decide)) (fun _ => h15691 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h15693 (s : Reads G) : Core.DefEq G.1 G.2 e10868 e10811 true :=
  baseFull (.defeq_pi e577 e577 e10867 e10810 e11007 e10814 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e10770] rfl e10867 0 (by decide)) (by exact plugCorrect [e10770] rfl e10810 0 (by decide)) (fun _ => h15692 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h15694 (s : Reads G) : Core.DefEq G.1 G.2 e11011 e10805 true :=
  baseFull (.defeq_pi e577 e577 e11010 e10804 e10868 e10811 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e10765] rfl e11010 0 (by decide)) (by exact plugCorrect [e10765] rfl e10804 0 (by decide)) (fun _ => h15693 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h15695 (s : Reads G) : Core.DefEq G.1 G.2 e11016 e1737 true :=
  baseFull (.defeq_pi e256 e256 e11015 e1736 e11011 e10805 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e10753] rfl e11015 0 (by decide)) (by exact plugCorrect [e10753] rfl e1736 0 (by decide)) (fun _ => h15694 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e1737
def declValue : Expr := e1761
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "noConfusion"),1,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 1; decide⟩ (Level.imax (Level.succ (Level.param 0)) (Level.param 0))
    ⟨_,h15106 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 1; decide⟩,_,h15680 s,.inr (relax (h15695 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 15 => (ConLeche.Name.str .anonymous "Bool")
  | 157 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "casesOn")
  | 951 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "noConfusionType")
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 957 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "ndrec")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 950).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 950)) := by decide

end VLean.TermAdmission.NatProofBoolNoConfusion

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofAbsurd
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
private abbrev e761 : Expr := (Expr.const 153 [])
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e770 : Expr := (Expr.pi e761 e256)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e771 : Expr := (Expr.app e7 e5)
private abbrev e772 : Expr := (Expr.pi e761 e771)
private abbrev e773 : Expr := (Expr.pi e770 e772)
private abbrev e762 : Expr := (Expr.pi e5 e761)
private abbrev e763 : Expr := (Expr.lam e9 e762)
private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e6638 : Expr := (Expr.fvar 0 e9)
private abbrev e764 : Expr := (Expr.const 155 [])
private abbrev e6639 : Expr := (Expr.app e764 e6638)
private abbrev e6643 : Expr := (Expr.fvar 1 e256)
private abbrev e6644 : Expr := (Expr.pi e6639 e6643)
private abbrev e6647 : Expr := (Expr.fvar 2 e6639)
private abbrev e6645 : Expr := (Expr.pi e6638 e6644)
private abbrev e6646 : Expr := (Expr.fvar 2 e6638)
private abbrev e6648 : Expr := (Expr.sort (Level.imax (Level.succ (Level.param 0)) (Level.param 0)))
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e6640 : Expr := (Expr.pi e6639 e8)
private abbrev e6641 : Expr := (Expr.pi e6638 e6640)
private abbrev e6642 : Expr := (Expr.pi e256 e6641)
private abbrev e765 : Expr := (Expr.app e764 e8)
private abbrev e766 : Expr := (Expr.pi e765 e8)
private abbrev e767 : Expr := (Expr.pi e7 e766)
private abbrev e768 : Expr := (Expr.pi e256 e767)
private abbrev e769 : Expr := (Expr.pi e9 e768)
private abbrev e774 : Expr := (Expr.const 154 [(Level.param 0)])
private abbrev e6652 : Expr := (Expr.lam e761 e6643)
private abbrev e6663 : Expr := (Expr.fvar 2 e761)
private abbrev e6664 : Expr := (Expr.app e6652 e5)
private abbrev e6665 : Expr := (Expr.pi e761 e6664)
private abbrev e6653 : Expr := (Expr.app e774 e6652)
private abbrev e6660 : Expr := (Expr.fvar 3 e6639)
private abbrev e6666 : Expr := (Expr.app e763 e6638)
private abbrev e6667 : Expr := (Expr.pi e6638 e761)
private abbrev e6661 : Expr := (Expr.app e6660 e6646)
private abbrev e6668 : Expr := (Expr.app e6652 e6661)
private abbrev e6662 : Expr := (Expr.app e6653 e6661)
private abbrev e6657 : Expr := (Expr.app e5 e6646)
private abbrev e6669 : Expr := (Expr.app e6652 e6657)
private abbrev e6670 : Expr := (Expr.pi e6639 e6669)
private abbrev e6658 : Expr := (Expr.app e6653 e6657)
private abbrev e6659 : Expr := (Expr.lam e6639 e6658)
private abbrev e777 : Expr := (Expr.app e5 e7)
private abbrev e6671 : Expr := (Expr.app e6652 e777)
private abbrev e6672 : Expr := (Expr.pi e6639 e6671)
private abbrev e6673 : Expr := (Expr.pi e6638 e6672)
private abbrev e6654 : Expr := (Expr.app e6653 e777)
private abbrev e6655 : Expr := (Expr.lam e6639 e6654)
private abbrev e6656 : Expr := (Expr.lam e6638 e6655)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e775 : Expr := (Expr.lam e761 e45)
private abbrev e6674 : Expr := (Expr.app e775 e777)
private abbrev e6675 : Expr := (Expr.pi e6639 e6674)
private abbrev e6676 : Expr := (Expr.pi e6638 e6675)
private abbrev e6677 : Expr := (Expr.pi e256 e6676)
private abbrev e776 : Expr := (Expr.app e774 e775)
private abbrev e778 : Expr := (Expr.app e776 e777)
private abbrev e6649 : Expr := (Expr.lam e6639 e778)
private abbrev e6650 : Expr := (Expr.lam e6638 e6649)
private abbrev e6651 : Expr := (Expr.lam e256 e6650)
private abbrev e6678 : Expr := (Expr.pi e765 e6674)
private abbrev e6679 : Expr := (Expr.pi e7 e6678)
private abbrev e6680 : Expr := (Expr.pi e256 e6679)
private abbrev e6681 : Expr := (Expr.pi e9 e6680)
private abbrev e779 : Expr := (Expr.lam e765 e778)
private abbrev e780 : Expr := (Expr.lam e7 e779)
private abbrev e781 : Expr := (Expr.lam e256 e780)
private abbrev e782 : Expr := (Expr.lam e9 e781)

structure Reads (G : Context) : Prop where
  c54 : G.1.constType 155 0 e760 0
  c55 : G.1.constType 153 0 e9 0
  c56 : G.1.constType 154 1 e773 0
  v54 : G.1.constValue 155 e763 0
  plain54 : G.1.natOpClass 155 = 0
  elim54 : G.1.eliminator 155 = false

private theorem h222 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h4270 (s : Reads G) : Core.Check G.1 G.2 e256 e2 :=
  baseFull (.check_sort (Level.param 0) ⟨by decide, by decide⟩)

private theorem h4277 (s : Reads G) : Core.Check G.1 G.2 e6638 e9 :=
  baseFull (.check_fvar 0 e9 ⟨by decide, by decide⟩)

private theorem h4280 (s : Reads G) : Core.Check G.1 G.2 e764 e760 :=
  baseFull (.check_const 155 0 0 [] e760 e760 rfl s.c54 (by lv) ⟨by decide, by decide⟩)

private theorem h4282 (s : Reads G) : Core.Check G.1 G.2 e6639 e9 :=
  baseFull (.check_app e764 e6638 e760 e9 e9 e9 e9 (h4280 s) (.inl rfl) (h4277 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6638] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4284 (s : Reads G) : Core.Check G.1 G.2 e6643 e256 :=
  baseFull (.check_fvar 1 e256 ⟨by decide, by decide⟩)

private theorem h4286 (s : Reads G) : Core.Check G.1 G.2 e6644 e256 :=
  baseFull (.check_pi e6639 e6643 e6643 e9 e256 2 Level.zero (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e6647] rfl e6643 0 (by decide)) (h4282 s) (.inl rfl) (h4284 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4287 (s : Reads G) : Core.Check G.1 G.2 e6645 e256 :=
  baseFull (.check_pi e6638 e6644 e6644 e9 e256 2 Level.zero (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e6646] rfl e6644 0 (by decide)) (h4277 s) (.inl rfl) (h4286 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4292 (s : Reads G) : Core.Check G.1 G.2 e6642 e6648 :=
  baseFull (.check_pi e256 e6641 e6645 e2 e256 1 (Level.succ (Level.param 0)) (Level.param 0) (Level.imax (Level.succ (Level.param 0)) (Level.param 0)) (by decide) (by exact plugCorrect [e6643] rfl e6641 0 (by decide)) (h4270 s) (.inl rfl) (h4287 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4294 (s : Reads G) : Core.Check G.1 G.2 e769 e6648 :=
  baseFull (.check_pi e9 e768 e6642 e0 e6648 0 (Level.succ Level.zero) (Level.imax (Level.succ (Level.param 0)) (Level.param 0)) (Level.imax (Level.succ (Level.param 0)) (Level.param 0)) (by decide) (by exact plugCorrect [e6638] rfl e768 0 (by decide)) (h222 s) (.inl rfl) (h4292 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4329 (s : Reads G) : Core.Check G.1 G.2 e774 e773 :=
  baseFull (.check_const 154 1 0 [(Level.param 0)] e773 e773 rfl s.c56 (by lv) ⟨by decide, by decide⟩)

private theorem h4331 (s : Reads G) : Core.Check G.1 G.2 e761 e9 :=
  baseFull (.check_const 153 0 0 [] e9 e9 rfl s.c55 (by lv) ⟨by decide, by decide⟩)

private theorem h4334 (s : Reads G) : Core.Check G.1 G.2 e6652 e770 :=
  baseFull (.check_lam e761 e6643 e6643 e256 e256 e9 2 Level.zero (by decide) (by exact plugCorrect [e6663] rfl e6643 0 (by decide)) (h4331 s) (.inl rfl) (h4284 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4341 (s : Reads G) : Core.Check G.1 G.2 e6653 e6665 :=
  baseFull (.check_app e774 e6652 e773 e770 e772 e770 e6665 (h4329 s) (.inl rfl) (h4334 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6652] rfl e772 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4342 (s : Reads G) : Core.Check G.1 G.2 e6660 e6639 :=
  baseFull (.check_fvar 3 e6639 ⟨by decide, by decide⟩)

private theorem h4344 (s : Reads G) : Core.Red G.1 G.2 e764 e763 :=
  baseFull (.red_delta 155 0 0 [] e763 e760 e763 rfl s.plain54 s.elim54 s.v54 s.c54 (by lv) ⟨by decide, by decide⟩)

private theorem h4345 (s : Reads G) : Core.Red G.1 G.2 e6639 e6666 :=
  baseFull (.red_app e764 e763 e6638 (h4344 s) ⟨by decide, by decide⟩)

private theorem h4349 (s : Reads G) : Core.Red G.1 G.2 e6666 e6667 :=
  baseFull (.red_beta e9 e762 e6638 e6667 (by exact plugCorrect [e6638] rfl e762 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4350 (s : Reads G) : Core.Red G.1 G.2 e6639 e6667 :=
  baseFull (.red_trans e6639 e6666 e6667 (h4345 s) (h4349 s) ⟨by decide, by decide⟩)

private theorem h4351 (s : Reads G) : Core.Check G.1 G.2 e6646 e6638 :=
  baseFull (.check_fvar 2 e6638 ⟨by decide, by decide⟩)

private theorem h4353 (s : Reads G) : Core.Check G.1 G.2 e6661 e761 :=
  baseFull (.check_app e6660 e6646 e6639 e6638 e761 e6638 e761 (h4342 s) (.inr (h4350 s)) (h4351 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6646] rfl e761 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4358 (s : Reads G) : Core.Check G.1 G.2 e6662 e6668 :=
  baseFull (.check_app e6653 e6661 e6665 e761 e6664 e761 e6668 (h4341 s) (.inl rfl) (h4353 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6661] rfl e6664 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4364 (s : Reads G) : Core.Check G.1 G.2 e6659 e6670 :=
  baseFull (.check_lam e6639 e6658 e6662 e6668 e6669 e9 3 Level.zero (by decide) (by exact plugCorrect [e6660] rfl e6658 0 (by decide)) (h4282 s) (.inl rfl) (h4358 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4372 (s : Reads G) : Core.Check G.1 G.2 e6656 e6673 :=
  baseFull (.check_lam e6638 e6655 e6659 e6670 e6672 e9 2 Level.zero (by decide) (by exact plugCorrect [e6646] rfl e6655 0 (by decide)) (h4277 s) (.inl rfl) (h4364 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4382 (s : Reads G) : Core.Check G.1 G.2 e6651 e6677 :=
  baseFull (.check_lam e256 e6650 e6656 e6673 e6676 e2 1 (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e6643] rfl e6650 0 (by decide)) (h4270 s) (.inl rfl) (h4372 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4392 (s : Reads G) : Core.Check G.1 G.2 e782 e6681 :=
  baseFull (.check_lam e9 e781 e6651 e6677 e6680 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6638] rfl e781 0 (by decide)) (h222 s) (.inl rfl) (h4382 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4407 (s : Reads G) : Core.Red G.1 G.2 e6668 e6643 :=
  baseFull (.red_beta e761 e6643 e6661 e6643 (by exact plugCorrect [e6661] rfl e6643 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4410 (s : Reads G) : Core.DefEq G.1 G.2 e6668 e6643 true :=
  baseFull (.defeq_red e6668 e6643 e6643 true true false (h4407 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6643 [] (Spine.spine_head e6643 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4411 (s : Reads G) : Core.DefEq G.1 G.2 e6670 e6644 true :=
  baseFull (.defeq_pi e6639 e6639 e6669 e6643 e6668 e6643 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6660] rfl e6669 0 (by decide)) (by exact plugCorrect [e6660] rfl e6643 0 (by decide)) (fun _ => h4410 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4412 (s : Reads G) : Core.DefEq G.1 G.2 e6673 e6645 true :=
  baseFull (.defeq_pi e6638 e6638 e6672 e6644 e6670 e6644 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6646] rfl e6672 0 (by decide)) (by exact plugCorrect [e6646] rfl e6644 0 (by decide)) (fun _ => h4411 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4413 (s : Reads G) : Core.DefEq G.1 G.2 e6677 e6642 true :=
  baseFull (.defeq_pi e256 e256 e6676 e6641 e6673 e6645 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6643] rfl e6676 0 (by decide)) (by exact plugCorrect [e6643] rfl e6641 0 (by decide)) (fun _ => h4412 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4414 (s : Reads G) : Core.DefEq G.1 G.2 e6681 e769 true :=
  baseFull (.defeq_pi e9 e9 e6680 e768 e6677 e6642 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6638] rfl e6680 0 (by decide)) (by exact plugCorrect [e6638] rfl e768 0 (by decide)) (fun _ => h4413 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e769
def declValue : Expr := e782
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str .anonymous "absurd"),1,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 1; decide⟩ (Level.imax (Level.succ (Level.param 0)) (Level.param 0))
    ⟨_,h4294 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 1; decide⟩,_,h4392 s,.inr (relax (h4414 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 153 => (ConLeche.Name.str .anonymous "False")
  | 154 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "False") "rec")
  | 155 => (ConLeche.Name.str .anonymous "Not")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 978).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 978)) := by decide

end VLean.TermAdmission.NatProofAbsurd
