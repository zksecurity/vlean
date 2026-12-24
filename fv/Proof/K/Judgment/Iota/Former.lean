import Proof.K.Judgment.Iota.Helpers
import Proof.K.Judgment.LiteralTyping.Reads
import Proof.K.Levels.Predicates

/-! The two ranked premises of the firing case.

`former-positive`, AIR 183, is read from its provider row: the family's
declared type at a smaller rank ends in a sort after some binders, and
the level of that sort is positive.

The iota certificates, AIRs 190 and 191, supply the range of their rank.
What a certificate establishes below that rank stays the premise
`ReadsCertificate`. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Iota
open Swirl Core Core.Families Expressions
open Application (Store)
open LevelNorm (on eq need natural)
open Normal (Active record)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- `former-positive`. Fields family 1 with its universe arity 3 and its
type 4, count 25, level 28, sort 35, rank 44, type rank 49. -/
private def former : LevelNorm.Member where
  air := 183
  selector := 0
  mult := 52
  grouped := false
  bus := 157
  message := [c 1, c 44]
  zeros := [eq 0 36 (k 2), eq 0 37 (c 28)]
  reads := [record 0 7 1 24, record 0 3 35 9, need 0 24 [c 1, c 3, c 4, c 49],
    need 0 105 [c 4, c 25, c 35], need 0 17 [c 28]]
  splits := [natural 0 44, Stuck.child (c 0) 44 49]

def checkFormer (key : OracleCircuit) : Bool := Normal.checkBus key 157 [former]

/-- `iota-certificate`. Its rank is field 194. -/
private def certificate : LevelNorm.Member where
  air := 190
  selector := 0
  mult := 217
  grouped := false
  bus := 160
  message := [c 140, c 182, c 1, c 100, c 69, c 24, c 30, c 8, c 93, c 211, c 194]
  zeros := []
  reads := []
  splits := [natural 0 194]

/-- `iota-certificate-indexed`. Its rank is field 224. -/
private def indexedCertificate : LevelNorm.Member where
  air := 191
  selector := 0
  mult := 250
  grouped := false
  bus := 160
  message := [c 140, c 212, c 1, c 100, c 69, c 24, c 30, c 8, c 93, c 241, c 224]
  zeros := []
  reads := []
  splits := [natural 0 224]

def checkCertificateRanks (key : OracleCircuit) : Bool :=
  Normal.checkBus key 160 [certificate, indexedCertificate]

#guard Generated.candidateCircuit.any checkFormer
#guard Generated.candidateCircuit.any checkCertificateRanks

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context}

/-- A positive former: its declared type, the sort it ends in, and the
positivity of that sort's level. The declared type is read at a rank
below the request's. -/
theorem formerPositive (store : Store key params pvs heights traces events d)
    (ranks : Constants.checkDeclarationRanks key = true)
    (constType : Constants.ReadsConstType key params pvs traces events d Γ)
    (piTail : ReadsPiTail d traces events)
    (level : Levels.checkAir key = true) (predicates : Levels.Predicates.checkInventory key = true)
    (reader : d.readLevel = Levels.read traces) (checked : checkFormer key = true)
    {family rank : F} (sent : ((157, [family, rank]), (1 : F)) ∈ events) :
    rank.val < 2 ^ 28 ∧
    (Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
      ∃ (arity provider count : Nat) (ft : VLean.Expr) (u : Level),
        Γ.1.constType (d.slot family) arity ft provider ∧ PiTail ft count (.sort u) ∧ Pos u) := by
  obtain ⟨m, hm, r, h, payload⟩ := Normal.provider_of_request store.batch checked (by decide) sent
  obtain rfl := List.mem_singleton.mp hm
  simp only [former, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl⟩ := payload
  refine ⟨h.natBound (by decide), fun ih => ?_⟩
  have typeReq : ((24, [cell r.cur 1, cell r.cur 3, cell r.cur 4, cell r.cur 49]), (1 : F)) ∈
      events := h.request (message := [c 1, c 3, c 4, c 49]) (by decide)
  obtain ⟨bound, provider⟩ := Constants.declaration_rank store.batch ranks typeReq
  have lt := Stuck.smaller h (gate := c 0) (parent := 44) (rank := 49) (by decide) (by decide)
    h.live bound
  have slotReq : ((7, cell r.cur 1 :: L.cols r.cur 2 23), (1 : F)) ∈ events :=
    h.record (bus := 7) (start := 1) (width := 24) (by decide)
  obtain ⟨_, _, found⟩ := LiteralTyping.slotRow store.batch slotReq
  have familyType := constType typeReq found provider
    ⟨fun s => ih.check (s.trans lt), fun s => ih.infer (s.trans lt),
      fun s => ih.red (s.trans lt), fun s => ih.defeq (s.trans lt)⟩
  have tail : PiTail (readExpr d traces (cell r.cur 4)) (cell r.cur 25).val
      (readExpr d traces (cell r.cur 35)) :=
    piTail (h.request (message := [c 4, c 25, c 35]) (by decide))
  have posReq : ((17, [cell r.cur 28]), (1 : F)) ∈ events :=
    h.request (message := [c 28]) (by decide)
  have pos : Pos (d.readLevel (cell r.cur 28)) := by
    rw [reader]
    exact Levels.Predicates.pos_of_request store.batch level predicates posReq
  obtain ⟨row, same, kind, u, _⟩ := store.read_ctor (h.expr (start := 35) (by decide)).fields
  have sortTag : cell r.cur 36 = 2 := h.column (rhs := k 2) (by decide)
  have sortLevel : cell r.cur 37 = cell r.cur 28 := h.column (rhs := c 28) (by decide)
  have sortRead : readExpr d traces (cell r.cur 35) = .sort (d.readLevel (cell r.cur 28)) := by
    simpa [construct, kind, u, sortTag, sortLevel] using same
  rw [sortRead] at tail
  exact ⟨_, _, _, _, _, familyType, tail, pos⟩

/-- The rank in a certificate message is a range-checked natural. -/
theorem certificateRank (batch : Batch key params pvs heights traces events)
    (checked : checkCertificateRanks key = true)
    {recursor us before ctor family ctorLevels ctorPrefix ctorArgs indices q rank : F}
    (sent : ((160, [recursor, us, before, ctor, family, ctorLevels, ctorPrefix, ctorArgs, indices,
      q, rank]), (1 : F)) ∈ events) : rank.val < 2 ^ 28 := by
  obtain ⟨m, hm, r, h, payload⟩ := Normal.provider_of_request batch checked (by decide) sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;>
    simp only [certificate, indexedCertificate, List.map_cons, List.map_nil, total,
      List.cons.injEq, and_true] at payload <;>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := payload <;>
    exact h.natBound (by decide)

/-- The ranked premises of the firing case. Only the meaning of a
certificate below its rank is taken as a premise. -/
theorem readsFiring (store : Store key params pvs heights traces events d)
    (ranks : Constants.checkDeclarationRanks key = true)
    (constType : Constants.ReadsConstType key params pvs traces events d Γ)
    (piTail : ReadsPiTail d traces events)
    (level : Levels.checkAir key = true) (predicates : Levels.Predicates.checkInventory key = true)
    (reader : d.readLevel = Levels.read traces) (formers : checkFormer key = true)
    (certificates : checkCertificateRanks key = true)
    (certified : ReadsCertificate key params pvs traces events d Γ) :
    ReadsFiring key params pvs traces events d Γ :=
  ⟨fun sent => formerPositive store ranks constType piTail level predicates reader formers sent,
    fun sent slot => ⟨certificateRank store.batch certificates sent, certified sent slot⟩⟩

end VLean.K.Judgment.Iota
