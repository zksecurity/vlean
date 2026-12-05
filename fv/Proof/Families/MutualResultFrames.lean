import Proof.Families.MutualCandidateTelescope
import Proof.Families.RecursiveResultFrames

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

/-- Constructor `j` of member `i` of the mutual block datum is the opened
constructor, with its field count. -/
theorem MutualOpening.ctorHit {b L i member c cl G n} (o : MutualOpening b L i member c cl G n)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (j : Nat) (atCtor : member.ctors[j]? = some c) :
    blkCtor (mutualBlock b n normalized result) i j =
      (c.toConstant.translate n (familyFormals b.numUniverses),c.numFields) := by
  have lt : i < b.members.length := (List.getElem?_eq_some_iff.mp o.memberAt).1
  have mem : b.members[i] = member := (List.getElem?_eq_some_iff.mp o.memberAt).2
  have jlt : j < b.members[i].ctors.length := by
    rw [mem]; exact (List.getElem?_eq_some_iff.mp atCtor).1
  have cAt : b.members[i].ctors[j] = c := by
    have := (List.getElem?_eq_some_iff.mp atCtor).2
    simp only [mem]; exact this
  have := mutualBlock_ctorAt b n normalized result ⟨i,lt⟩ ⟨j,jlt⟩
  simp only [Fin.getElem_fin] at this
  rw [cAt] at this
  exact this

/-- The canonical crest of constructor `j` of member `i` in the datum is the
crest read from the opening. -/
theorem MutualOpening.crestHit {b L i member c cl G n} (o : MutualOpening b L i member c cl G n)
    (injective : Function.Injective n.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (numParams : L.params.length = b.numParams)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (j : Nat) (atCtor : member.ctors[j]? = some c) :
    ∃ ds, (blkCrest (mutualBlock b n normalized result) i j).stripPis c.numFields =
      some (ds,ConLeche.Expr.mkAppN (.fvar (b.numParams+i) (.sort .zero)) o.resultIndices) := by
  let shape := mutualBlock b n normalized result
  have lt : i < b.members.length := (List.getElem?_eq_some_iff.mp o.memberAt).1
  have hit := o.ctorHit normalized result j atCtor
  have names : shape.memberNames = blockFormerNames b n := mutualBlock_memberNames b n normalized result
  have lps : shape.lps = familyFormals b.numUniverses := mutualBlock_lps b n normalized result (by omega)
  obtain ⟨crest,domains,canonical,raw,_⟩ := o.canonical injective distinct numParams
  have actual : blkCrest shape i j = crest := by
    unfold blkCrest
    rw [hit,names,lps]
    change (ConLeche.nestCanonCrest (blockFormerNames b n)
      ((familyFormals b.numUniverses).map ConLeche.Level.param) b.numParams
      (c.toConstant.translate n (familyFormals b.numUniverses)).type).getD default = crest
    rw [canonical]; rfl
  exact ⟨domains,by rw [actual]; exact raw⟩

/-- Parameter opening of a closed constructor introduces only parameter
locals. Its result indices therefore do not read a member-hole slot. -/
theorem MutualOpening.resultIndicesScope {b L i member c cl G n} (o : MutualOpening b L i member c cl G n)
    (closed : (c.toConstant.translate n (familyFormals b.numUniverses)).type.hasFvar = false) :
    ∀ index ∈ o.resultIndices, index.fvarsBelow L.params.length := by
  have scope := (wscoped_instPisWith_phs closed o.opens).fvarsBelow
  have endpoint := ConLeche.Model.Rules.fvarsBelow_piBody c.numFields scope
  rw [← stripPis_snd_eq_piBody c.numFields o.head] at endpoint
  intro index member
  apply ConLeche.Expr.fvarsBelow_getAppArgs _ endpoint
  simp only [ConLeche.Expr.getAppArgs_mkAppN,ConLeche.Expr.getAppArgs,List.nil_append]
  exact List.mem_append_right _ member

/-- The result indices recorded by the fixed-point datum are the
constructor's actual parameter-opened result indices. -/
theorem MutualOpening.resultReading {b L i member c cl G n} (o : MutualOpening b L i member c cl G n)
    (injective : Function.Injective n.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (numParams : L.params.length = b.numParams)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (j : Nat) (atCtor : member.ctors[j]? = some c)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (isorts : List (List ConLeche.Level)) (φ : ConLeche.Name → Nat) (ps hs fs : List V) :
    (BlockData.ofRun M (mutualBlock b n normalized result) isorts).resIdx φ i j ps hs fs =
      o.resultIndices.map (eval M φ (crestVal ps hs) (pushList fs ConLeche.ρ₀)) := by
  let shape := mutualBlock b n normalized result
  have hit := o.ctorHit normalized result j atCtor
  obtain ⟨domains,raw⟩ := o.crestHit injective distinct numParams normalized result j atCtor
  change (blkIdxArgs shape i j).map _ = _
  unfold blkIdxArgs
  rw [hit,← stripPis_snd_eq_piBody c.numFields raw]
  simp only [ConLeche.Expr.getAppArgs_mkAppN,ConLeche.Expr.getAppArgs,List.nil_append]

/-- For a fixed constructor field list, result indices are identical at
every pair of candidate hole lists. No fitting assumption is needed. -/
theorem MutualOpening.resultInvariant {b L i member c cl G n} (o : MutualOpening b L i member c cl G n)
    (injective : Function.Injective n.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (numParams : L.params.length = b.numParams)
    (closed : (c.toConstant.translate n (familyFormals b.numUniverses)).type.hasFvar = false)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (j : Nat) (atCtor : member.ctors[j]? = some c)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (isorts : List (List ConLeche.Level)) (φ : ConLeche.Name → Nat) (ps hs hs' fs : List V)
    (count : ps.length = L.params.length) :
    let d := BlockData.ofRun M (mutualBlock b n normalized result) isorts
    d.resIdx φ i j ps hs fs = d.resIdx φ i j ps hs' fs := by
  intro d
  rw [o.resultReading injective distinct numParams normalized result j atCtor M isorts φ ps hs fs,
    o.resultReading injective distinct numParams normalized result j atCtor M isorts φ ps hs' fs]
  apply List.map_congr_left
  intro index member
  exact eval_congr_σ (fun q bound => (crestVal_lt (count.symm ▸ bound)).trans
    (crestVal_lt (count.symm ▸ bound)).symm) _ (o.resultIndicesScope closed index member)

end VLean.Core.Families
