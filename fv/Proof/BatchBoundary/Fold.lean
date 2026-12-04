import Proof.BatchBoundary.PointExport
import Proof.BatchBoundary.StoreTheorems
import Proof.BatchBoundary.Rebase
import Proof.BatchBoundary.BatchProviders
import Proof.BatchBoundary.InstallPoint

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.AdmissionRules.Boundary VLean.Core VLean.CoreSoundness
open ConLeche.Model ConLeche.Sem

private structure FoldState {V : Type _} [ConLeche.SetTheory V] (base : ModelledPrefix V)
    (s : Store) (j : Inputs s) (addresses : List Value) (a : Value → List Nat → V)
    (prior : List Cell) (p : ModelledPrefix V) : Prop where
  src : p.source = publishPoints (importSource s j) s prior
  ds : p.declarations = RecursorRows.emptyDeclarations
  names : p.names = batchNames s (addressName addresses)
  agree : AgreeOn base.env base.model.M p.model.M
  blocks : p.model.lfpBlocks = base.model.lfpBlocks
  old : ∀ n, (base.env.find? n).isSome = true → p.env.find? n = base.env.find? n
  certificates : ∀ v, CertifiedPoint V (addressName addresses) a base v → CertifiedPoint V (addressName addresses) a p v
  history : PointHistory V (· ∈ addresses) (addressName addresses) a p.env p.model.M
  installed : ∀ i ∈ prior, ∀ v (row : Admission s j (publications s i v)),
    ∃ ord, (PointEntry.mk s j i v ord row).Installed V (addressName addresses) a p.env p.model.M

theorem batchExtension {V : Type _} [ConLeche.SetTheory V] {s : Store} {j : Inputs s} {b : StoreBuses}
    {ports : Ports} {ins outs : List Occurrence} {st : Statement} {reserved locals}
    (base : ModelledPrefix V) (valid : s.Valid j reserved b) (boundary : StoreRows s j b ports ins outs st)
    (points : PointBatchRows s j locals) (bridge : BatchCoreMessages s j locals)
    (addresses : List Value) (all : ∀ i, s.stored .slot i → (s.slot i).address ∈ addresses)
    (a : Value → List Nat → V)
    (hist : PointHistory V (· ∈ addresses) (addressName addresses) a base.env base.model.M)
    (auth : ∀ id v, Occurrence.declaration id v ∈ ins → CertifiedPoint V (addressName addresses) a base v)
    (real : BatchRealizers V base s j locals ins (addressName addresses) a) :
    ∃ p : ModelledPrefix V,
      p.source = publishPoints (importSource s j) s locals ∧
      p.declarations = RecursorRows.emptyDeclarations ∧ p.names = batchNames s (addressName addresses) ∧
      AgreeOn base.env base.model.M p.model.M ∧ p.model.lfpBlocks = base.model.lfpBlocks ∧
      (∀ n, (base.env.find? n).isSome = true → p.env.find? n = base.env.find? n) ∧
      (∀ v, CertifiedPoint V (addressName addresses) a base v → CertifiedPoint V (addressName addresses) a p v) ∧
      PointHistory V (· ∈ addresses) (addressName addresses) a p.env p.model.M ∧
      (∀ i ∈ locals, ∀ v, Admission s j (publications s i v) → CertifiedPoint V (addressName addresses) a p v) ∧
      (∀ i v, Occurrence.declaration i v ∈ outs →
        ∃ d : PointEntry, d.store = s ∧ d.slot = i ∧ d.core = v ∧
          d.Installed V (addressName addresses) a p.env p.model.M ∧
          ∀ vs, vs.length = (formals s i).length → ConLeche.SetTheory.Mem
            (p.model.M (addressName addresses (s.slot i).address) vs)
            (eval p.model.M (ConLeche.Level.assign (formals s i) vs)
              ConLeche.σ₀ ConLeche.ρ₀ (batchTemplate s (addressName addresses) i (s.slot i).ty))) := by
  let name := addressName addresses
  have fold (prior : List Cell) (before : List Cell) (eq : locals = before ++ prior) :
      ∃ p, FoldState base s j addresses a prior p := by
    induction prior generalizing before with
    | nil =>
      obtain ⟨ag,scope⟩ := rebasePointImports base name a boundary (fun i h => (points.ordinary i h).1) auth
      let p : ModelledPrefix V := ⟨importSource s j,RecursorRows.emptyDeclarations,batchNames s name,
        base.env,base.model,base.cover,ag,scope⟩
      exact ⟨p,⟨(publishNil _ _).symm,rfl,rfl,fun _ _ => rfl,rfl,fun _ _ => rfl,fun _ x => x,hist,
        fun _ h => False.elim (List.not_mem_nil h)⟩⟩
    | cons i prior ih =>
      have here : i ∈ locals := by simp [eq]
      have stored := ((points.exactSlots i).mp here).1
      obtain ⟨v,row⟩ := points.admission i here
      let d : PointEntry := ⟨s,j,i,v,(points.ordinary i stored).1,row⟩
      obtain ⟨p,hp⟩ := ih (before ++ [i]) (by simpa [List.append_assoc] using eq)
      have cert k (hk : k ∈ prior) w (h : Admission s j (publications s k w)) :
          CertifiedPoint V name a p w := by
        obtain ⟨ord,inst⟩ := hp.installed k hk w h
        exact ⟨⟨s,j,k,w,ord,h⟩,rfl,inst⟩
      have imported id w (hw : Occurrence.declaration id w ∈ ins) := hp.certificates w (auth id w hw)
      have ax := real before i prior eq
      obtain ⟨q,src,ds,names,env,agree,blocks,history,hit,_⟩ :=
        extendPoint V p d reserved b valid stored (· ∈ addresses) name a (all i stored)
          (addressNameInjective addresses) hp.names ⟨_,rfl⟩ hp.history
          (hp.src ▸ batchCoordinate points eq) (hp.src ▸ hp.ds ▸ batchReadsAt valid points bridge eq)
          (fun kind => ax kind p hp.agree hp.old imported cert)
      have growEnv :
          (∀ n, (p.env.find? n).isSome = true → q.env.find? n = p.env.find? n) ∧
          (∀ t : ConLeche.Expr, t.constsResolve p.env = true → t.constsResolve q.env = true) := by
        split at env
        · rw [env]; exact ⟨fun _ _ => rfl,fun _ h => h⟩
        · have fresh : p.env.find? (batchRecord s name i).name = none := by
            rw [batchRecordName]
            cases h : p.env.find? (name d.address) with
            | none => exact h
            | some ci => rename_i missing; exact False.elim (missing (by rw [h]; rfl))
          rw [env]
          exact ⟨fun _ h => ConLeche.Env.find?_cons_of_isSome fresh h,fun _ => ConLeche.Expr.constsResolve_mono⟩
      have carry {entry : PointEntry} (h : entry.Installed V name a p.env p.model.M) :=
        pointEntryGrow h agree growEnv.1 growEnv.2
      refine ⟨q,⟨src.trans (hp.src ▸ publishCons _ _ _ _),ds.trans hp.ds,names.trans hp.names,?_,
        blocks.trans hp.blocks,?_,?_,history,?_⟩⟩
      · intro n hn
        exact (hp.agree n hn).trans (agree n (hp.old n hn ▸ hn))
      · intro n hn
        exact (growEnv.1 n (hp.old n hn ▸ hn)).trans (hp.old n hn)
      · intro w hw
        obtain ⟨e,he,h⟩ := hp.certificates w hw
        exact ⟨e,he,carry h⟩
      · intro k hk w h
        rcases List.mem_cons.mp hk with rfl | earlier
        · exact ⟨(points.ordinary _ stored).1,pointEntryReuse (d' := d) hit rfl⟩
        · obtain ⟨ord,h⟩ := hp.installed k earlier w h
          exact ⟨ord,carry h⟩
  obtain ⟨p,result⟩ := fold locals [] rfl
  refine ⟨p,result.src,result.ds,result.names,result.agree,result.blocks,result.old,
    result.certificates,result.history,?_,?_⟩
  · intro i hi v row
    obtain ⟨ord,hit⟩ := result.installed i hi v row
    exact ⟨⟨s,j,i,v,ord,row⟩,rfl,hit⟩
  · intro i v hv
    have read := (VLean.AdmissionRules.Boundary.exportPublications s j b ports reserved valid ins outs st boundary).2 i v hv
    have mem := (points.exactSlots i).mpr ⟨read.2.1, read.2.2.1⟩
    have row := pointExport read.2.2.2.2.2.2.1 (points.ordinary i read.2.1).1 (points.admission i mem)
    obtain ⟨ord,hit⟩ := result.installed i mem v row
    let d : PointEntry := ⟨s,j,i,v,ord,row⟩
    exact ⟨d,rfl,rfl,rfl,hit,installedMember (d := d) p.model hit⟩

end VLean.AdmissionSoundness
