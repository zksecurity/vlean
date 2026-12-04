import Proof.BatchBoundary.PointHistory

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.Core VLean.CoreSoundness
open ConLeche.Model ConLeche.Sem ConLeche.SetTheory

theorem extendPoint (V : Type _) [ConLeche.SetTheory V] (base : ModelledPrefix V)
    (d : PointEntry) (reserved : ConLeche.Name → Option Value) (b : StoreBuses)
    (valid : d.store.Valid d.inputs reserved b) (stored : d.store.stored .slot d.slot)
    (domain : Value → Prop) (name : Value → ConLeche.Name) (a : Value → List Nat → V)
    (included : domain d.address) (distinct : ∀ x, domain x → ∀ y, domain y → name x = name y → x = y)
    (names : base.names = batchNames d.store name) (numeric : ∃ k, name d.address = .num .anonymous k)
    (prior : PointHistory V domain name a base.env base.model.M)
    (coordinate : OrdinaryCoordinate base.source d.store d.slot)
    (bridge : PointReadsAt d.store d.inputs d.slot base.source base.declarations)
    (real : (d.store.slot d.slot).kind = 0 → ∀ vs, vs.length = (formals d.store d.slot).length →
      ConLeche.SetTheory.Mem (a d.address vs) (ConLeche.Sem.eval base.model.M
        (ConLeche.Level.assign (formals d.store d.slot) vs) ConLeche.σ₀ ConLeche.ρ₀
        (batchTemplate d.store name d.slot (d.store.slot d.slot).ty))) :
    ∃ p : ModelledPrefix V,
      p.source = publishPoints base.source d.store [d.slot] ∧ p.declarations = base.declarations ∧
      p.names = base.names ∧ p.env = (if (base.env.find? (name d.address)).isSome then base.env
        else ⟨batchRecord d.store name d.slot :: base.env.consts, base.env.tables⟩) ∧
      ConLeche.Sem.AgreeOn base.env base.model.M p.model.M ∧ p.model.lfpBlocks = base.model.lfpBlocks ∧
      PointHistory V domain name a p.env p.model.M ∧ d.Installed V name a p.env p.model.M ∧
      (∀ vs, vs.length = (formals d.store d.slot).length →
        ConLeche.SetTheory.Mem (p.model.M (name d.address) vs) (ConLeche.Sem.eval p.model.M
          (ConLeche.Level.assign (formals d.store d.slot) vs) ConLeche.σ₀ ConLeche.ρ₀
          (batchTemplate d.store name d.slot (d.store.slot d.slot).ty))) := by
  let n := batchNames d.store name
  let c := d.store.slot d.slot
  let ci := batchRecord d.store name d.slot
  let addr := name d.address
  let ps := formals d.store d.slot
  let ty := batchTemplate d.store name d.slot c.ty
  let body := batchTemplate d.store name d.slot c.value
  have ag : Recursive.Agreements base.source base.declarations n base.env := by
    simpa only [n,← names] using base.agreements
  have sc : PublicationScope base.source base.declarations fun k => (base.env.find? (n.constant k)).isSome = true :=
    by simpa only [n,← names] using base.scope
  have doneAt {E : ConLeche.Env} (m : EnvModel V E) (cover : LfpCover m [])
      (agr : Recursive.Agreements base.source base.declarations n E)
      (scope : PublicationScope base.source base.declarations fun k => (E.find? (n.constant k)).isSome = true)
      (hit : d.Installed V name a E m.M)
      (same : E = (if (base.env.find? addr).isSome then base.env else base.env.consC ci))
      (ext : AgreeOn base.env base.model.M m.M) (blocks : m.lfpBlocks = base.model.lfpBlocks)
      (hist : PointHistory V domain name a E m.M) :
    ∃ p : ModelledPrefix V,
      p.source = publishPoints base.source d.store [d.slot] ∧ p.declarations = base.declarations ∧
      p.names = base.names ∧ p.env = (if (base.env.find? (name d.address)).isSome then base.env
        else ⟨batchRecord d.store name d.slot :: base.env.consts, base.env.tables⟩) ∧
      ConLeche.Sem.AgreeOn base.env base.model.M p.model.M ∧ p.model.lfpBlocks = base.model.lfpBlocks ∧
      PointHistory V domain name a p.env p.model.M ∧ d.Installed V name a p.env p.model.M ∧
      (∀ vs, vs.length = (formals d.store d.slot).length →
        ConLeche.SetTheory.Mem (p.model.M (name d.address) vs) (ConLeche.Sem.eval p.model.M
          (ConLeche.Level.assign (formals d.store d.slot) vs) ConLeche.σ₀ ConLeche.ρ₀
          (batchTemplate d.store name d.slot (d.store.slot d.slot).ty))) := by
    let result : ModelledPrefix V := ⟨_,base.declarations,n,E,m,cover,
      pointAgreementsAfter agr coordinate hit.1,pointScopeAfter scope hit.1⟩
    exact Exists.intro result ⟨rfl,rfl,names.symm,same,ext,blocks,hist,hit,installedMember m hit⟩
  cases h : base.env.find? addr with
  | some old =>
    rw [← h]
    obtain ⟨earlier,ha,recorded⟩ := prior d included (by change (base.env.find? addr).isSome = true; rw [h]; rfl)
    exact doneAt base.model base.cover ag sc (pointEntryReuse recorded ha.symm) (by rw [h]; rfl)
      (fun _ _ => rfl) rfl prior
  | none =>
    rw [← h]
    have nameAt : n.constant d.slot.val = addr := batchNameAt ..
    have ciName : ci.name = addr := batchRecordName ..
    have fresh : base.env.find? ci.name = none := ciName ▸ h
    obtain ⟨code,num⟩ := numeric
    let low := base.model.normalize
    have ts := pointTypingAt (d := d) valid bridge
    have has := fun nz => ((readPoint d.ordinary d.admission).body nz).1
    have bounds e (sel : e = c.ty ∨ c.hasValue = 1 ∧ e = c.value) :=
      namedTemplateBounds valid stored sel n _ (formalLength d.store d.slot)
    have resolved : ty.constsResolve base.env = true := closedCheckResolves base.model
      (prefixFormals ag ps).environment ts.formation.choose_spec.choose_spec.1 (bounds _ (.inl rfl)).1
    have bRes (nz : c.kind ≠ 0) : body.constsResolve base.env = true := closedCheckResolves base.model
      (prefixFormals ag ps).environment (ts.body nz).choose_spec.1 (bounds _ (.inr ⟨has nz,rfl⟩)).1
    obtain ⟨m,ext,_,cov,bl,val⟩ := installAddressedPoint valid stored has n code (nameAt.trans num)
      low (prefixFormals ag ps) ts (nameAt ▸ h) base.model.normalize_offBase
      (base.cover.ofLfpBlocks base.model.normalize_lfpBlocks) (a d.address)
      (fun ax vs len => by
        change a d.address vs ∈ˢ eval low.M (ConLeche.Level.assign ps vs) ConLeche.σ₀ ConLeche.ρ₀ ty
        rw [← eval_congr_M base.model.normalize_agree _ resolved]
        exact real ax vs len)
    have ext' : AgreeOn base.env base.model.M m.M :=
      fun x hx => (base.model.normalize_agree x hx).trans (ext x hx)
    have recEq : pointRecordAt d.store n d.slot = ci := addressedRecord ..
    have freshRec : base.env.find? (pointRecordAt d.store n d.slot).name = none := recEq ▸ fresh
    have old (x : ConLeche.Name) (hx : (base.env.find? x).isSome = true) :=
      ConLeche.Env.find?_cons_of_isSome freshRec hx
    have agr := growPrefixAgreements ag sc (fun k => old (n.constant k))
      (fun k => base.model.wf.findTable?_cons freshRec (n.constant k))
    have scope : PublicationScope base.source base.declarations fun k =>
        ((base.env.consC (pointRecordAt d.store n d.slot)).find? (n.constant k)).isSome = true := by
      have lift (k : Nat) (hk : (base.env.find? (n.constant k)).isSome = true) :
          ((base.env.consC (pointRecordAt d.store n d.slot)).find? (n.constant k)).isSome = true :=
        (old _ hk) ▸ hk
      exact ⟨fun _ _ _ _ x => lift _ (sc.constType _ _ _ _ x),
        fun _ _ _ x => lift _ (sc.constValue _ _ _ x),fun _ _ _ _ x => lift _ (sc.recData _ _ _ _ x),
        fun _ _ _ x => (sc.ctorOf _ _ _ x).imp (lift _) (lift _),
        fun _ _ _ _ _ x => lift _ (sc.indData _ _ _ _ _ x),fun _ _ _ _ x => lift _ (sc.ctorData _ _ _ _ x),
        fun _ _ _ x => lift _ (sc.recK _ _ _ x),fun _ _ _ _ _ x => (sc.recItem _ _ _ _ _ x).imp (lift _) (lift _)⟩
    have hit : d.Installed V name a (base.env.consC (pointRecordAt d.store n d.slot)) m.M := by
      refine ⟨?_,?_,?_⟩
      · change (base.env.consC (pointRecordAt d.store n d.slot)).find? addr = some ci
        rw [recEq,← ciName]
        exact ConLeche.Env.find?_cons_self _ _
      · intro kind
        apply ConLeche.Expr.constsResolve_mono
        apply bRes
        rcases kind with h|h <;> change c.kind = _ at h <;> rw [h] <;> decide
      · intro vs
        change m.M addr vs = _
        rw [← nameAt,val vs]
        split
        · rfl
        split
        · exact pointProofValue m name agr valid stored bridge (by assumption) vs
        · rfl
    apply doneAt m cov agr scope hit (by rw [h,recEq]; rfl) ext' bl
    intro e he found
    by_cases sameName : name e.address = addr
    · exact ⟨d,(distinct _ he _ included sameName).symm,hit⟩
    · have he' : (base.env.find? (name e.address)).isSome = true := by
        change ((base.env.consC (pointRecordAt d.store n d.slot)).find? (name e.address)).isSome = true at found
        rw [ConLeche.Env.consC,ConLeche.Env.find?_cons,recEq,ciName,ite_eq_right (Ne.symm sameName)] at found
        exact found
      obtain ⟨p,hp,pub⟩ := prior e he he'
      exact ⟨p,hp,pointEntryGrow pub ext' old (fun _ => ConLeche.Expr.constsResolve_mono)⟩

end VLean.AdmissionSoundness
