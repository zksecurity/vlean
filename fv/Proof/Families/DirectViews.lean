import Spec.Rules.Families.Direct

set_option autoImplicit false
namespace VLean.Core.Families

-- The grouping of the two direct certificates preserves the original
-- term premises. These equivalences are not used in the installation.
theorem directConstructorView {ann before ΓR b m l j c minor} :
    DirectConstructor ann before ΓR b m l j c minor ↔
      (∃ field, DirectField ann before b m c l field ∧
        minor = directMinor (.const c.index (universes b.numUniverses b.large.toNat)) j field ∧
        LamPrefix m.recursor.type c.rhs (m.ctors.length+1) (directMinorBody m.ctors.length j field)) ∧
      (∃ (prefixVars fields : List Expr) (openedRhs : Expr),
        prefixVars.length = m.ctors.length+1 ∧ fields.length = c.numFields ∧
        LocalsAfter (prefixVars ++ fields) 0 ∧ CloseLam Abs openedRhs (prefixVars ++ fields) c.rhs ∧
        let arity := b.numUniverses+b.large.toNat
        IndexedEquation ΓR arity prefixVars fields [] (.const m.recursor.index (universes arity 0))
          (apps (.const c.index (universes b.numUniverses b.large.toNat)) fields) c.rhs) := by
  constructor
  · intro h
    obtain ⟨pre,fields,rhs,⟨size,count,order,body,ck⟩⟩ := h.equation
    exact ⟨h.shape,pre,fields,rhs,size,count,order,body,ck⟩
  · rintro ⟨shape,pre,fields,rhs,size,count,order,body,ck⟩
    exact ⟨shape,pre,fields,rhs,⟨size,count,order,body,ck⟩⟩

theorem directMemberConstruction {roles ann before b m} :
    DirectMember roles ann before b m ↔
      b.members = [m] ∧ b.numParams = 0 ∧ m.numIndices = 0 ∧ b.recursive = false ∧ 0 < m.ctors.length ∧
      ∃ (l : Level) (minorTypes : List Expr), m.former.type = .sort l ∧
        ((Pos l ∧ b.large = true ∧ m.isK = false) ∨
          (Zero l ∧ b.large = (m.ctors.length == 1) ∧ m.isK = b.large)) ∧
        minorTypes.length = m.ctors.length ∧
        m.recursor.type = .pi (directMotive b m) (minorTypes.foldr Expr.pi (directResult b m)) ∧
        let ΓR := withTypes before b roles b.entries
        (∃ u, Check ΓR.1 ΓR.2 m.recursor.type (.sort u)) ∧
        ∀ j c minor, m.ctors[j]? = some c → minorTypes[j]? = some minor →
          DirectConstructor ann before ΓR b m l j c minor := by
  constructor
  · intro h
    obtain ⟨l,minors,sort,flag,⟨num,type,check⟩,ctors⟩ := h.shape
    exact ⟨h.single,h.noParams,h.noIndices,h.nonrecursive,h.nonempty,l,minors,sort,flag,num,type,check,ctors⟩
  · rintro ⟨single,np,ni,nonrecursive,inhab,l,minors,sort,flag,num,type,check,ctors⟩
    exact ⟨single,np,ni,nonrecursive,inhab,l,minors,sort,flag,⟨num,type,check⟩,ctors⟩

end VLean.Core.Families
