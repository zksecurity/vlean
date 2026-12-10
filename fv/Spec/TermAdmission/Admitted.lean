/- The nested arm is the planned replacement of the circuit's nested rule. The
circuit admits no block through the nested arm; the replacement is being
implemented. The Rust source pins trigger re-inspection of the mirrored
non-nested rules, not a mirror check for this rule. The nested claims say
nothing about circuit acceptance until the replacement is implemented.

A declaration history lists the newest step first. At any use, a reserved
name is available exactly through a preceding declaration of the matching
value. Rule order gives each type and body access to its predecessors. -/
import Spec.TermAdmission.Reserved
import Spec.TermAdmission.ReservedPointMatches
import Spec.Rules.Families.NestedPublicRelaxedCertificate

set_option autoImplicit false
namespace VLean.Core.Admission
open Families (Context Block FamilyStep)
open Families.Nested (SourceGroup PublicBlock)
open VLean.Core.Admission.QuotientPackage (memberName)

inductive Declaration where
  | point (d : Point)
  | quotient (d : QuotientEntry)
  | family (b : Block)
  | nested (p : PublicBlock)

def Declaration.constants : Declaration → List (Nat × ConLeche.Name)
  | .point d => [(d.index,d.name)]
  | .quotient d => [(d.index,memberName d.part)]
  | .family b => b.entries.map fun e => (e.constant.index,e.constant.name)
  | .nested p => p.constants.map fun c => (c.index,c.name)

def sourceGroups (prior : List Declaration) : List SourceGroup :=
  prior.filterMap fun d => match d with
    | .family b => some (SourceGroup.ofBlock b)
    | .nested p => some (SourceGroup.ofBlock p.original)
    | _ => none

/-- The nested blocks among the preceding declarations: the only witnesses an `autoParam` point may use. -/
def nestedBlocks (xs : List Declaration) : List PublicBlock :=
  xs.filterMap fun d => match d with
    | .nested p => some p
    | _ => none

def canonical : List Declaration → Reserved.History
  | [] => fun _ => none
  | d :: prior =>
    let h := canonical prior
    let matched := match d with
      | .point p => Reserved.pointMatchesWithAutoParam (nestedBlocks prior) h p
      | .quotient _ => true
      | .family b => Reserved.blockMatches h b
      | .nested _ => false
    fun i => match d.constants.lookup i with
      | some n => if matched then some n else none
      | none => h i

def NewNames (prior : List Declaration) (d : Declaration) : Prop :=
  ∀ c ∈ d.constants, ∀ prev ∈ prior, ∀ old ∈ prev.constants, c.2 ≠ old.2

inductive Admits : List Declaration → Context → Prop
  | empty : Admits [] empty
  | point {prior before after d} (previous : Admits prior before)
      (names : NewNames prior (.point d))
      (step : PointStep (fun p => p.name ∈ Reserved.protectedNames →
        Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) p = true) before d after) :
      Admits (.point d :: prior) after
  | quotient {prior before after d} (previous : Admits prior before)
      (names : NewNames prior (.quotient d)) (step : QuotientStep (canonical prior) before d after) :
      Admits (.quotient d :: prior) after
  | family {prior before after b} (previous : Admits prior before)
      (fresh : ∀ e ∈ b.entries, Fresh before e.constant.index)
      (names : NewNames prior (.family b))
      (authentic : ∀ e ∈ b.entries, e.constant.name ∈ Reserved.protectedNames →
        Reserved.blockMatches (canonical prior) b = true)
      (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) before b after) :
      Admits (.family b :: prior) after
  | nested {prior before after p}
      {src : Families.Nested.PublicCheck.Sources before (sourceGroups prior)}
      {w : Families.Nested.PublicCheck.RelaxedWitness}
      (previous : Admits prior before)
      (names : NewNames prior (.nested p))
      -- crates/vlean-circuit/src/store.rs:507–527: a reserved declared name
      -- must carry its pinned address; a nested member cannot claim that pin.
      (unprotected : ∀ c ∈ p.constants, c.name ∉ Reserved.protectedNames)
      (step : Families.Nested.PublicCheck.RelaxedCertificate
        (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior))
        (sourceGroups prior) before p src w after) :
      Admits (.nested p :: prior) after

/-- A history of declarations reaching Γ. Keeping the history lets a realizer
refer to the prefix before each of its axioms, including opaque predecessors. -/
structure Admitted (Γ : Context) where
  declarations : List Declaration
  reaches : Admits declarations Γ

end VLean.Core.Admission
