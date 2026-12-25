import Proof.K.Judgment.LiteralTyping.Reads
import Proof.K.AxiomSets.Union
import Proof.CoreLocality.Slices

/-! A judgment may observe an implicit primitive address if the row
reads a declaration with the empty axiom set before the current cut.
The explicit successor in the packing rule belongs to the family of its
implicit zero. Slots other than these pins keep their original meaning. -/

set_option autoImplicit false
namespace VLean.K.Judgment
open Swirl Core Core.Families Expressions
open ExportCore (paramDigest)
open CoreSoundness.Locality (pinSource)

abbrev masked (Γ : Context) (allow : Nat → Bool) : Context := (pinSource Γ.1 allow, Γ.2)

def Enabled (params : Array F) (events : List Event) (d : Decoders)
    (allow : Nat → Bool) (start : Nat) : Prop :=
  ∀ {i}, ((28, i :: paramDigest params start), (1 : F)) ∈ events → allow (d.slot i) = true

structure Eligible (params : Array F) (events : List Event) (d : Decoders)
    (allow : Nat → Bool) (limit : Nat) : Prop where
  paid : ∀ {i kind u ty v hv ax last tail rank len flag start},
    ((7, i :: kind :: u :: ty :: v :: hv :: ax :: last :: tail), (1 : F)) ∈ events →
    ((28, i :: paramDigest params start), (1 : F)) ∈ events →
    ((24, [i,u,ty,rank]), (1 : F)) ∈ events → rank.val < limit →
    AxiomSets.Reads events ax len flag (paramDigest params 352) →
    Enabled params events d allow start
  successor : ∀ {i}, ((28, i :: paramDigest params 560), (1 : F)) ∈ events →
    allow (d.slot i) = true → Enabled params events d allow 592

variable {params : Array F} {events : List Event} {d : Decoders} {allow : Nat → Bool}
  {limit n start : Nat} {s : Environment}

theorem Eligible.mono (h : Eligible params events d allow limit) (le : n ≤ limit) :
    Eligible params events d allow n where
  paid slot address type earlier := h.paid slot address type (earlier.trans_le le)
  successor := h.successor

theorem Eligible.all (params : Array F) (events : List Event) (d : Decoders) (limit : Nat) :
    Eligible params events d (fun _ => true) limit where
  paid _ _ _ _ _ := fun _ => rfl
  successor _ _ := fun _ => rfl

theorem LiteralTyping.ReadsPin.masked {P Q : Nat → Prop}
    (read : LiteralTyping.ReadsPin params d events s start P)
    (enabled : Enabled params events d allow start)
    (observe : ∀ i, allow i = true → P i → Q i) :
    LiteralTyping.ReadsPin params d events (pinSource s allow) start Q where
  read address declared := observe _ (enabled address) (read.read address declared)

end VLean.K.Judgment
