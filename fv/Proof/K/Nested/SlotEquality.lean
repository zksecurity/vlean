import Proof.K.Expressions

/-! Address-based decoders only need to distinguish a slot from an
arbitrary second index when the first is backed by a slot record. -/
set_option autoImplicit false
namespace VLean.K.Nested
open Swirl Expressions

def SlotEquality (events : List Event) (d : Decoders) : Prop :=
  ∀ {i j kind : F} {tail : List F}, ((7, i :: kind :: tail), (1 : F)) ∈ events →
    d.slot i = d.slot j → i = j

theorem SlotEquality.of_injective {events : List Event} {d : Decoders}
    (slots : Function.Injective d.slot) : SlotEquality events d :=
  fun _ eq => slots eq

end VLean.K.Nested
