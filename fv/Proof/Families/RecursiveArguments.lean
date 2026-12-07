import Proof.Families.RecursiveFieldValue
import Proof.Families.Occurrence

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

/-- The nonrecursive argument domains of a recursive field remain free
of the family after stripping carried annotations and renumbering. -/
theorem OpensWith.clearBinderDomains {ann Γ raw t xs ds z} (op : Opens ann Γ raw 0 t xs ds z)
    {block : List Expr} (absent : ∀ a ∈ ds, Occurs a block false)
    (n : Names) (inj : Function.Injective n.constant) (w : World) :
    ∀ a ∈ binderDomains n w xs, a.nestOcc (memberNames n block) 0 0 = false := by
  generalize hs : 0 = shared at op
  induction op generalizing w with
  | nil => simp [binderDomains]
  | @pi t A X B body z d shared xs ds head strip cv typed fresh scope rawBody inst rest ih =>
    subst shared
    have no := occurrenceAtRoot n inj w.index (absent A List.mem_cons_self)
    have clear : (term n w.index X).nestOcc (memberNames n block) 0 0 = false := by
      apply (strip rfl).subexpression (fun e => (term n w.index e).nestOcc (memberNames n block) 0 0 = false)
      · intro f a h
        exact (Bool.or_eq_false_iff.mp h).1
      · intro f a h
        exact (Bool.or_eq_false_iff.mp h).2
      · exact no
    intro a ha
    rcases List.mem_cons.mp ha with rfl | mem
    · exact clear
    · exact ih (fun a ha => absent a (List.mem_cons_of_mem _ ha)) (w.bind d) rfl a mem

end VLean.Core.Families
