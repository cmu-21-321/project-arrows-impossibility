/-!
Core definitions for Arrow's impossibility theorem.
-/

structure Preference (Candidate : Type) where
  weaklyPrefers : Candidate → Candidate → Prop
  refl : ∀ a, weaklyPrefers a a
  trans : ∀ {a b c}, weaklyPrefers a b → weaklyPrefers b c → weaklyPrefers a c
  total : ∀ a b, weaklyPrefers a b ∨ weaklyPrefers b a

namespace Preference

def StrictlyPrefers {Candidate : Type}
    (preference : Preference Candidate) (a b : Candidate) : Prop :=
  preference.weaklyPrefers a b ∧ ¬ preference.weaklyPrefers b a

end Preference
