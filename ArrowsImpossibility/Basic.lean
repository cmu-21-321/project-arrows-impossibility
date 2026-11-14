/-!
Core definitions for Arrow's impossibility theorem.

Used to prove the finite-electorate version of Arrow's theorem using weak preference orderings.
-/

structure Preference (Alternative : Type) where
  weaklyPrefers : Alternative → Alternative → Prop
  refl : ∀ a, weaklyPrefers a a
  trans : ∀ {a b c}, weaklyPrefers a b → weaklyPrefers b c → weaklyPrefers a c
  total : ∀ a b, weaklyPrefers a b ∨ weaklyPrefers b a

namespace Preference

def StrictlyPrefers {Alternative : Type}
    (preference : Preference Alternative) (a b : Alternative) : Prop :=
  preference.weaklyPrefers a b ∧ ¬ preference.weaklyPrefers b a

end Preference


abbrev PreferenceProfile (Voter : Type) (Alternative : Type) :=
  Voter → Preference Alternative

abbrev SocialWelfareFunction (Voter : Type) (Alternative : Type) :=
  PreferenceProfile Voter Alternative → Preference Alternative


/--
Non-degeneracy assumption for Arrow's theorem: there are at least three distinct alternatives.
-/
def AtLeastThreeAlternatives (Alternative : Type) : Prop :=
  ∃ a b c : Alternative, a ≠ b ∧ a ≠ c ∧ b ≠ c


/-! ### Axioms for Social Welfare Functions -/

/-
  These are assumptions about the properties of any desirable collective decision-making process.

  The goal of Arrow's theorem is to show that no possible social welfare function exists
  which can satisfy all of these axioms simultaneously.
-/

/--
Unanimity (the strict Pareto condition):
-/
def Unanimity {Voter : Type} {Alternative : Type}
    (socialWelfare : SocialWelfareFunction Voter Alternative) : Prop :=
  ∀ profile a b,
    (∀ voter, (profile voter).StrictlyPrefers a b) →
      (socialWelfare profile).StrictlyPrefers a b

/--
Helper: two preference orderings agree on the pair `{a, b}`.
-/
def AgreeOnPair {Alternative : Type}
    (P Q : Preference Alternative) (a b : Alternative) : Prop :=
  (P.weaklyPrefers a b ↔ Q.weaklyPrefers a b) ∧
    (P.weaklyPrefers b a ↔ Q.weaklyPrefers b a)

/--
Independence of Irrelevant Alternatives (IIA):
-/
def IndependenceOfIrrelevantAlternatives {Voter : Type} {Alternative : Type}
    (socialWelfare : SocialWelfareFunction Voter Alternative) : Prop :=
  ∀ profile₁ profile₂ a b,
    (∀ voter, AgreeOnPair (profile₁ voter) (profile₂ voter) a b) →
      AgreeOnPair (socialWelfare profile₁) (socialWelfare profile₂) a b

/--
Helper: defines the idea of a voter being a "dictator".
-/
def IsDictator {Voter : Type} {Alternative : Type}
    (socialWelfare : SocialWelfareFunction Voter Alternative)
    (voter : Voter) : Prop :=
  ∀ profile a b,
    (profile voter).StrictlyPrefers a b → (socialWelfare profile).StrictlyPrefers a b

/--
Non-dictatorship: the negation of the existence of a dictator.
-/
def NonDictatorship {Voter : Type} {Alternative : Type}
    (socialWelfare : SocialWelfareFunction Voter Alternative) : Prop :=
  ¬ ∃ voter, IsDictator socialWelfare voter
