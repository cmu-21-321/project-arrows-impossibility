/-!
Core definitions for Arrow's impossibility theorem.

Used to prove the finite-electorate version of Arrow's theorem using weak preference orderings.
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


abbrev PreferenceProfile (Voter : Type) (Candidate : Type) :=
  Voter → Preference Candidate

abbrev SocialWelfareFunction (Voter : Type) (Candidate : Type) :=
  PreferenceProfile Voter Candidate → Preference Candidate


-- Assumption for Arrow's theorem: there are at least three distinct candidates.

def AtLeastThreeCandidates (Candidate : Type) : Prop :=
  ∃ a b c : Candidate, a ≠ b ∧ a ≠ c ∧ b ≠ c


/-! ### Axioms for Social Welfare Functions -/

/-
  These are assumptions about the properties of any desirable collective decision-making process.

  The goal of Arrow's theorem is to show that no possible social welfare function exists
  which can satisfy all of these axioms simultaneously.
-/

/--
Unanimity (the strict Pareto condition):
-/
def Unanimity {Voter : Type} {Candidate : Type}
    (socialWelfare : SocialWelfareFunction Voter Candidate) : Prop :=
  ∀ profile a b,
    (∀ voter, (profile voter).StrictlyPrefers a b) →
      (socialWelfare profile).StrictlyPrefers a b

/--
Helper: two preference orderings agree on the pair `{a, b}`.
-/
def AgreeOnPair {Candidate : Type}
    (P Q : Preference Candidate) (a b : Candidate) : Prop :=
  (P.weaklyPrefers a b ↔ Q.weaklyPrefers a b) ∧
    (P.weaklyPrefers b a ↔ Q.weaklyPrefers b a)

/--
Independence of irrelevant Alternatives (IIA):
-/
def IndependenceOfIrrelevantAlternatives {Voter : Type} {Candidate : Type}
    (socialWelfare : SocialWelfareFunction Voter Candidate) : Prop :=
  ∀ profile₁ profile₂ a b,
    (∀ voter, AgreeOnPair (profile₁ voter) (profile₂ voter) a b) →
      AgreeOnPair (socialWelfare profile₁) (socialWelfare profile₂) a b
