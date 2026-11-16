module

/-!
Core definitions for Arrow's impossibility theorem.

Used to prove the finite-electorate version of Arrow's theorem using weak preference orderings.

The model is deliberately ordinal: a preference records only comparisons, not
utilities or the strength of preferences. The types `Voter` and `Alternative` are left abstract,
so that the theorem can be applied to any chosen definitions of voters and alternatives.
-/

@[expose] public section

universe u v

/--
A weak preference relation on alternatives.

Completeness (total) also permits indifference: for two alternatives, both directions
may hold at once. The three fields are the defining laws of a complete preorder.
-/
structure Preference (Alternative : Type u) where
  weaklyPrefers : Alternative → Alternative → Prop
  refl : ∀ a, weaklyPrefers a a
  trans : ∀ {a b c}, weaklyPrefers a b → weaklyPrefers b c → weaklyPrefers a c
  total : ∀ a b, weaklyPrefers a b ∨ weaklyPrefers b a

/--
Two preferences are equal when they have the same weak comparisons on every
ordered pair. The preorder proofs are propositions, so proof irrelevance
completes the extensionality argument.
-/
@[ext]
theorem Preference.ext {Alternative : Type u} {P Q : Preference Alternative}
    (h : ∀ a b, P.weaklyPrefers a b ↔ Q.weaklyPrefers a b) : P = Q := by
  cases P with
  | mk h_weakP _ _ _ =>
    cases Q with
    | mk h_weakQ _ _ _ =>
      have hPQ : h_weakP = h_weakQ :=
        funext fun a ↦ funext fun b ↦ propext (h a b)
      subst h_weakQ
      rfl

namespace Preference

section

variable {Alternative : Type u}

local notation "Pref" => Preference Alternative

/--
Strict preference means weak preference in one direction, but not the other.
This derives strict comparison from the weak relation without adding a second relation.
-/
def StrictlyPrefers (pref : Pref) (a b : Alternative) : Prop :=
  pref.weaklyPrefers a b ∧ ¬ pref.weaklyPrefers b a

/--
The reverse of a preference relation swaps the direction of weak preference.
-/
def reverse (pref : Pref) : Pref where
  weaklyPrefers a b := pref.weaklyPrefers b a
  refl a := pref.refl a
  trans := by
    intro a b c hab hbc
    exact pref.trans hbc hab
  total a b := pref.total b a

/--
The reverse of a preference relation swaps the direction of strict preference.
-/
@[simp]
theorem reverse_strictlyPrefers_iff (pref : Pref) (a b : Alternative) :
    pref.reverse.StrictlyPrefers a b ↔ pref.StrictlyPrefers b a :=
  Iff.rfl

/--
Represents a preference ordering using natural-number ranks; higher ranks correspond
to alternatives which are preferred more.

Used to construct preference orderings in a simple way for a finite collection of
alternatives, for use in proofs and examples.
-/
def ofRank (rank : Alternative → Nat) : Pref where
  weaklyPrefers a b := rank b ≤ rank a
  refl _ := Nat.le_refl _
  trans := by
    intro a b c hab hbc
    exact Nat.le_trans hbc hab
  total a b := Nat.le_total (rank b) (rank a)

/--
This is a helper theorem for `ofRank` which relates weak preference under
`ofRank` to a non-strict inequality of ranks.
-/
@[simp]
theorem ofRank_weaklyPrefers_iff (rank : Alternative → Nat) (a b : Alternative) :
    (ofRank rank).weaklyPrefers a b ↔ rank b ≤ rank a :=
  Iff.rfl

/--
This is a helper theorem for `ofRank` which relates strict preference under
`ofRank` to a strict inequality of ranks.
-/
@[simp]
theorem ofRank_strictlyPrefers_iff (rank : Alternative → Nat) (a b : Alternative) :
    (ofRank rank).StrictlyPrefers a b ↔ rank b < rank a := by
  constructor
  · intro h
    exact Nat.gt_of_not_le h.2
  · intro h
    exact ⟨Nat.le_of_lt h, Nat.not_le_of_lt h⟩

/--
Strict preference is irreflexive: no alternative can be strictly preferred to itself.
-/
theorem strictlyPrefers_irrefl (pref : Pref) (a : Alternative) :
    ¬ pref.StrictlyPrefers a a := by
  intro haa
  exact haa.2 haa.1

/--
Strict preference is asymmetric: if alternative `a` is strictly preferred to `b`,
then `b` cannot be strictly preferred to `a`.
-/
theorem strictlyPrefers_asymm (pref : Pref) {a b : Alternative}
    (hab : pref.StrictlyPrefers a b) :
    ¬ pref.StrictlyPrefers b a := by
  intro hba
  exact hab.2 hba.1

/--
Strict preference is transitive: if alternative `a` is strictly preferred to `b`,
and `b` is strictly preferred to `c`, then `a` is strictly preferred to `c`.
-/
theorem strictlyPrefers_trans (pref : Pref) {a b c : Alternative}
    (hab : pref.StrictlyPrefers a b)
    (hbc : pref.StrictlyPrefers b c) :
    pref.StrictlyPrefers a c := by
  constructor
  · exact pref.trans hab.1 hbc.1
  · intro hca
    apply hab.2
    exact pref.trans hbc.1 hca

/--
Composing weak preference on the first pair with strict preference on the
second pair gives a strict preference across both pairs.
-/
theorem strictlyPrefers_trans_weak_left (pref : Pref) {a b c : Alternative}
    (hab : pref.weaklyPrefers a b)
    (hbc : pref.StrictlyPrefers b c) :
    pref.StrictlyPrefers a c := by
  constructor
  · exact pref.trans hab hbc.1
  · intro hca
    apply hbc.2
    exact pref.trans hca hab

/--
Composing strict preference on the first pair with weak preference on the
second pair gives a strict preference across both pairs.
-/
theorem strictlyPrefers_trans_weak_right (pref : Pref) {a b c : Alternative}
    (hab : pref.StrictlyPrefers a b)
    (hbc : pref.weaklyPrefers b c) :
    pref.StrictlyPrefers a c := by
  constructor
  · exact pref.trans hab.1 hbc
  · intro hca
    apply hab.2
    exact pref.trans hbc hca

end

end Preference

section

variable {Voter : Type v} {Alternative : Type u}

/--
A preference profile is a mapping from voters to their individual preferences over alternatives.

By default, this is a total function, so every voter must have a preference. This represents
the assumption that every voter has a complete preference ordering over the alternatives,
or unrestricted domain, which is stated as an assumption in the theorem statement.
-/
abbrev PreferenceProfile (Voter : Type v) (Alternative : Type u) :=
  Voter → Preference Alternative

/--
A social welfare function takes a preference profile and produces a single preference ordering
over the alternatives, representing the collective preference of society. This is the
object of study in Arrow's theorem.
-/
abbrev SocialWelfareFunction (Voter : Type v) (Alternative : Type u) :=
  PreferenceProfile Voter Alternative → Preference Alternative

local notation "Pref" => Preference Alternative
local notation "Profile" => PreferenceProfile Voter Alternative
local notation "SWFunction" => SocialWelfareFunction Voter Alternative

/--
Non-degeneracy assumption for Arrow's theorem: there are at least three distinct alternatives.
-/
def AtLeastThreeAlternatives (Alternative : Type u) : Prop :=
  ∃ a b c : Alternative, a ≠ b ∧ a ≠ c ∧ b ≠ c


/-! ### Axioms for Social Welfare Functions -/

/-
  These are assumptions about the properties of any desirable collective decision-making process.

  The goal of Arrow's theorem is to show that no possible social welfare function exists
  which can satisfy all of these axioms simultaneously.

  The axioms stated here are:
  - Unanimity (the strict Pareto condition)
  - Independence of Irrelevant Alternatives (IIA)
  - Non-dictatorship
-/

/--
Unanimity (the strict Pareto condition) Axiom: for any profile, if every voter strictly
prefers alternative `a` to alternative `b`, then society also strictly prefers `a` to `b`.
-/
def Unanimity (socialWelfare : SWFunction) : Prop :=
  ∀ (profile : Profile) (a b : Alternative),
    (∀ (voter : Voter), (profile voter).StrictlyPrefers a b) →
      (socialWelfare profile).StrictlyPrefers a b

/--
Two preference orderings `pref₁` and `pref₂` agree on a pair of alternatives `a` and `b`
if they have the same weak preference relation between `a` and `b` in both directions.

Used to define the Independence of Irrelevant Alternatives (IIA) axiom.
-/
def AgreeOnPair (pref₁ pref₂ : Pref) (a b : Alternative) : Prop :=
  (pref₁.weaklyPrefers a b ↔ pref₂.weaklyPrefers a b) ∧
    (pref₁.weaklyPrefers b a ↔ pref₂.weaklyPrefers b a)

/--
Independence of Irrelevant Alternatives (IIA) Axiom: for any two profiles `profile₁`
and `profile₂`, if every voter agrees on the relative ranking of two alternatives
`a` and `b`, then society also agrees on the relative ranking of `a` and `b`.
-/
def IndependenceOfIrrelevantAlternatives (socialWelfare : SWFunction) : Prop :=
  ∀ (profile₁ profile₂ : Profile) (a b : Alternative),
    (∀ (voter : Voter), AgreeOnPair (profile₁ voter) (profile₂ voter) a b) →
      AgreeOnPair (socialWelfare profile₁) (socialWelfare profile₂) a b

/--
A voter is a dictator if whenever they strictly prefer one alternative to
another, society has that same strict preference at every profile.

Used to define the Non-dictatorship axiom, which states that no voter is a dictator.
-/
def IsDictator (socialWelfare : SWFunction) (voter : Voter) : Prop :=
  ∀ (profile : Profile) (a b : Alternative),
    (profile voter).StrictlyPrefers a b →
      (socialWelfare profile).StrictlyPrefers a b

/--
Non-dictatorship Axiom: There does not exist a voter who is a dictator
for the social welfare function.
-/
def NonDictatorship (socialWelfare : SWFunction) : Prop :=
  ¬ ∃ (voter : Voter), IsDictator socialWelfare voter

end
