module

public import ArrowsImpossibility.Basic

/-!
Definitions for decisive coalitions, an object used in the finite-electorate
proof of Arrow's theorem.
-/

@[expose] public section

universe u v

section

variable {Voter : Type v} {Alternative : Type u}

local notation "Profile" => PreferenceProfile Voter Alternative
local notation "SWFunction" => SocialWelfareFunction Voter Alternative

/--
A coalition is defined as a predicate on voters, representing a subset of voters
that share certain preferences. The predicate is a membership function that
returns true for voters in the coalition and false for those outside it.
-/
abbrev Coalition (Voter : Type v) := Voter → Prop

/--
The coalition containing the entire electorate (all voters are members).
-/
def allVotersCoalition : Coalition Voter := fun _ ↦ True

/--
The coalition consisting only of a single member: a particular `voter`.
-/
def singletonCoalition (voter : Voter) : Coalition Voter :=
  fun member ↦ member = voter

/--
A coalition is decisive over the ordered pair `(a, b)` if society strictly prefers
`a` to `b` whenever all members of the coalition strictly prefer `a` to `b`.
-/
def IsDecisiveOver (socialWelfare : SWFunction) (coalition : Coalition Voter)
    (a b : Alternative) : Prop :=
  ∀ (profile : Profile),
    (∀ (voter : Voter), coalition voter →
      (profile voter).StrictlyPrefers a b) →
    (socialWelfare profile).StrictlyPrefers a b

/--
A coalition is weakly decisive over the ordered pair `(a, b)` if society
strictly prefers `a` to `b` whenever all coalition members strictly prefer
`a` to `b` and all non-coalition members strictly prefer `b` to `a`.
-/
def IsWeaklyDecisiveOver (socialWelfare : SWFunction) (coalition : Coalition Voter)
    (a b : Alternative) : Prop :=
  ∀ (profile : Profile),
    (∀ (voter : Voter), coalition voter →
      (profile voter).StrictlyPrefers a b) →
    (∀ (voter : Voter), ¬ coalition voter →
      (profile voter).StrictlyPrefers b a) →
    (socialWelfare profile).StrictlyPrefers a b

/--
A coalition is decisive iff it is decisive over every ordered pair of distinct
alternatives.
-/
def IsDecisive (socialWelfare : SWFunction) (coalition : Coalition Voter) : Prop :=
  ∀ (a b : Alternative), a ≠ b → IsDecisiveOver socialWelfare coalition a b

/--
A coalition is weakly decisive iff it is weakly decisive over every ordered pair
of distinct alternatives.
-/
def IsWeaklyDecisive (socialWelfare : SWFunction) (coalition : Coalition Voter) : Prop :=
  ∀ (a b : Alternative), a ≠ b → IsWeaklyDecisiveOver socialWelfare coalition a b

def reverseProfile (profile : Profile) : Profile :=
  fun voter => (profile voter).reverse

theorem reverseProfile_reverse (profile : Profile) :
    reverseProfile (reverseProfile profile) = profile := by
  funext voter
  apply Preference.ext
  intro a b
  rfl

def reverseSocialWelfare (socialWelfare : SWFunction) : SWFunction :=
  fun profile => (socialWelfare (reverseProfile profile)).reverse

/--
A voter is a dictator exactly when their singleton coalition is decisive
for every ordered pair.
-/
theorem isDictator_iff_singletonCoalition_isDecisive
    (socialWelfare : SWFunction) (voter : Voter) :
    IsDictator socialWelfare voter ↔
      IsDecisive socialWelfare (singletonCoalition voter) := by
  constructor
  · intro h_dictator a b _ profile h_members
    apply h_dictator profile a b
    exact h_members voter rfl
  · intro h_decisive profile a b h_voter
    by_cases h_ab : a = b
    · subst b
      exfalso
      exact (profile voter).strictlyPrefers_irrefl a h_voter
    · apply h_decisive a b h_ab profile
      intro member h_member
      change member = voter at h_member
      subst member
      exact h_voter

/--
Unanimity makes the full electorate decisive, without any restriction on
non-members' preferences.
-/
theorem all_voters_decisive_of_unanimity
    (socialWelfare : SWFunction)
    (h_unanimity : Unanimity socialWelfare)
    : IsDecisive socialWelfare allVotersCoalition := by
  intro a b _ profile h_members
  apply h_unanimity profile a b
  intro voter
  exact h_members voter trivial

/--
Unanimity makes the full electorate weakly decisive; in this case the non-member
condition is vacuous because the coalition contains every voter.
-/
theorem all_voters_weaklyDecisive_of_unanimity
    (socialWelfare : SWFunction)
    (h_unanimity : Unanimity socialWelfare)
    : IsWeaklyDecisive socialWelfare allVotersCoalition := by
  intro a b _ profile h_members _
  apply h_unanimity profile a b
  intro voter
  exact h_members voter trivial

end
