module

public import ArrowsImpossibility.Basic

/-!
Definitions for decisive coalitions, an object used in the
finite-electorate proof of Arrow's theorem.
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
A coalition is decisive for `a` over `b` if society strictly prefers `a` to
`b` whenever all coalition members strictly prefer `a` to `b` while all
non-coalition members strictly prefer `b` to `a`.
-/
def IsDecisive (socialWelfare : SWFunction) (coalition : Coalition Voter)
    (a b : Alternative) : Prop :=
  ∀ (profile : Profile),
    (∀ (voter : Voter), coalition voter →
      (profile voter).StrictlyPrefers a b) →
    (∀ (voter : Voter), ¬ coalition voter →
      (profile voter).StrictlyPrefers b a) →
    (socialWelfare profile).StrictlyPrefers a b

end
