module

public import ArrowsImpossibility.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin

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

private lemma agreeOnPair_of_strictlyPrefers
    {P Q : Preference Alternative} {a b : Alternative}
    (hP : P.StrictlyPrefers a b) (hQ : Q.StrictlyPrefers a b) :
    AgreeOnPair P Q a b := by
  exact ⟨⟨fun _ ↦ hQ.1, fun _ ↦ hP.1⟩, ⟨fun h ↦ (hP.2 h).elim, fun h ↦ (hQ.2 h).elim⟩⟩

private def reverseProfile (profile : Profile) : Profile :=
  fun voter ↦ (profile voter).reverse

private lemma reverseProfile_reverse (profile : Profile) :
    reverseProfile (reverseProfile profile) = profile := by
  exact funext fun _ ↦ Preference.ext fun _ _ ↦ Iff.rfl

private def reverseSocialWelfare (socialWelfare : SWFunction) : SWFunction :=
  fun profile ↦ (socialWelfare (reverseProfile profile)).reverse

private lemma reverseSocialWelfare_unanimity
    (socialWelfare : SWFunction)
    (h_unanimity : Unanimity socialWelfare) :
    Unanimity (reverseSocialWelfare socialWelfare) := by
  intro profile a b h_profile
  exact h_unanimity (reverseProfile profile) b a h_profile

private lemma reverseSocialWelfare_iia
    (socialWelfare : SWFunction)
    (h_iia : IndependenceOfIrrelevantAlternatives socialWelfare) :
    IndependenceOfIrrelevantAlternatives (reverseSocialWelfare socialWelfare) := by
  intro profile₁ profile₂ a b h_profiles_agree
  exact h_iia (reverseProfile profile₁) (reverseProfile profile₂) b a h_profiles_agree

private lemma reverseSocialWelfare_decisiveOver
    (socialWelfare : SWFunction) (coalition : Coalition Voter)
    {a b : Alternative}
    (h_decisive : IsDecisiveOver socialWelfare coalition a b) :
    IsDecisiveOver (reverseSocialWelfare socialWelfare) coalition b a := by
  intro profile h_members
  exact h_decisive (reverseProfile profile) h_members

/-! ### Field expansion -/

private theorem AgreeOnPair.strictlyPrefers_of_right
    {P Q : Preference Alternative} {a b : Alternative}
    (h : AgreeOnPair P Q a b) (hQ : Q.StrictlyPrefers a b) :
    P.StrictlyPrefers a b :=
  ⟨h.1.mpr hQ.1, fun hba ↦ hQ.2 (h.2.mp hba)⟩

/--
Upgrade weak decisiveness over `(a, b)` to decisiveness over `(a, c)`.
In the witness profile, coalition members rank `a > b > c` and everyone else
puts `b` above both `a` and `c`. Every voter retains their comparison of
`a` and `c`, including ties.
-/
lemma decisiveOver_of_weaklyDecisiveOver_of_unanimity_iia
    (socialWelfare : SWFunction) (coalition : Coalition Voter)
    (h_unanimity : Unanimity socialWelfare)
    (h_iia : IndependenceOfIrrelevantAlternatives socialWelfare)
    {a b c : Alternative}
    (h_ab : a ≠ b) (h_ac : a ≠ c) (h_bc : b ≠ c)
    (h_weaklyDecisive : IsWeaklyDecisiveOver socialWelfare coalition a b) :
    IsDecisiveOver socialWelfare coalition a c := by
  classical
  intro profile h_members
  let memberRank (x : Alternative) : Nat := if x = a then 2 else if x = b then 1 else 0
  let outsiderRank (voter : Voter) (x : Alternative) : Nat :=
    if x = b then 2
    else if (x = a ∧ (profile voter).weaklyPrefers a c) ∨
        (x = c ∧ (profile voter).weaklyPrefers c a) then 1
    else 0
  let adjusted (voter : Voter) : Preference Alternative :=
    if coalition voter then Preference.ofRank memberRank
    else Preference.ofRank (outsiderRank voter)
  have h_agree (voter : Voter) : AgreeOnPair (profile voter) (adjusted voter) a c := by
    by_cases hm : coalition voter
    · exact agreeOnPair_of_strictlyPrefers (h_members voter hm) (by
        simp [adjusted, hm, memberRank, h_ac.symm, h_bc.symm])
    · have ht := (profile voter).total a c
      by_cases hac : (profile voter).weaklyPrefers a c <;>
        by_cases hca : (profile voter).weaklyPrefers c a <;>
        simp_all [AgreeOnPair, adjusted, outsiderRank, h_ac.symm, h_bc.symm]
  have h_ab' : (socialWelfare adjusted).StrictlyPrefers a b := by
    apply h_weaklyDecisive
    · intro voter hm
      simp [adjusted, hm, memberRank, h_ab.symm]
    · intro voter hm
      by_cases hac : (profile voter).weaklyPrefers a c <;>
        simp [adjusted, hm, outsiderRank, h_ab, h_ac, hac]
  have h_bc' : (socialWelfare adjusted).StrictlyPrefers b c := by
    apply h_unanimity
    intro voter
    by_cases hm : coalition voter
    · simp [adjusted, hm, memberRank, h_ab.symm, h_ac.symm, h_bc.symm]
    · by_cases hca : (profile voter).weaklyPrefers c a <;>
        simp [adjusted, hm, outsiderRank, h_ac.symm, h_bc.symm, hca]
  exact (h_iia profile adjusted a c h_agree).strictlyPrefers_of_right
    ((socialWelfare adjusted).strictlyPrefers_trans h_ab' h_bc')

/-- Decisiveness transfers from `(a, b)` to `(a, c)` for a third alternative `c`. -/
lemma decisiveOver_secondAlternative_of_unanimity_iia
    (socialWelfare : SWFunction) (coalition : Coalition Voter)
    (h_unanimity : Unanimity socialWelfare)
    (h_iia : IndependenceOfIrrelevantAlternatives socialWelfare)
    {a b c : Alternative}
    (h_ab : a ≠ b) (h_ac : a ≠ c) (h_bc : b ≠ c)
    (h_decisive : IsDecisiveOver socialWelfare coalition a b) :
    IsDecisiveOver socialWelfare coalition a c := by
  exact decisiveOver_of_weaklyDecisiveOver_of_unanimity_iia
    socialWelfare coalition h_unanimity h_iia h_ab h_ac h_bc
    (fun profile h_members _ ↦ h_decisive profile h_members)

/-- Reverse preferences to transfer decisiveness from `(a, b)` to `(c, b)`. -/
lemma decisiveOver_thirdAlternative_of_unanimity_iia
    (socialWelfare : SWFunction) (coalition : Coalition Voter)
    (h_unanimity : Unanimity socialWelfare)
    (h_iia : IndependenceOfIrrelevantAlternatives socialWelfare)
    {a b c : Alternative}
    (h_ab : a ≠ b) (h_ac : a ≠ c) (h_bc : b ≠ c)
    (h_decisive : IsDecisiveOver socialWelfare coalition a b) :
    IsDecisiveOver socialWelfare coalition c b := by
  have h_reversed := decisiveOver_secondAlternative_of_unanimity_iia
    (reverseSocialWelfare socialWelfare) coalition
    (reverseSocialWelfare_unanimity socialWelfare h_unanimity)
    (reverseSocialWelfare_iia socialWelfare h_iia)
    h_ab.symm h_bc h_ac (reverseSocialWelfare_decisiveOver socialWelfare coalition h_decisive)
  have h_transferred := reverseSocialWelfare_decisiveOver
    (reverseSocialWelfare socialWelfare) coalition h_reversed
  intro profile h_members
  simpa [reverseSocialWelfare, reverseProfile_reverse] using h_transferred profile h_members

/--
Field Expansion: if a coalition is decisive over one ordered pair of distinct
alternatives, then it is decisive over every ordered pair of distinct alternatives.

Uses the two decisiveness transfer theorems:
- `decisiveOver_thirdAlternative_of_unanimity_iia`
- `decisiveOver_secondAlternative_of_unanimity_iia`
-/
theorem fieldExpansion
    (socialWelfare : SWFunction) (coalition : Coalition Voter)
    (h_unanimity : Unanimity socialWelfare)
    (h_iia : IndependenceOfIrrelevantAlternatives socialWelfare)
    {a b c : Alternative}
    (h_ab : a ≠ b) (h_ac : a ≠ c) (h_bc : b ≠ c)
    (h_decisive : IsDecisiveOver socialWelfare coalition a b) :
    IsDecisive socialWelfare coalition := by
  have firstTransfer
      {x y z : Alternative}
      (h_xy : x ≠ y) (h_xz : x ≠ z) (h_yz : y ≠ z)
      (h_pair : IsDecisiveOver socialWelfare coalition x y) :
      IsDecisiveOver socialWelfare coalition z y :=
    decisiveOver_thirdAlternative_of_unanimity_iia
      socialWelfare coalition h_unanimity h_iia h_xy h_xz h_yz h_pair
  have secondTransfer {x y z : Alternative} (h_xy : x ≠ y) (h_xz : x ≠ z)
      (h_pair : IsDecisiveOver socialWelfare coalition x y) :
      IsDecisiveOver socialWelfare coalition x z := by
    by_cases h_yz : y = z
    · subst z
      exact h_pair
    · exact decisiveOver_secondAlternative_of_unanimity_iia
        socialWelfare coalition h_unanimity h_iia h_xy h_xz h_yz h_pair
  intro x y h_xy
  by_cases h_xb : x = b
  · subst x
    -- Use the third alternative to obtain decisiveness over the reversed pair.
    have h_cb := firstTransfer h_ab h_ac h_bc h_decisive
    have h_ca := secondTransfer h_bc.symm h_ac.symm h_cb
    exact secondTransfer h_ab.symm h_xy (firstTransfer h_ac.symm h_bc.symm h_ab h_ca)
  · by_cases h_xa : x = a
    · subst x
      exact secondTransfer h_ab h_xy h_decisive
    · exact secondTransfer h_xb h_xy
        (firstTransfer h_ab (Ne.symm h_xa) (Ne.symm h_xb) h_decisive)

/--
Field Expansion (weakly decisive): if a coalition is weakly decisive over
one ordered pair of distinct alternatives, then it is decisive over every
ordered pair of distinct alternatives.

Uses the helper lemma `decisiveOver_of_weaklyDecisiveOver_of_unanimity_iia`
to upgrade from weak to strong decisiveness over a pair involving a third
alternative, then uses `fieldExpansion` to upgrade to full decisiveness.
-/
lemma fieldExpansion_of_weaklyDecisive
    (socialWelfare : SWFunction) (coalition : Coalition Voter)
    (h_unanimity : Unanimity socialWelfare)
    (h_iia : IndependenceOfIrrelevantAlternatives socialWelfare)
    {a b c : Alternative}
    (h_ab : a ≠ b) (h_ac : a ≠ c) (h_bc : b ≠ c)
    (h_weaklyDecisive : IsWeaklyDecisiveOver socialWelfare coalition a b) :
    IsDecisive socialWelfare coalition := by
  have h_decisive_ac :=
    decisiveOver_of_weaklyDecisiveOver_of_unanimity_iia
      socialWelfare coalition h_unanimity h_iia h_ab h_ac h_bc h_weaklyDecisive
  exact fieldExpansion socialWelfare coalition h_unanimity h_iia
    (a := a) (b := c) (c := b) h_ac h_ab h_bc.symm h_decisive_ac

/-! ### Group contraction -/

-- Transfer the social ranking of a polarized profile to every profile with that split.
private theorem weaklyDecisiveOver_of_polarizedProfile
    {socialWelfare : SWFunction} (h_iia : IndependenceOfIrrelevantAlternatives socialWelfare)
    {coalition : Coalition Voter} {profile : Profile} {a b : Alternative}
    (h_for : ∀ voter, coalition voter → (profile voter).StrictlyPrefers a b)
    (h_against : ∀ voter, ¬ coalition voter → (profile voter).StrictlyPrefers b a)
    (h_social : (socialWelfare profile).StrictlyPrefers a b) :
    IsWeaklyDecisiveOver socialWelfare coalition a b := by
  classical
  intro other h_members h_nonmembers
  apply (h_iia other profile a b ?_).strictlyPrefers_of_right h_social
  intro voter
  by_cases hm : coalition voter
  · exact agreeOnPair_of_strictlyPrefers (h_members voter hm) (h_for voter hm)
  · have h := agreeOnPair_of_strictlyPrefers (h_nonmembers voter hm) (h_against voter hm)
    exact ⟨h.2, h.1⟩

/--
Group Contraction (weakly decisive): if a coalition is decisive over an ordered
pair of alternatives `(a, b)`, and the coalition is partitioned into two disjoint
parts, then at least one of the two parts is weakly decisive over one of the
ordered pairs `(a, c)` or `(c, b)` for any third alternative `c`.

The proof constructs a three-alternative profile in which all members of the
coalition strictly prefer `a` to `b`, all members of the first part strictly
prefer `a` to `c`, and all members of the second part strictly prefer `c` to `b`.
The coalition's decisiveness yields society's strict preference for `a` over `b`.
If society strictly prefers `a` to `c`, independence of irrelevant alternatives
transfers that comparison to profiles witnessing weak decisiveness of the first
part. Otherwise, completeness gives a weak preference for `c` over `a`, and
transitivity yields a strict preference for `c` over `b`; independence of
irrelevant alternatives then gives weak decisiveness of the second part.
-/
lemma groupContraction_weaklyDecisive
    (socialWelfare : SWFunction) (coalition firstPart secondPart : Coalition Voter)
    (h_iia : IndependenceOfIrrelevantAlternatives socialWelfare)
    {a b c : Alternative}
    (h_ab : a ≠ b) (h_ac : a ≠ c) (h_bc : b ≠ c)
    (h_decisive : IsDecisiveOver socialWelfare coalition a b)
    (h_partition : ∀ voter, coalition voter ↔ firstPart voter ∨ secondPart voter)
    (h_disjoint : ∀ voter, ¬ (firstPart voter ∧ secondPart voter)) :
    IsWeaklyDecisiveOver socialWelfare firstPart a c ∨
      IsWeaklyDecisiveOver socialWelfare secondPart c b := by
  classical
  -- The rankings are a > b > c, c > a > b, and b > c > a, respectively.
  let firstRank (x : Alternative) : Nat := if x = a then 2 else if x = b then 1 else 0
  let secondRank (x : Alternative) : Nat := if x = c then 2 else if x = a then 1 else 0
  let outsideRank (x : Alternative) : Nat := if x = b then 2 else if x = c then 1 else 0
  let profile : Profile := fun voter ↦
    if firstPart voter then Preference.ofRank firstRank
    else if secondPart voter then Preference.ofRank secondRank
    else Preference.ofRank outsideRank
  have notFirst (voter) (hs : secondPart voter) : ¬ firstPart voter :=
    fun hf ↦ h_disjoint voter ⟨hf, hs⟩
  have h_social_ab : (socialWelfare profile).StrictlyPrefers a b := by
    apply h_decisive
    intro voter hm
    rcases (h_partition voter).mp hm with hf | hs
    · simp [profile, hf, firstRank, h_ab.symm]
    · simp [profile, notFirst voter hs, hs, secondRank, h_ac, h_bc, h_ab.symm]
  by_cases h_social_ac : (socialWelfare profile).StrictlyPrefers a c
  · refine Or.inl (weaklyDecisiveOver_of_polarizedProfile h_iia ?_ ?_ h_social_ac)
    · intro voter hf
      simp [profile, hf, firstRank, h_ac.symm, h_bc.symm]
    · intro voter hf
      by_cases hs : secondPart voter
      · simp [profile, hf, hs, secondRank, h_ac]
      · simp [profile, hf, hs, outsideRank, h_ab, h_ac, h_bc.symm]
  · have h_social_ca : (socialWelfare profile).weaklyPrefers c a := by
      by_contra hca
      exact h_social_ac ⟨((socialWelfare profile).total a c).resolve_right hca, hca⟩
    have h_social_cb :=
      (socialWelfare profile).strictlyPrefers_trans_weak_left h_social_ca h_social_ab
    refine Or.inr (weaklyDecisiveOver_of_polarizedProfile h_iia ?_ ?_ h_social_cb)
    · intro voter hs
      simp [profile, notFirst voter hs, hs, secondRank, h_bc, h_ab.symm]
    · intro voter hs
      by_cases hf : firstPart voter
      · simp [profile, hf, firstRank, h_ab.symm, h_ac.symm, h_bc.symm]
      · simp [profile, hf, hs, outsideRank, h_bc.symm]

/--
Group Contraction: if a coalition is decisive over an ordered pair of
alternatives `(a, b)`, and the coalition is partitioned into two disjoint
parts, then at least one of the two parts is decisive over one of the
ordered pairs `(a, c)` or `(c, b)` for any third alternative `c`.

Uses the helper lemma `groupContraction_weaklyDecisive` to produce a
weakly decisive part, then uses `fieldExpansion_of_weaklyDecisive`
to upgrade to full decisiveness.
-/
theorem groupContraction
    (socialWelfare : SWFunction) (coalition firstPart secondPart : Coalition Voter)
    (h_unanimity : Unanimity socialWelfare)
    (h_iia : IndependenceOfIrrelevantAlternatives socialWelfare)
    {a b c : Alternative}
    (h_ab : a ≠ b) (h_ac : a ≠ c) (h_bc : b ≠ c)
    (h_decisive : IsDecisiveOver socialWelfare coalition a b)
    (h_partition : ∀ voter, coalition voter ↔ firstPart voter ∨ secondPart voter)
    (h_disjoint : ∀ voter, ¬ (firstPart voter ∧ secondPart voter)) :
    IsDecisive socialWelfare firstPart ∨ IsDecisive socialWelfare secondPart := by
  rcases groupContraction_weaklyDecisive
      socialWelfare coalition firstPart secondPart h_iia
      h_ab h_ac h_bc h_decisive h_partition h_disjoint with h_first | h_second
  · left
    exact fieldExpansion_of_weaklyDecisive socialWelfare firstPart h_unanimity h_iia
      (a := a) (b := c) (c := b)
      h_ac h_ab h_bc.symm h_first
  · right
    exact fieldExpansion_of_weaklyDecisive socialWelfare secondPart h_unanimity h_iia
      (a := c) (b := b) (c := a)
      h_bc.symm h_ac.symm h_ab.symm h_second

/-! ### The full electorate, minimal coalitions, and dictatorship -/

/--
Among the decisive coalitions in a finite electorate, one has minimum cardinality.
The full electorate supplies a candidate by unanimity.
-/
theorem exists_minimalDecisiveCoalition
    [Finite Voter] (socialWelfare : SWFunction)
    (h_unanimity : Unanimity socialWelfare) :
    ∃ voters : Finset Voter,
      IsDecisive socialWelfare (fun voter ↦ voter ∈ voters) ∧
        ∀ other : Finset Voter,
          IsDecisive socialWelfare (fun voter ↦ voter ∈ other) →
            voters.card ≤ other.card := by
  classical
  let := Fintype.ofFinite Voter
  let asCoalition : Finset Voter → Coalition Voter :=
    fun voters voter ↦ voter ∈ voters
  let candidates : Finset (Finset Voter) :=
    Finset.univ.powerset.filter fun voters ↦
      IsDecisive socialWelfare (asCoalition voters)
  have h_full_decisive : IsDecisive socialWelfare (asCoalition Finset.univ) := by
    intro a b _ profile h_members
    apply h_unanimity profile a b
    intro voter
    exact h_members voter (Finset.mem_univ voter)
  have mem_candidates (voters : Finset Voter) :
      voters ∈ candidates ↔ IsDecisive socialWelfare (asCoalition voters) := by
    simp [candidates]
  obtain ⟨voters, h_mem, h_minimal⟩ := Finset.exists_min_image candidates Finset.card
    ⟨Finset.univ, (mem_candidates Finset.univ).2 h_full_decisive⟩
  exact ⟨voters, (mem_candidates voters).1 h_mem,
    fun other h_other ↦ h_minimal other ((mem_candidates other).2 h_other)⟩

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
    have h_ab : a ≠ b := fun h ↦ (profile voter).strictlyPrefers_irrefl a (h ▸ h_voter)
    exact h_decisive a b h_ab profile fun _ h_member ↦
      (show _ = voter from h_member).symm ▸ h_voter

/--
Unanimity makes the full electorate decisive, without any restriction on
non-members' preferences.
-/
theorem all_voters_decisive_of_unanimity
    (socialWelfare : SWFunction)
    (h_unanimity : Unanimity socialWelfare)
    : IsDecisive socialWelfare allVotersCoalition := by
  exact fun a b _ profile h_members ↦
    h_unanimity profile a b fun voter ↦ h_members voter trivial

/--
Unanimity makes the full electorate weakly decisive; in this case the non-member
condition is vacuous because the coalition contains every voter.
-/
theorem all_voters_weaklyDecisive_of_unanimity
    (socialWelfare : SWFunction)
    (h_unanimity : Unanimity socialWelfare)
    : IsWeaklyDecisive socialWelfare allVotersCoalition := by
  exact fun a b hab profile h_members _ ↦
    all_voters_decisive_of_unanimity socialWelfare h_unanimity a b hab profile h_members

end
