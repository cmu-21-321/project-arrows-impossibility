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

private def reverseProfile (profile : Profile) : Profile :=
  fun voter ↦ (profile voter).reverse

private theorem reverseProfile_reverse (profile : Profile) :
    reverseProfile (reverseProfile profile) = profile := by
  funext voter
  apply Preference.ext
  intro a b
  rfl

private def reverseSocialWelfare (socialWelfare : SWFunction) : SWFunction :=
  fun profile ↦ (socialWelfare (reverseProfile profile)).reverse

private theorem reverseSocialWelfare_unanimity
    (socialWelfare : SWFunction)
    (h_unanimity : Unanimity socialWelfare) :
    Unanimity (reverseSocialWelfare socialWelfare) := by
  intro profile a b h_profile
  change ((socialWelfare (reverseProfile profile)).reverse).StrictlyPrefers a b
  simp only [Preference.reverse_strictlyPrefers_iff]
  apply h_unanimity (reverseProfile profile) b a
  intro voter
  exact (Preference.reverse_strictlyPrefers_iff (profile voter) b a).2
    (h_profile voter)

private theorem reverseSocialWelfare_iia
    (socialWelfare : SWFunction)
    (h_iia : IndependenceOfIrrelevantAlternatives socialWelfare) :
    IndependenceOfIrrelevantAlternatives (reverseSocialWelfare socialWelfare) := by
  intro profile₁ profile₂ a b h_profiles_agree
  have h_reversed_profiles_agree :
      ∀ voter, AgreeOnPair (reverseProfile profile₁ voter)
        (reverseProfile profile₂ voter) a b := by
    intro voter
    rcases h_profiles_agree voter with ⟨h_ab, h_ba⟩
    exact ⟨h_ba, h_ab⟩
  have h_social_agree :=
    h_iia (reverseProfile profile₁) (reverseProfile profile₂) a b
      h_reversed_profiles_agree
  change AgreeOnPair
    ((socialWelfare (reverseProfile profile₁)).reverse)
    ((socialWelfare (reverseProfile profile₂)).reverse) a b
  exact ⟨h_social_agree.2, h_social_agree.1⟩

private theorem reverseSocialWelfare_decisiveOver
    (socialWelfare : SWFunction) (coalition : Coalition Voter)
    {a b : Alternative}
    (h_decisive : IsDecisiveOver socialWelfare coalition a b) :
    IsDecisiveOver (reverseSocialWelfare socialWelfare) coalition b a := by
  intro profile h_members
  have h_reversed_members : ∀ voter, coalition voter →
      (reverseProfile profile voter).StrictlyPrefers a b := by
    intro voter h_member
    exact (Preference.reverse_strictlyPrefers_iff (profile voter) a b).2
      (h_members voter h_member)
  have h_social_prefers_a_b :=
    h_decisive (reverseProfile profile) h_reversed_members
  change ((socialWelfare (reverseProfile profile)).reverse).StrictlyPrefers b a
  exact (Preference.reverse_strictlyPrefers_iff
    (socialWelfare (reverseProfile profile)) b a).2 h_social_prefers_a_b

/--
Decisiveness transfers to a third alternative in the first position. If a coalition
is decisive over the ordered pair `(a, b)`, then it is also decisive over the
ordered pair `(c, b)` for any third alternative `c`.

The proof first constructs a new profile in which the all coalition members rank `a`
above `b`, and all other voters rank `b` above `a`. The new profile is constructed
in such a way that the coalition members rank `c` above `a`, and all other voters
rank `a` above `c`.

By unanimity, society must strictly prefer `c` to `a`, and by the decisiveness of the
coalition over `(a, b)`, society must strictly prefer `a` to `b`. By transitivity,
society must strictly prefer `c` to `b`. Finally, independence of irrelevant
alternatives ensures that this social preference between `c` and `b` holds in
the original profile as well.
-/
theorem decisiveOver_thirdAlternative_of_unanimity_iia
    (socialWelfare : SWFunction) (coalition : Coalition Voter)
    (h_unanimity : Unanimity socialWelfare)
    (h_iia : IndependenceOfIrrelevantAlternatives socialWelfare)
    {a b c : Alternative}
    (h_ab : a ≠ b) (h_ac : a ≠ c) (h_bc : b ≠ c)
    (h_decisive : IsDecisiveOver socialWelfare coalition a b) :
    IsDecisiveOver socialWelfare coalition c b := by
  classical
  intro profile h_members
  have h_ba : b ≠ a := h_ab.symm
  have h_cb : c ≠ b := h_bc.symm

  let memberRank : Alternative → Nat :=
    fun x ↦ if x = c then 2 else if x = a then 1 else 0
  let cAboveBRank : Alternative → Nat :=
    fun x ↦ if x = c then 2 else if x = b then 1 else 0
  let bAboveCRank : Alternative → Nat :=
    fun x ↦ if x = b then 2 else if x = c then 1 else 0
  let tiedBCRank : Alternative → Nat :=
    fun x ↦ if x = b ∨ x = c then 1 else 0

  have member_a_b : (Preference.ofRank memberRank).StrictlyPrefers a b := by
    apply (Preference.ofRank_strictlyPrefers_iff memberRank a b).2
    simp only [h_bc, ↓reduceIte, h_ba, h_ac, Nat.lt_add_one, memberRank]
  have member_c_a : (Preference.ofRank memberRank).StrictlyPrefers c a := by
    apply (Preference.ofRank_strictlyPrefers_iff memberRank c a).2
    simp only [h_ac, ↓reduceIte, Nat.lt_add_one, memberRank]
  have member_c_b : (Preference.ofRank memberRank).StrictlyPrefers c b := by
    apply (Preference.ofRank_strictlyPrefers_iff memberRank c b).2
    simp only [h_bc, ↓reduceIte, h_ba, Nat.zero_lt_succ, memberRank]

  have cAboveB_c_a : (Preference.ofRank cAboveBRank).StrictlyPrefers c a := by
    apply (Preference.ofRank_strictlyPrefers_iff cAboveBRank c a).2
    simp only [h_ac, ↓reduceIte, h_ab, Nat.zero_lt_succ, cAboveBRank]
  have cAboveB_c_b : (Preference.ofRank cAboveBRank).StrictlyPrefers c b := by
    apply (Preference.ofRank_strictlyPrefers_iff cAboveBRank c b).2
    simp only [h_bc, ↓reduceIte, Nat.lt_add_one, cAboveBRank]

  have bAboveC_c_a : (Preference.ofRank bAboveCRank).StrictlyPrefers c a := by
    apply (Preference.ofRank_strictlyPrefers_iff bAboveCRank c a).2
    simp only [h_ab, ↓reduceIte, h_ac, h_cb, Nat.lt_add_one, bAboveCRank]
  have bAboveC_b_c : (Preference.ofRank bAboveCRank).StrictlyPrefers b c := by
    apply (Preference.ofRank_strictlyPrefers_iff bAboveCRank b c).2
    simp only [h_cb, ↓reduceIte, Nat.lt_add_one, bAboveCRank]

  have tiedBC_c_a : (Preference.ofRank tiedBCRank).StrictlyPrefers c a := by
    apply (Preference.ofRank_strictlyPrefers_iff tiedBCRank c a).2
    simp only [h_ab, h_ac, or_self, ↓reduceIte, or_true, Nat.lt_add_one, tiedBCRank]
  have tiedBC_c_b : (Preference.ofRank tiedBCRank).weaklyPrefers c b := by
    apply (Preference.ofRank_weaklyPrefers_iff tiedBCRank c b).2
    simp only [true_or, ↓reduceIte, or_true, Std.le_refl, tiedBCRank]
  have tiedBC_b_c : (Preference.ofRank tiedBCRank).weaklyPrefers b c := by
    apply (Preference.ofRank_weaklyPrefers_iff tiedBCRank b c).2
    simp only [or_true, ↓reduceIte, true_or, Std.le_refl, tiedBCRank]

  let changedProfile : Profile :=
    fun voter ↦
      if h_member : coalition voter then
        Preference.ofRank memberRank
      else if h_cb : (profile voter).weaklyPrefers c b then
        if h_bc : (profile voter).weaklyPrefers b c then
          Preference.ofRank tiedBCRank
        else
          Preference.ofRank cAboveBRank
      else
        Preference.ofRank bAboveCRank

  have h_changed_members : ∀ voter, coalition voter →
      (changedProfile voter).StrictlyPrefers a b := by
    intro voter h_member
    simpa only [dite_eq_ite, h_member, ↓reduceIte, changedProfile] using member_a_b

  have h_changed_unanimous : ∀ voter,
      (changedProfile voter).StrictlyPrefers c a := by
    intro voter
    by_cases h_member : coalition voter
    · simpa only [dite_eq_ite, h_member, ↓reduceIte, changedProfile] using member_c_a
    · by_cases h_cb_profile : (profile voter).weaklyPrefers c b
      · by_cases h_bc_profile : (profile voter).weaklyPrefers b c
        · simpa only [dite_eq_ite, h_member, ↓reduceIte, h_cb_profile, h_bc_profile,
            changedProfile] using tiedBC_c_a
        · simpa only [dite_eq_ite, h_member, ↓reduceIte, h_cb_profile, h_bc_profile,
            changedProfile] using cAboveB_c_a
      · simpa only [dite_eq_ite, h_member, ↓reduceIte, h_cb_profile, changedProfile]
          using bAboveC_c_a

  have agreeOnStrictPair
      {P Q : Preference Alternative} {x y : Alternative}
      (hP : P.StrictlyPrefers x y) (hQ : Q.StrictlyPrefers x y) :
      AgreeOnPair P Q x y := by
    constructor
    · constructor
      · intro _
        exact hQ.1
      · intro _
        exact hP.1
    · constructor
      · intro h
        exact False.elim (hP.2 h)
      · intro h
        exact False.elim (hQ.2 h)

  have h_profiles_agree : ∀ voter,
      AgreeOnPair (profile voter) (changedProfile voter) c b := by
    intro voter
    by_cases h_member : coalition voter
    · have h_original : (profile voter).StrictlyPrefers c b :=
        h_members voter h_member
      have h_changed : (changedProfile voter).StrictlyPrefers c b := by
        simpa only [dite_eq_ite, h_member, ↓reduceIte, changedProfile] using member_c_b
      exact agreeOnStrictPair h_original h_changed
    · by_cases h_cb_profile : (profile voter).weaklyPrefers c b
      · by_cases h_bc_profile : (profile voter).weaklyPrefers b c
        · have h_changed_cb : (changedProfile voter).weaklyPrefers c b := by
            simpa only [dite_eq_ite, h_member, ↓reduceIte, h_cb_profile, h_bc_profile,
              changedProfile] using tiedBC_c_b
          have h_changed_bc : (changedProfile voter).weaklyPrefers b c := by
            simpa only [dite_eq_ite, h_member, ↓reduceIte, h_cb_profile, h_bc_profile,
              changedProfile] using tiedBC_b_c
          constructor
          · constructor
            · intro _
              exact h_changed_cb
            · intro _
              exact h_cb_profile
          · constructor
            · intro _
              exact h_changed_bc
            · intro _
              exact h_bc_profile
        · have h_original : (profile voter).StrictlyPrefers c b :=
            ⟨h_cb_profile, h_bc_profile⟩
          have h_changed : (changedProfile voter).StrictlyPrefers c b := by
            simpa only [dite_eq_ite, h_member, ↓reduceIte, h_cb_profile, h_bc_profile,
              changedProfile] using cAboveB_c_b
          exact agreeOnStrictPair h_original h_changed

      · have h_bc_profile : (profile voter).weaklyPrefers b c := by
          rcases (profile voter).total c b with h_weak_cb | h_weak_bc
          · exact False.elim (h_cb_profile h_weak_cb)
          · exact h_weak_bc
        have h_original : (profile voter).StrictlyPrefers b c :=
          ⟨h_bc_profile, h_cb_profile⟩
        have h_changed : (changedProfile voter).StrictlyPrefers b c := by
          simpa only [dite_eq_ite, h_member, ↓reduceIte, h_cb_profile, changedProfile]
            using bAboveC_b_c
        have h_agree_reverse := agreeOnStrictPair h_original h_changed
        exact ⟨h_agree_reverse.2, h_agree_reverse.1⟩

  have h_social_a_b :
      (socialWelfare changedProfile).StrictlyPrefers a b :=
    h_decisive changedProfile h_changed_members
  have h_social_c_a :
      (socialWelfare changedProfile).StrictlyPrefers c a :=
    h_unanimity changedProfile c a h_changed_unanimous
  have h_social_c_b :
      (socialWelfare changedProfile).StrictlyPrefers c b :=
    Preference.strictlyPrefers_trans (socialWelfare changedProfile)
      h_social_c_a h_social_a_b
  have h_social_agree :=
    h_iia profile changedProfile c b h_profiles_agree

  constructor
  · exact h_social_agree.1.mpr h_social_c_b.1
  · intro h_social_b_c
    exact h_social_c_b.2 (h_social_agree.2.mp h_social_b_c)

/--
Decisiveness also transfers to a third alternative in the second position.
If a coalition is decisive over the ordered pair `(a, b)`, then it is also
decisive over the ordered pair `(a, c)` for any third alternative `c`.

The proof uses a similar construction to the theorem
`decisiveOver_thirdAlternative_of_unanimity_iia`, but applies it to the
reversed social welfare function, which flips the order of alternatives
in the social preference. This allows the transfer of decisiveness
to the second position instead of the first.
-/
theorem decisiveOver_secondAlternative_of_unanimity_iia
    (socialWelfare : SWFunction) (coalition : Coalition Voter)
    (h_unanimity : Unanimity socialWelfare)
    (h_iia : IndependenceOfIrrelevantAlternatives socialWelfare)
    {a b c : Alternative}
    (h_ab : a ≠ b) (h_ac : a ≠ c) (h_bc : b ≠ c)
    (h_decisive : IsDecisiveOver socialWelfare coalition a b) :
    IsDecisiveOver socialWelfare coalition a c := by
  have h_reversed_unanimity :=
    reverseSocialWelfare_unanimity socialWelfare h_unanimity
  have h_reversed_iia := reverseSocialWelfare_iia socialWelfare h_iia
  have h_reversed_decisive :=
    reverseSocialWelfare_decisiveOver socialWelfare coalition h_decisive
  have h_reversed_transfer :=
    decisiveOver_thirdAlternative_of_unanimity_iia
      (reverseSocialWelfare socialWelfare) coalition
      h_reversed_unanimity h_reversed_iia
      (a := b) (b := a) (c := c)
      h_ab.symm h_bc h_ac h_reversed_decisive

  intro profile h_members
  have h_reversed_members : ∀ voter, coalition voter →
      (reverseProfile profile voter).StrictlyPrefers c a := by
    intro voter h_member
    exact (Preference.reverse_strictlyPrefers_iff (profile voter) c a).2
      (h_members voter h_member)
  have h_reversed_social_prefers_c_a :=
    h_reversed_transfer (reverseProfile profile) h_reversed_members
  have h_social_prefers_a_c :=
    (Preference.reverse_strictlyPrefers_iff
      (socialWelfare (reverseProfile (reverseProfile profile))) c a).1
      h_reversed_social_prefers_c_a
  rw [reverseProfile_reverse] at h_social_prefers_a_c
  exact h_social_prefers_a_c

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
  have secondTransfer
      {x y z : Alternative}
      (h_xy : x ≠ y) (h_xz : x ≠ z) (h_yz : y ≠ z)
      (h_pair : IsDecisiveOver socialWelfare coalition x y) :
      IsDecisiveOver socialWelfare coalition x z :=
    decisiveOver_secondAlternative_of_unanimity_iia
      socialWelfare coalition h_unanimity h_iia h_xy h_xz h_yz h_pair

  have h_c_b :=
    firstTransfer h_ab h_ac h_bc h_decisive
  have h_c_a :=
    secondTransfer h_bc.symm h_ac.symm h_ab.symm h_c_b
  have h_b_a :=
    firstTransfer h_ac.symm h_bc.symm h_ab h_c_a

  intro x y h_xy
  by_cases h_xa : x = a
  · subst x
    by_cases h_yb : y = b
    · subst y
      exact h_decisive
    · exact secondTransfer h_ab h_xy (Ne.symm h_yb) h_decisive
  · by_cases h_xb : x = b
    · subst x
      by_cases h_ya : y = a
      · subst y
        exact h_b_a
      · exact secondTransfer h_ab.symm h_xy (Ne.symm h_ya) h_b_a
    · have h_x_b :=
        firstTransfer h_ab (Ne.symm h_xa) (Ne.symm h_xb) h_decisive
      by_cases h_yb : y = b
      · subst y
        exact h_x_b
      · exact secondTransfer h_xb h_xy (Ne.symm h_yb) h_x_b

/--
Group Contraction (weakly decisive): if a coalition is decisive over an ordered
pair of alternatives `(a, b)`, and the coalition is partitioned into two disjoint
parts, then at least one of the two parts is weakly decisive over one of the
ordered pairs `(a, c)` or `(c, b)` for any third alternative `c`.

The proof constructs a three-alternative profile in which all members of the
coalition strictly prefer `a` to `b`, all members of the first part strictly
prefer `a` to `c`, and all members of the second part strictly prefer `c` to `b`.
By the decisiveness of the coalition over `(a, b)`, society strictly prefers `a`
to `b`. By unanimity, society strictly prefers `c` to `a` or `b` to `c`. By
transitivity, society strictly prefers `c` to `b` or `a` to `c`.
-/
theorem groupContraction_weaklyDecisive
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
  let firstRank : Alternative → Nat :=
    fun x ↦ if x = a then 2 else if x = b then 1 else 0
  let secondRank : Alternative → Nat :=
    fun x ↦ if x = c then 2 else if x = a then 1 else 0
  let outsideRank : Alternative → Nat :=
    fun x ↦ if x = b then 2 else if x = c then 1 else 0

  have firstRank_a : firstRank a = 2 := by
    simp only [↓reduceIte, firstRank]
  have firstRank_b : firstRank b = 1 := by
    simp only [h_ab.symm, ↓reduceIte, firstRank]
  have firstRank_c : firstRank c = 0 := by
    simp only [h_ac.symm, ↓reduceIte, h_bc.symm, firstRank]

  have first_a_b : (Preference.ofRank firstRank).StrictlyPrefers a b := by
    apply (Preference.ofRank_strictlyPrefers_iff firstRank a b).2
    rw [firstRank_a, firstRank_b]
    exact Nat.lt_succ_self 1
  have first_a_c : (Preference.ofRank firstRank).StrictlyPrefers a c := by
    apply (Preference.ofRank_strictlyPrefers_iff firstRank a c).2
    rw [firstRank_a, firstRank_c]
    exact Nat.zero_lt_succ 1
  have first_b_c : (Preference.ofRank firstRank).StrictlyPrefers b c := by
    apply (Preference.ofRank_strictlyPrefers_iff firstRank b c).2
    rw [firstRank_b, firstRank_c]
    exact Nat.zero_lt_one

  have second_a_b : (Preference.ofRank secondRank).StrictlyPrefers a b := by
    apply (Preference.ofRank_strictlyPrefers_iff secondRank a b).2
    simp only [h_bc, ↓reduceIte, h_ab.symm, h_ac, zero_lt_one, secondRank]
  have second_c_a : (Preference.ofRank secondRank).StrictlyPrefers c a := by
    apply (Preference.ofRank_strictlyPrefers_iff secondRank c a).2
    simp only [h_ac, ↓reduceIte, Nat.lt_add_one, secondRank]
  have second_c_b : (Preference.ofRank secondRank).StrictlyPrefers c b := by
    apply (Preference.ofRank_strictlyPrefers_iff secondRank c b).2
    simp only [h_bc, ↓reduceIte, h_ab.symm, Nat.zero_lt_succ, secondRank]

  have outside_c_a : (Preference.ofRank outsideRank).StrictlyPrefers c a := by
    apply (Preference.ofRank_strictlyPrefers_iff outsideRank c a).2
    simp only [h_ab, ↓reduceIte, h_ac, h_bc.symm, zero_lt_one, outsideRank]
  have outside_b_c : (Preference.ofRank outsideRank).StrictlyPrefers b c := by
    apply (Preference.ofRank_strictlyPrefers_iff outsideRank b c).2
    simp only [h_bc.symm, ↓reduceIte, Nat.lt_add_one, outsideRank]

  let profile : Profile :=
    fun voter ↦
      if firstPart voter then Preference.ofRank firstRank
      else if secondPart voter then Preference.ofRank secondRank
      else Preference.ofRank outsideRank

  have h_members : ∀ voter, coalition voter →
      (profile voter).StrictlyPrefers a b := by
    intro voter h_member
    rcases (h_partition voter).mp h_member with h_first | h_second
    · simpa only [h_first, ↓reduceIte, profile] using first_a_b
    · have h_not_first : ¬ firstPart voter := by
        intro h_first
        exact h_disjoint voter ⟨h_first, h_second⟩
      simpa only [h_not_first, ↓reduceIte, h_second, profile, gt_iff_lt]
        using second_a_b

  have h_social_a_b : (socialWelfare profile).StrictlyPrefers a b :=
    h_decisive profile h_members

  have agreeOnStrictPair
      {P Q : Preference Alternative} {x y : Alternative}
      (hP : P.StrictlyPrefers x y) (hQ : Q.StrictlyPrefers x y) :
      AgreeOnPair P Q x y := by
    constructor
    · constructor
      · intro _
        exact hQ.1
      · intro _
        exact hP.1
    · constructor
      · intro h
        exact False.elim (hP.2 h)
      · intro h
        exact False.elim (hQ.2 h)

  by_cases h_social_a_c : (socialWelfare profile).StrictlyPrefers a c
  · left
    intro otherProfile h_first h_not_first
    have h_profiles_agree : ∀ voter,
        AgreeOnPair (otherProfile voter) (profile voter) a c := by
      intro voter
      by_cases h_first_voter : firstPart voter
      · exact agreeOnStrictPair (h_first voter h_first_voter) (by
          simpa only [h_first_voter, ↓reduceIte, profile] using first_a_c)
      · have h_profile_reverse : (profile voter).StrictlyPrefers c a := by
          by_cases h_second_voter : secondPart voter
          · simpa only [h_first_voter, ↓reduceIte, h_second_voter, profile]
              using second_c_a
          · simpa only [h_first_voter, ↓reduceIte, h_second_voter, profile]
              using outside_c_a
        have h_agree_reverse :=
          agreeOnStrictPair (h_not_first voter h_first_voter) h_profile_reverse
        exact ⟨h_agree_reverse.2, h_agree_reverse.1⟩
    have h_social_agree :=
      h_iia otherProfile profile a c h_profiles_agree
    constructor
    · exact h_social_agree.1.mpr h_social_a_c.1
    · intro h_social_c_a
      exact h_social_a_c.2 (h_social_agree.2.mp h_social_c_a)

  · right
    have h_social_c_a : (socialWelfare profile).weaklyPrefers c a := by
      rcases (socialWelfare profile).total a c with h_a_c | h_c_a
      · by_cases h_c_a : (socialWelfare profile).weaklyPrefers c a
        · exact h_c_a
        · exact False.elim (h_social_a_c ⟨h_a_c, h_c_a⟩)
      · exact h_c_a
    have h_social_c_b : (socialWelfare profile).StrictlyPrefers c b :=
      Preference.strictlyPrefers_trans_weak_left
        (socialWelfare profile) h_social_c_a h_social_a_b
    intro otherProfile h_second h_not_second
    have h_profiles_agree : ∀ voter,
        AgreeOnPair (otherProfile voter) (profile voter) c b := by
      intro voter
      by_cases h_second_voter : secondPart voter
      · have h_profile_forward : (profile voter).StrictlyPrefers c b := by
          have h_not_first : ¬ firstPart voter := by
            intro h_first
            exact h_disjoint voter ⟨h_first, h_second_voter⟩
          simpa only [h_not_first, ↓reduceIte, h_second_voter,
            profile, gt_iff_lt] using second_c_b
        exact agreeOnStrictPair (h_second voter h_second_voter) h_profile_forward
      · have h_profile_reverse : (profile voter).StrictlyPrefers b c := by
          by_cases h_first_voter : firstPart voter
          · simpa only [h_first_voter, ↓reduceIte, profile] using first_b_c
          · simpa only [h_first_voter, ↓reduceIte, h_second_voter, profile]
              using outside_b_c
        have h_agree_reverse :=
          agreeOnStrictPair (h_not_second voter h_second_voter) h_profile_reverse
        exact ⟨h_agree_reverse.2, h_agree_reverse.1⟩
    have h_social_agree :=
      h_iia otherProfile profile c b h_profiles_agree
    constructor
    · exact h_social_agree.1.mpr h_social_c_b.1
    · intro h_social_b_c
      exact h_social_c_b.2 (h_social_agree.2.mp h_social_b_c)

/--
Weak decisiveness over the ordered pair `(a, b)` implies strong decisiveness
over the ordered pair `(a, c)`. The proof constructs a new profile in which
all coalition members rank `a` above `b`, and all other voters rank `b` above
`a`. The new profile is constructed in such a way that all coalition members
rank `a` above `c`, and all other voters rank `c` above `a`.

By weak decisiveness, society strictly prefers `a` to `b`. By unanimity, society
strictly prefers `b` to `c`. By transitivity, society strictly prefers `a` to
`c`. Finally, independence of irrelevant alternatives ensures that this social
preference between `a` and `c` holds in the original profile as well.
-/
theorem decisiveOver_of_weaklyDecisiveOver_of_unanimity_iia
    (socialWelfare : SWFunction) (coalition : Coalition Voter)
    (h_unanimity : Unanimity socialWelfare)
    (h_iia : IndependenceOfIrrelevantAlternatives socialWelfare)
    {a b c : Alternative}
    (h_ab : a ≠ b) (h_ac : a ≠ c) (h_bc : b ≠ c)
    (h_weaklyDecisive : IsWeaklyDecisiveOver socialWelfare coalition a b) :
    IsDecisiveOver socialWelfare coalition a c := by
  classical
  intro profile h_members

  let memberRank : Alternative → Nat :=
    fun x ↦ if x = a then 2 else if x = b then 1 else 0
  let tiedRank : Alternative → Nat :=
    fun x ↦ if x = b then 2 else if x = a ∨ x = c then 1 else 0
  let aAboveCRank : Alternative → Nat :=
    fun x ↦ if x = b then 2 else if x = a then 1 else 0
  let cAboveARank : Alternative → Nat :=
    fun x ↦ if x = b then 2 else if x = c then 1 else 0

  have memberRank_a : memberRank a = 2 := by
    simp only [↓reduceIte, memberRank]
  have memberRank_b : memberRank b = 1 := by
    simp only [h_ab.symm, ↓reduceIte, memberRank]
  have memberRank_c : memberRank c = 0 := by
    simp only [h_ac.symm, ↓reduceIte, h_bc.symm, memberRank]
  have tiedRank_a : tiedRank a = 1 := by
    simp only [h_ab, ↓reduceIte, h_ac, or_false, tiedRank]
  have tiedRank_b : tiedRank b = 2 := by
    simp only [↓reduceIte, tiedRank]
  have tiedRank_c : tiedRank c = 1 := by
    simp only [h_bc.symm, ↓reduceIte, h_ac.symm, or_true, tiedRank]
  have aAboveCRank_a : aAboveCRank a = 1 := by
    simp only [h_ab, ↓reduceIte, aAboveCRank]
  have aAboveCRank_b : aAboveCRank b = 2 := by
    simp only [↓reduceIte, aAboveCRank]
  have aAboveCRank_c : aAboveCRank c = 0 := by
    simp only [h_bc.symm, ↓reduceIte, h_ac.symm, aAboveCRank]
  have cAboveARank_a : cAboveARank a = 0 := by
    simp only [h_ab, ↓reduceIte, h_ac, cAboveARank]
  have cAboveARank_b : cAboveARank b = 2 := by
    simp only [↓reduceIte, cAboveARank]
  have cAboveARank_c : cAboveARank c = 1 := by
    simp only [h_bc.symm, ↓reduceIte, cAboveARank]

  have member_a_b : (Preference.ofRank memberRank).StrictlyPrefers a b := by
    apply (Preference.ofRank_strictlyPrefers_iff memberRank a b).2
    rw [memberRank_a, memberRank_b]
    exact Nat.lt_succ_self 1
  have member_b_c : (Preference.ofRank memberRank).StrictlyPrefers b c := by
    apply (Preference.ofRank_strictlyPrefers_iff memberRank b c).2
    rw [memberRank_b, memberRank_c]
    exact Nat.zero_lt_one
  have member_a_c : (Preference.ofRank memberRank).StrictlyPrefers a c := by
    apply (Preference.ofRank_strictlyPrefers_iff memberRank a c).2
    rw [memberRank_a, memberRank_c]
    exact Nat.zero_lt_succ 1

  have tied_b_a : (Preference.ofRank tiedRank).StrictlyPrefers b a := by
    apply (Preference.ofRank_strictlyPrefers_iff tiedRank b a).2
    rw [tiedRank_b, tiedRank_a]
    exact Nat.lt_succ_self 1
  have tied_b_c : (Preference.ofRank tiedRank).StrictlyPrefers b c := by
    apply (Preference.ofRank_strictlyPrefers_iff tiedRank b c).2
    rw [tiedRank_b, tiedRank_c]
    exact Nat.lt_succ_self 1
  have tied_a_c : (Preference.ofRank tiedRank).weaklyPrefers a c := by
    apply (Preference.ofRank_weaklyPrefers_iff tiedRank a c).2
    rw [tiedRank_a, tiedRank_c]
  have tied_c_a : (Preference.ofRank tiedRank).weaklyPrefers c a := by
    apply (Preference.ofRank_weaklyPrefers_iff tiedRank c a).2
    rw [tiedRank_c, tiedRank_a]

  have aAboveC_b_a : (Preference.ofRank aAboveCRank).StrictlyPrefers b a := by
    apply (Preference.ofRank_strictlyPrefers_iff aAboveCRank b a).2
    rw [aAboveCRank_b, aAboveCRank_a]
    exact Nat.lt_succ_self 1
  have aAboveC_b_c : (Preference.ofRank aAboveCRank).StrictlyPrefers b c := by
    apply (Preference.ofRank_strictlyPrefers_iff aAboveCRank b c).2
    rw [aAboveCRank_b, aAboveCRank_c]
    exact Nat.zero_lt_succ 1
  have aAboveC_a_c : (Preference.ofRank aAboveCRank).StrictlyPrefers a c := by
    apply (Preference.ofRank_strictlyPrefers_iff aAboveCRank a c).2
    rw [aAboveCRank_a, aAboveCRank_c]
    exact Nat.zero_lt_succ 0

  have cAboveA_b_a : (Preference.ofRank cAboveARank).StrictlyPrefers b a := by
    apply (Preference.ofRank_strictlyPrefers_iff cAboveARank b a).2
    rw [cAboveARank_b, cAboveARank_a]
    exact Nat.zero_lt_succ 1
  have cAboveA_b_c : (Preference.ofRank cAboveARank).StrictlyPrefers b c := by
    apply (Preference.ofRank_strictlyPrefers_iff cAboveARank b c).2
    rw [cAboveARank_b, cAboveARank_c]
    exact Nat.lt_succ_self 1
  have cAboveA_c_a : (Preference.ofRank cAboveARank).StrictlyPrefers c a := by
    apply (Preference.ofRank_strictlyPrefers_iff cAboveARank c a).2
    rw [cAboveARank_c, cAboveARank_a]
    exact Nat.zero_lt_succ 0

  let adjustedProfile : Profile := fun voter ↦
    if h_member : coalition voter then
      Preference.ofRank memberRank
    else if h_ac : (profile voter).weaklyPrefers a c then
      if h_ca : (profile voter).weaklyPrefers c a then
        Preference.ofRank tiedRank
      else
        Preference.ofRank aAboveCRank
    else
      Preference.ofRank cAboveARank

  have h_adjusted_members_ab : ∀ voter, coalition voter →
      (adjustedProfile voter).StrictlyPrefers a b := by
    intro voter h_member
    simpa only [dite_eq_ite, h_member, ↓reduceIte, adjustedProfile] using member_a_b

  have h_adjusted_nonmembers_ba : ∀ voter, ¬ coalition voter →
      (adjustedProfile voter).StrictlyPrefers b a := by
    intro voter h_nonmember
    by_cases h_ac_profile : (profile voter).weaklyPrefers a c
    · by_cases h_ca_profile : (profile voter).weaklyPrefers c a
      · simpa only [dite_eq_ite, h_nonmember, ↓reduceIte, h_ac_profile, h_ca_profile,
          adjustedProfile] using tied_b_a
      · simpa only [dite_eq_ite, h_nonmember, ↓reduceIte, h_ac_profile, h_ca_profile,
          adjustedProfile] using aAboveC_b_a
    · simpa only [dite_eq_ite, h_nonmember, ↓reduceIte, h_ac_profile, adjustedProfile]
        using cAboveA_b_a

  have h_adjusted_unanimous_bc : ∀ voter,
      (adjustedProfile voter).StrictlyPrefers b c := by
    intro voter
    by_cases h_member : coalition voter
    · simpa only [dite_eq_ite, h_member, ↓reduceIte, adjustedProfile] using member_b_c
    · by_cases h_ac_profile : (profile voter).weaklyPrefers a c
      · by_cases h_ca_profile : (profile voter).weaklyPrefers c a
        · simpa only [dite_eq_ite, h_member, ↓reduceIte, h_ac_profile, h_ca_profile,
            adjustedProfile] using tied_b_c
        · simpa only [dite_eq_ite, h_member, ↓reduceIte, h_ac_profile, h_ca_profile,
            adjustedProfile] using aAboveC_b_c
      · simpa only [dite_eq_ite, h_member, ↓reduceIte, h_ac_profile, adjustedProfile]
          using cAboveA_b_c

  have agreeOnStrictPair
      {P Q : Preference Alternative} {x y : Alternative}
      (hP : P.StrictlyPrefers x y) (hQ : Q.StrictlyPrefers x y) :
      AgreeOnPair P Q x y := by
    constructor
    · constructor
      · intro _
        exact hQ.1
      · intro _
        exact hP.1
    · constructor
      · intro h
        exact False.elim (hP.2 h)
      · intro h
        exact False.elim (hQ.2 h)

  have h_profiles_agree : ∀ voter,
      AgreeOnPair (profile voter) (adjustedProfile voter) a c := by
    intro voter
    by_cases h_member : coalition voter
    · exact agreeOnStrictPair (h_members voter h_member) (by
        simpa only [dite_eq_ite, h_member, ↓reduceIte, adjustedProfile] using member_a_c)
    · by_cases h_ac_profile : (profile voter).weaklyPrefers a c
      · by_cases h_ca_profile : (profile voter).weaklyPrefers c a
        · have h_adjusted_ac :
              (adjustedProfile voter).weaklyPrefers a c := by
            simpa only [dite_eq_ite, h_member, ↓reduceIte, h_ac_profile, h_ca_profile,
              adjustedProfile] using tied_a_c
          have h_adjusted_ca :
              (adjustedProfile voter).weaklyPrefers c a := by
            simpa only [dite_eq_ite, h_member, ↓reduceIte, h_ac_profile, h_ca_profile,
              adjustedProfile] using tied_c_a
          constructor
          · constructor
            · intro _
              exact h_adjusted_ac
            · intro _
              exact h_ac_profile
          · constructor
            · intro _
              exact h_adjusted_ca
            · intro _
              exact h_ca_profile
        · have h_original : (profile voter).StrictlyPrefers a c :=
            ⟨h_ac_profile, h_ca_profile⟩
          have h_adjusted : (adjustedProfile voter).StrictlyPrefers a c := by
            simpa only [dite_eq_ite, h_member, ↓reduceIte, h_ac_profile, h_ca_profile,
              adjustedProfile] using aAboveC_a_c
          exact agreeOnStrictPair h_original h_adjusted
      · have h_ca_profile : (profile voter).weaklyPrefers c a := by
          rcases (profile voter).total a c with h_ac | h_ca
          · exact False.elim (h_ac_profile h_ac)
          · exact h_ca
        have h_original : (profile voter).StrictlyPrefers c a :=
          ⟨h_ca_profile, h_ac_profile⟩
        have h_adjusted : (adjustedProfile voter).StrictlyPrefers c a := by
          simpa only [dite_eq_ite, h_member, ↓reduceIte, h_ac_profile, adjustedProfile]
            using cAboveA_c_a
        have h_agree_reverse := agreeOnStrictPair h_original h_adjusted
        exact ⟨h_agree_reverse.2, h_agree_reverse.1⟩

  have h_social_ab : (socialWelfare adjustedProfile).StrictlyPrefers a b :=
    h_weaklyDecisive adjustedProfile h_adjusted_members_ab h_adjusted_nonmembers_ba
  have h_social_bc : (socialWelfare adjustedProfile).StrictlyPrefers b c :=
    h_unanimity adjustedProfile b c h_adjusted_unanimous_bc
  have h_social_ac : (socialWelfare adjustedProfile).StrictlyPrefers a c :=
    Preference.strictlyPrefers_trans (socialWelfare adjustedProfile)
      h_social_ab h_social_bc
  have h_social_agree :=
    h_iia profile adjustedProfile a c h_profiles_agree
  constructor
  · exact h_social_agree.1.mpr h_social_ac.1
  · intro h_social_ca
    exact h_social_ac.2 (h_social_agree.2.mp h_social_ca)

/--
Field Expansion (weakly decisive): if a coalition is weakly decisive over
one ordered pair of distinct alternatives, then it is decisive over every
ordered pair of distinct alternatives.

Uses the helper lemma `decisiveOver_of_weaklyDecisiveOver_of_unanimity_iia`
to upgrade from weak to strong decisiveness over a pair involving a third
alternative, then uses `fieldExpansion` to upgrade to full decisiveness.
-/
theorem fieldExpansion_of_weaklyDecisive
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

/--
There exists a coalition of voters that is decisive, and that any other
decisive coalition has cardinality at least as large as this one.

Unanimity guarantees that the full electorate is decisive. The proof makes
use of `Finset` to represent coalitions, and the `Finset.exists_min_image`
lemma to choose a coalition of minimum cardinality. This is necessary
because the `Coalition` type is a function type, and therefore not finite even
when the set of voters is finite, so some representation of coalitions as finite
sets is needed to apply the finiteness argument. Since a finite
electorate has only finitely many coalitions, one can therefore choose a
decisive coalition of minimum cardinality.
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
  have h_candidates_nonempty : candidates.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨?_, h_full_decisive⟩⟩
    exact Finset.mem_powerset.mpr (Finset.subset_univ Finset.univ)

  obtain ⟨voters, h_voters_mem, h_minimal_card⟩ :=
    Finset.exists_min_image candidates Finset.card h_candidates_nonempty
  have h_voters_decisive :
      IsDecisive socialWelfare (asCoalition voters) :=
    (Finset.mem_filter.mp h_voters_mem).2
  use voters
  constructor
  · exact h_voters_decisive
  · intro other h_other_decisive
    apply h_minimal_card other
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_powerset.mpr (Finset.subset_univ other)
    · exact h_other_decisive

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
