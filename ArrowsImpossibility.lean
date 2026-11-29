module

public import Mathlib.Data.Fintype.Defs
public import ArrowsImpossibility.Decisiveness

public section

/-!
The main theorem statement of Arrow's impossibility theorem, along with a
helper theorem representing the positive form of the main theorem.
-/

universe u v

section

variable {Voter : Type v} {Alternative : Type u}

/--
The positive form of Arrow's theorem: for a finite, nonempty electorate and
at least three alternatives, unanimity and independence of irrelevant
alternatives force a dictator.

The proof uses the existence of a minimal decisive coalition, and then shows
that this coalition must be a singleton, which is equivalent to dictatorship.

Lemmas used:
- `exists_minimalDecisiveCoalition`
- `groupContraction`
- `isDictator_iff_singletonCoalition_isDecisive`
-/
theorem dictatorship_under_unanimity_and_iia
    [Finite Voter] [Nonempty Voter]
    (socialWelfare : SocialWelfareFunction Voter Alternative)
    (h_alternatives : AtLeastThreeAlternatives Alternative)
    (h_unanimity : Unanimity socialWelfare)
    (h_iia : IndependenceOfIrrelevantAlternatives socialWelfare) :
    ∃ voter : Voter, IsDictator socialWelfare voter := by
  classical
  obtain ⟨a, b, c, h_ab, h_ac, h_bc⟩ := h_alternatives
  obtain ⟨minimalVoters, h_minimal_decisive, h_minimal_card⟩ :=
    exists_minimalDecisiveCoalition socialWelfare h_unanimity

  have h_minimal_nonempty : minimalVoters.Nonempty := by
    rcases Finset.eq_empty_or_nonempty minimalVoters with h_empty | h_nonempty
    · let profile : PreferenceProfile Voter Alternative :=
        fun _ ↦ Preference.ofRank fun _ ↦ 0
      have h_social_ab : (socialWelfare profile).StrictlyPrefers a b :=
        h_minimal_decisive a b h_ab profile (by
          intro voter h_voter
          simp only [h_empty, Finset.notMem_empty] at h_voter)
      have h_social_ba : (socialWelfare profile).StrictlyPrefers b a :=
        h_minimal_decisive b a h_ab.symm profile (by
          intro voter h_voter
          simp only [h_empty, Finset.notMem_empty] at h_voter)
      exfalso
      exact (socialWelfare profile).strictlyPrefers_asymm h_social_ab h_social_ba
    · exact h_nonempty

  have h_minimal_card_le_one : minimalVoters.card ≤ 1 := by
    by_contra h_not_le
    have h_large : 1 < minimalVoters.card := Nat.lt_of_not_ge h_not_le
    obtain ⟨voter, h_voter⟩ := h_minimal_nonempty
    let firstPart : Coalition Voter := singletonCoalition voter
    let secondPart : Coalition Voter :=
      fun member ↦ member ∈ minimalVoters.erase voter

    have h_partition : ∀ member,
        member ∈ minimalVoters ↔ firstPart member ∨ secondPart member := by
      intro member
      constructor
      · intro h_member
        by_cases h_eq : member = voter
        · exact Or.inl h_eq
        · right
          change member ∈ minimalVoters.erase voter
          exact Finset.mem_erase.mpr ⟨h_eq, h_member⟩
      · rintro (h_eq | h_erase)
        · change member = voter at h_eq
          subst member
          exact h_voter
        · change member ∈ minimalVoters.erase voter at h_erase
          exact (Finset.mem_erase.mp h_erase).2

    have h_disjoint : ∀ member, ¬ (firstPart member ∧ secondPart member) := by
      intro member h_parts
      rcases h_parts with ⟨h_first, h_second⟩
      change member = voter at h_first
      change member ∈ minimalVoters.erase voter at h_second
      exact (Finset.mem_erase.mp h_second).1 h_first

    have h_contraction :=
      groupContraction socialWelfare
        (fun member ↦ member ∈ minimalVoters) firstPart secondPart
        h_unanimity h_iia h_ab h_ac h_bc
        (h_minimal_decisive a b h_ab) h_partition h_disjoint
    rcases h_contraction with h_first | h_second
    · have h_first_finset :
          IsDecisive socialWelfare
            (fun member ↦ member ∈ ({voter} : Finset Voter)) := by
        intro x y h_xy profile h_members
        apply h_first x y h_xy profile
        intro member h_member
        change member = voter at h_member
        subst member
        exact h_members voter (by simp)
      have h_minimal_bound := h_minimal_card {voter} h_first_finset
      have h_singleton_card : ({voter} : Finset Voter).card = 1 := by
        simp only [Finset.card_singleton]
      rw [h_singleton_card] at h_minimal_bound
      exact (Nat.not_lt_of_ge h_minimal_bound) h_large
    · have h_minimal_bound :=
        h_minimal_card (minimalVoters.erase voter) h_second
      exact (Nat.not_lt_of_ge h_minimal_bound)
        (Finset.card_erase_lt_of_mem h_voter)

  have h_one_le_minimal_card :
      1 ≤ minimalVoters.card :=
    Nat.succ_le_of_lt (Finset.card_pos.mpr h_minimal_nonempty)
  have h_minimal_card_eq_one :
      minimalVoters.card = 1 :=
    Nat.le_antisymm h_minimal_card_le_one h_one_le_minimal_card
  obtain ⟨voter, h_minimal_eq_singleton⟩ :=
    Finset.card_eq_one.mp h_minimal_card_eq_one
  have h_singleton_decisive :
      IsDecisive socialWelfare (singletonCoalition voter) := by
    intro a b h_ab profile h_members
    apply h_minimal_decisive a b h_ab profile
    intro member h_member
    have h_member_eq : member = voter := by
      simpa only [h_minimal_eq_singleton, Finset.mem_singleton] using h_member
    subst member
    exact h_members voter rfl
  exact ⟨voter,
    (isDictator_iff_singletonCoalition_isDecisive socialWelfare voter).2
      h_singleton_decisive⟩

/--
Arrow's Impossibility Theorem: no social welfare function satisfies unanimity,
independence of irrelevant alternatives, and non-dictatorship under Arrow's
assumptions.
-/
theorem arrow_impossibility
    [Finite Voter] [Nonempty Voter]
    (h_alternatives : AtLeastThreeAlternatives Alternative) :
    ¬ ∃ socialWelfare : SocialWelfareFunction Voter Alternative,
      Unanimity socialWelfare ∧
        IndependenceOfIrrelevantAlternatives socialWelfare ∧
        NonDictatorship socialWelfare := by
  rintro ⟨socialWelfare, h_unanimity, h_iia, h_nonDictatorship⟩
  obtain ⟨voter, h_dictator⟩ :=
    dictatorship_under_unanimity_and_iia
      socialWelfare h_alternatives h_unanimity h_iia
  exact h_nonDictatorship ⟨voter, h_dictator⟩

end
