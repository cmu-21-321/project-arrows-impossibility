module

public import Mathlib.Data.Fintype.Defs
public import ArrowsImpossibility.Decisiveness

public section

/-!
Arrow's impossibility theorem and its positive form, which establishes the
existence of a dictator.
-/

universe u v

section

variable {Voter : Type v} {Alternative : Type u}

/--
The positive form of Arrow's theorem: for a finite, nonempty electorate and
at least three alternatives, unanimity and independence of irrelevant
alternatives force a dictator.

The proof partitions a smallest decisive coalition into a singleton and its
complement within the coalition. Group contraction makes one part decisive.
Minimality rules out the complement, so the singleton voter is a dictator.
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
  -- An empty decisive coalition would force both strict rankings of the same pair.
  have h_minimal_nonempty : minimalVoters.Nonempty := by
    rcases Finset.eq_empty_or_nonempty minimalVoters with h_empty | h_nonempty
    · let profile : PreferenceProfile Voter Alternative :=
        fun _ ↦ Preference.ofRank fun _ ↦ 0
      have h_members (x y : Alternative) (member : Voter) (h_member : member ∈ minimalVoters) :
          (profile member).StrictlyPrefers x y := by
        simp [h_empty] at h_member
      have h_social_ab := h_minimal_decisive a b h_ab profile (h_members a b)
      have h_social_ba := h_minimal_decisive b a h_ab.symm profile (h_members b a)
      exact False.elim ((socialWelfare profile).strictlyPrefers_asymm h_social_ab h_social_ba)
    · exact h_nonempty
  obtain ⟨voter, h_voter⟩ := h_minimal_nonempty
  let firstPart : Coalition Voter := singletonCoalition voter
  let secondPart : Coalition Voter := fun member ↦ member ∈ minimalVoters.erase voter
  have h_partition : ∀ member,
      member ∈ minimalVoters ↔ firstPart member ∨ secondPart member := by
    intro member
    change member ∈ minimalVoters ↔ member = voter ∨ member ∈ minimalVoters.erase voter
    by_cases h_eq : member = voter
    · subst member
      simp [h_voter]
    · simp [h_eq, Finset.mem_erase]
  have h_disjoint : ∀ member, ¬ (firstPart member ∧ secondPart member) := by
    rintro member ⟨h_first, h_second⟩
    exact (Finset.mem_erase.mp h_second).1 h_first
  -- Minimality rules out the erased coalition, leaving the singleton decisive.
  rcases groupContraction socialWelfare (fun member ↦ member ∈ minimalVoters)
      firstPart secondPart h_unanimity h_iia h_ab h_ac h_bc
      (h_minimal_decisive a b h_ab) h_partition h_disjoint with h_first | h_second
  · exact ⟨voter,
      (isDictator_iff_singletonCoalition_isDecisive socialWelfare voter).2 h_first⟩
  · have h_bound := h_minimal_card (minimalVoters.erase voter) h_second
    exact False.elim ((not_lt_of_ge h_bound) (Finset.card_erase_lt_of_mem h_voter))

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
