module

public import Mathlib.Data.Fintype.Defs
public import ArrowsImpossibility.Basic

public section

/-!
The main theorem statement of Arrow's impossibility theorem, along with a
helper lemma representing the positive form of the theorem.
-/

universe u v

section

variable {Voter : Type v} {Alternative : Type u}

lemma dictatorship_under_unanimity_and_iia
    [Finite Voter] [Nonempty Voter]
    (socialWelfare : SocialWelfareFunction Voter Alternative)
    (h_alternatives : AtLeastThreeAlternatives Alternative)
    (h_unanimity : Unanimity socialWelfare)
    (h_iia : IndependenceOfIrrelevantAlternatives socialWelfare) :
    ∃ voter : Voter, IsDictator socialWelfare voter := by
  sorry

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
