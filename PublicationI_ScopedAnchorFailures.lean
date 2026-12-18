module

public import PublicationI_A04A05_Reconstruction

@[expose] public section
namespace PublicationIModularProfile

-- A collision window with no (a+1)-gap anchor.
-- a = 2, d = 3, k = 1, n = 0, j = 1.

theorem scoped_zero_anchor :
    Q20PublicCandidate.Domain 2 3 1 ∧
    CollisionR05.w 2 5 3 1 =
      CollisionR05.w 2 5 3 0 + 1 ∧
    ¬ (∃ s : ℕ,
      0 < s ∧ s ≤ 1 ∧
      CollisionR05.w 2 5 3 s =
        CollisionR05.w 2 5 3 (s - 1) + 3) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Q20PublicCandidate.Domain
    decide
  · decide
  · rintro ⟨s, hs0, hs1, hg⟩
    have hs : s = 1 := by omega
    subst s
    norm_num [CollisionR05.w] at hg

-- A collision window with two (a+1)-gap anchors.
-- a = 2, d = 7, k = 7, n = 1, j = 3.

theorem scoped_multiple_anchors :
    Q20PublicCandidate.Domain 2 7 7 ∧
    CollisionR05.w 2 9 7 4 =
      CollisionR05.w 2 9 7 1 + 7 ∧
    CollisionR05.w 2 9 7 2 =
      CollisionR05.w 2 9 7 1 + 3 ∧
    CollisionR05.w 2 9 7 3 =
      CollisionR05.w 2 9 7 2 + 1 ∧
    CollisionR05.w 2 9 7 4 =
      CollisionR05.w 2 9 7 3 + 3 ∧
    ¬ (∃! s : ℕ,
      1 < s ∧ s ≤ 4 ∧
      CollisionR05.w 2 9 7 s =
        CollisionR05.w 2 9 7 (s - 1) + 3) := by

  have h2 :
      CollisionR05.w 2 9 7 2 =
        CollisionR05.w 2 9 7 1 + 3 := by decide

  have h4 :
      CollisionR05.w 2 9 7 4 =
        CollisionR05.w 2 9 7 3 + 3 := by decide

  refine ⟨?_, ?_, h2, ?_, h4, ?_⟩
  · unfold Q20PublicCandidate.Domain
    decide
  · decide
  · decide
  · rintro ⟨s, hs, hu⟩

    have h2s : (2 : ℕ) = s :=
      hu 2 ⟨by decide, by decide, h2⟩

    have h4s : (4 : ℕ) = s :=
      hu 4 ⟨by decide, by decide, h4⟩

    omega

end PublicationIModularProfile

end
