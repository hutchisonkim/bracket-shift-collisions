module

/- Adapter from the supporting results to the joint registry statements. -/

public import PublicationI_OriginalThreeRegionBridge
public import PublicationI_ScopedAnchorFailures

@[expose] public section
namespace Q20RegistryDraft

theorem exact_public_count (a d k : Nat) (h : Q20PublicCandidate.Domain a d k) :
    Q20PublicCandidate.Count a d k = CollisionR05.count a (a+d) d k :=
  PublicationIReconstruction.exact_public_count a d k h

theorem exact_public_existence (a d k : Nat) (h : Q20PublicCandidate.Domain a d k) :
    0 < CollisionR05.count a (a+d) d k ↔ ∃ x, Q20PublicCandidate.Collision a d k x :=
  PublicationIReconstruction.exact_public_existence a d k h

theorem public_block_profile (a d k h : Nat) (hd : Q20PublicCandidate.Domain a d k) :
    PublicationIReconstruction.blockStartCount a (a+d) d k (a*h) (a*h+a) =
      ((CollisionR05.branches a (a+d) d k).map (PublicationIModularProfile.branchPopulation a d h)).sum :=
  PublicationIModularProfile.public_block_profile a d k h hd

theorem original_three_region_bridge
    (a d h : ℕ)
    (hd : Q20PublicCandidate.Domain a d d)
    (hlo : a < d)
    (hhi : d < 2 * a) :

    let t := d - a
    let Q := a * (h + 1)
    let ρ := Q % d

    let C := fun n : ℕ =>
      ∃ j : ℕ,
        CollisionR05.w a (a + d) d (n + j) =
          CollisionR05.w a (a + d) d n + d

    let regionCount :=
      if ρ ≤ t then ρ
      else if ρ < a then t
      else d - ρ

    (∀ n : ℕ, a * h ≤ n → n < Q →
      (C n ↔
        Q - 1 - n ∈
          Finset.Ico (ρ - a) (min t ρ))) ∧

    (∀ n : ℕ, a * h ≤ n → n < Q →
      C n →

      n < Q ∧ Q ≤ n + t ∧ n + t < Q + a ∧

      (∀ q : ℕ,
        (n < a * q ∧ a * q ≤ n + t) ↔
          q = h + 1) ∧

      (∀ q : ℕ,
        ¬ (n < d * q ∧ d * q ≤ n + t)) ∧

      (∀ s : ℕ, n < s → s ≤ n + t →
        CollisionR05.w a (a + d) d s =
          CollisionR05.w a (a + d) d (s - 1) +
            (if s = Q then a + 1 else 1))) ∧

    (PublicationIReconstruction.blockStartCount a (a + d) d d
      (a * h) (a * h + a) = regionCount) ∧

    (((CollisionR05.branches a (a + d) d d).map
      (PublicationIModularProfile.branchPopulation a d h)).sum = regionCount) :=
  PublicationIModularProfile.original_three_region_bridge a d h hd hlo hhi

theorem scoped_zero_anchor :
    Q20PublicCandidate.Domain 2 3 1 ∧
    CollisionR05.w 2 5 3 1 =
      CollisionR05.w 2 5 3 0 + 1 ∧
    ¬ (∃ s : ℕ,
      0 < s ∧ s ≤ 1 ∧
      CollisionR05.w 2 5 3 s =
        CollisionR05.w 2 5 3 (s - 1) + 3) :=
  PublicationIModularProfile.scoped_zero_anchor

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
        CollisionR05.w 2 9 7 (s - 1) + 3) :=
  PublicationIModularProfile.scoped_multiple_anchors

end Q20RegistryDraft

end
