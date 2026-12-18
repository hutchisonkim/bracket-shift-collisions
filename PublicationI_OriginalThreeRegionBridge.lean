module

public import PublicationI_ModularProfile

@[expose] public section
namespace PublicationIModularProfile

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
      (branchPopulation a d h)).sum = regionCount) := by

  classical
  dsimp only

  let t := d - a
  let Q := a * (h + 1)
  let ρ := Q % d

  let C := fun n : ℕ =>
    ∃ j : ℕ,
      CollisionR05.w a (a + d) d (n + j) =
        CollisionR05.w a (a + d) d n + d

  have ha : 0 < a := hd.1
  have hdpos : 0 < d := hd.2.1

  have ht : 0 < t := by
    dsimp [t]
    omega

  have hta : t < a := by
    dsimp [t]
    omega

  have htd : t < d := by omega

  have hsum : d = a + t := by
    dsimp [t]
    omega

  have hdt : d - t = a := by omega

  have hρ : ρ < d :=
    Nat.mod_lt _ hdpos

  have hQ : Q = a * h + a := by
    simp [Q, Nat.mul_add]

  have hQ2 : a * (h + 2) = Q + a := by
    rw [hQ]
    simp only [Nat.mul_add]
    omega

  -- S1.1: exact general-domain binding.

  have hDomain :
      CollisionR05.Domain a (a + d) d := by
    unfold CollisionR05.Domain
    exact ⟨ha, by omega, hdpos⟩

  have hinv :
      CollisionR05.InverseSoundComplete :=
    CollisionR06A.inverse_sound_complete

  have hexact :
      CollisionR05.ExactBranches :=
    CollisionRC03A.exact_branches

  -- S1.2: inverse targets.

  have hwsmall (j : ℕ) (hj : j < a) :
      CollisionR05.w a (a + d) d j = j := by
    have hjd : j < d := by omega
    simp [CollisionR05.w,
      Nat.div_eq_of_lt hj,
      Nat.div_eq_of_lt hjd]

  have hwlarge (j : ℕ) (hj : a ≤ j) :
      2 * a ≤ CollisionR05.w a (a + d) d j := by
    have hquot : 1 ≤ j / a :=
      (Nat.le_div_iff_mul_le ha).mpr
        (by simpa using hj)
    have hmul := Nat.mul_le_mul_left a hquot
    simp only [Nat.mul_one] at hmul
    unfold CollisionR05.w
    omega

  have hnotinv
      (v : ℤ)
      (hv : ∀ j : ℕ,
        (CollisionR05.w a (a + d) d j : ℤ) ≠ v) :
      CollisionR05.inverse a (a + d) d v = none := by
    cases he :
        CollisionR05.inverse a (a + d) d v with
    | none => rfl
    | some j =>
        exact False.elim
          (hv j
            ((hinv a (a + d) d v j hDomain).mp he))

  have hinv00 :
      CollisionR05.inverse a (a + d) d (d : ℤ) =
        none := by
    apply hnotinv
    intro j hj
    by_cases hja : j < a
    · have hw := hwsmall j hja
      omega
    · have hw := hwlarge j (by omega)
      omega

  have hinv01 :
      CollisionR05.inverse a (a + d) d (-(a : ℤ)) =
        none := by
    apply hnotinv
    intro j hj
    omega

  have hinv11 :
      CollisionR05.inverse a (a + d) d
        (-(2 * (a : ℤ))) = none := by
    apply hnotinv
    intro j hj
    omega

  -- Correction B: explicit coercion congruence.

  have hinv10 :
      CollisionR05.inverse a (a + d) d (t : ℤ) =
        some t := by
    apply
      (hinv a (a + d) d (t : ℤ) t hDomain).mpr
    exact congrArg
      (fun u : ℕ => (u : ℤ))
      (hwsmall t hta)

  have htarget01 :
      (d : ℤ) - ((a + d : ℕ) : ℤ) =
        -(a : ℤ) := by
    push_cast
    omega

  have htarget10 :
      (d : ℤ) - (a : ℤ) = (t : ℤ) := by
    dsimp [t]
    omega

  have htarget11 :
      (d : ℤ) - (a : ℤ) -
        ((a + d : ℕ) : ℤ) =
          -(2 * (a : ℤ)) := by
    push_cast
    omega

  have htarget01' :
      (d : ℤ) - ((a : ℤ) + (d : ℤ)) =
        -(a : ℤ) := by omega

  have htarget11' :
      (d : ℤ) - (a : ℤ) -
        ((a : ℤ) + (d : ℤ)) =
          -(2 * (a : ℤ)) := by omega

  -- S1.3: singleton branch and interval endpoints.

  have hlenA :
      CollisionR05.lengthI a t true = t := by
    simp [CollisionR05.lengthI,
      CollisionR05.interval,
      Nat.mod_eq_of_lt hta] <;> omega

  have hlenD :
      CollisionR05.lengthI d t false = a := by
    simp [CollisionR05.lengthI,
      CollisionR05.interval,
      Nat.mod_eq_of_lt htd, hdt]

  have hbranch00 :
      CollisionR05.branch a (a + d) d d
        (false, false) = none := by
    simp [CollisionR05.branch,
      CollisionR05.bit, hinv00]

  have hbranch01 :
      CollisionR05.branch a (a + d) d d
        (false, true) = none := by
    simp [CollisionR05.branch,
      CollisionR05.bit,
      htarget01, htarget01', hinv01]

  have hbranch10 :
      CollisionR05.branch a (a + d) d d
        (true, false) =
          some (⟨t, true, false⟩ :
            CollisionR05.Branch) := by
    simp [CollisionR05.branch,
      CollisionR05.bit, htarget10, hinv10,
      hlenA, hlenD, ht, ha]

  have hbranch11 :
      CollisionR05.branch a (a + d) d d
        (true, true) = none := by
    simp [CollisionR05.branch,
      CollisionR05.bit,
      htarget11, htarget11', hinv11]

  have hbranches :
      CollisionR05.branches a (a + d) d d =
        [⟨t, true, false⟩] := by
    simp [CollisionR05.branches,
      hbranch00, hbranch01,
      hbranch10, hbranch11]

  have hhit (n : ℕ) :
      CollisionR05.hit a d n
        (⟨t, true, false⟩ : CollisionR05.Branch) ↔
      a - t ≤ n % a ∧ n % d < a := by
    simp [CollisionR05.hit,
      CollisionR05.inInterval,
      CollisionR05.interval,
      Nat.mod_eq_of_lt hta,
      Nat.mod_eq_of_lt htd,
      Nat.mod_lt n ha, hdt]

  -- S1.4: Correction A.
  -- Retain exact collision-partner displacement.

  have hpartner (n j : ℕ) :
      (CollisionR05.w a (a + d) d (n + j) =
        CollisionR05.w a (a + d) d n + d) ↔
      j = t ∧
        a - t ≤ n % a ∧
        n % d < a := by

    constructor

    · intro hj
      obtain ⟨B, hB, hjB, hBhit⟩ :=
        (hexact a (a + d) d d n j hDomain).mp hj
      rw [hbranches] at hB

      have hBeq :
          B = (⟨t, true, false⟩ :
            CollisionR05.Branch) := by
        simpa using hB

      subst B
      exact ⟨hjB.symm, (hhit n).mp hBhit⟩

    · rintro ⟨hj, hn⟩
      subst j

      apply
        (hexact a (a + d) d d n t hDomain).mpr

      refine ⟨⟨t, true, false⟩, ?_, rfl, ?_⟩

      · rw [hbranches]
        simp

      · exact (hhit n).mpr hn

  have hpoint (n : ℕ) :
      C n ↔
        a - t ≤ n % a ∧ n % d < a := by

    change
      (∃ j : ℕ,
        CollisionR05.w a (a + d) d (n + j) =
          CollisionR05.w a (a + d) d n + d) ↔
        a - t ≤ n % a ∧ n % d < a

    constructor

    · rintro ⟨j, hj⟩
      exact ((hpartner n j).mp hj).2

    · intro hn
      exact ⟨t, (hpartner n t).mpr ⟨rfl, hn⟩⟩

  -- Quotient arithmetic helper.

  have hdiv
      (m y q : ℕ)
      (hm : 0 < m)
      (hl : m * q ≤ y)
      (hu : y < m * (q + 1)) :
      y / m = q := by

    have hL : q ≤ y / m :=
      (Nat.le_div_iff_mul_le hm).mpr
        (by simpa [Nat.mul_comm] using hl)

    have hU : y / m < q + 1 :=
      (Nat.div_lt_iff_lt_mul hm).mpr
        (by simpa [Nat.mul_comm] using hu)

    omega

  -- B1: right-anchor modular phase.
  -- Correction C: explicit modular equalities.

  have hphase
      (n x : ℕ)
      (hn : n + (x + 1) = Q)
      (hx : x < t) :
      n % d < a ↔
        ρ - a ≤ x ∧ x < ρ := by

    let z := n % d
    let S := z + (x + 1)

    have hz : z < d :=
      Nat.mod_lt _ hdpos

    have hxd : x + 1 < d := by omega

    have hmod : ρ = S % d := by
      calc
        ρ = (n + (x + 1)) % d :=
          congrArg (fun u : ℕ => u % d) hn.symm

        _ = (n % d + (x + 1) % d) % d :=
          Nat.add_mod n (x + 1) d

        _ = S % d := by
          simp only [S, z, Nat.mod_eq_of_lt hxd]

    change z < a ↔ ρ - a ≤ x ∧ x < ρ

    by_cases hS : S < d

    · have he : ρ = S :=
        hmod.trans (Nat.mod_eq_of_lt hS)

      dsimp [S] at he
      omega

    · have hrem : S - d < d := by
        dsimp [S]
        omega

      have hdecomp : S = d + (S - d) := by
        omega

      have hsub : S % d = S - d := by
        calc
          S % d = (d + (S - d)) % d :=
            congrArg
              (fun u : ℕ => u % d) hdecomp

          _ = (d % d + (S - d) % d) % d :=
            Nat.add_mod d (S - d) d

          _ = S - d := by
            simp only [
              Nat.mod_self,
              zero_add,
              Nat.mod_eq_of_lt hrem]

      have he : ρ = S - d :=
        hmod.trans hsub

      dsimp [S] at hS he
      omega

  -- B2: exact collision-start correspondence.

  have hstarts :
      ∀ n : ℕ, a * h ≤ n → n < Q →
        (C n ↔
          Q - 1 - n ∈
            Finset.Ico (ρ - a) (min t ρ)) := by

    intro n hnlo hnhi
    let x := Q - 1 - n

    have hxQ : n + (x + 1) = Q := by
      dsimp [x]
      omega

    have hquot : n / a = h :=
      hdiv a n h ha hnlo hnhi

    have hrem : n % a = n - a * h := by
      have he := Nat.mod_add_div n a
      rw [hquot] at he
      omega

    have hxiff :
        a - t ≤ n % a ↔ x < t := by
      rw [hrem]
      dsimp [x]
      omega

    change C n ↔
      x ∈ Finset.Ico (ρ - a) (min t ρ)

    rw [hpoint n, Finset.mem_Ico]
    constructor

    · rintro ⟨haR, hdR⟩
      have hx := hxiff.mp haR
      obtain ⟨hl, hu⟩ :=
        (hphase n x hxQ hx).mp hdR
      exact ⟨hl, lt_min_iff.mpr ⟨hx, hu⟩⟩

    · intro hh

      have hx : x < t :=
        lt_of_lt_of_le hh.2 (min_le_left _ _)

      have hu : x < ρ :=
        lt_of_lt_of_le hh.2 (min_le_right _ _)

      exact
        ⟨hxiff.mpr hx,
          (hphase n x hxQ hx).mpr ⟨hh.1, hu⟩⟩

  -- S2 + B3: actual distinct-start cardinality.

  have hcard :
      PublicationIReconstruction.blockStartCount a (a + d) d d
        (a * h) (a * h + a) =
          min t ρ - (ρ - a) := by

    unfold PublicationIReconstruction.blockStartCount
    rw [← hQ]

    change
      ((Finset.Ico (a * h) Q).filter C).card =
        min t ρ - (ρ - a)

    calc
      ((Finset.Ico (a * h) Q).filter C).card =
        (Finset.Ico (ρ - a) (min t ρ)).card := by

        refine Finset.card_bij
          (fun n _ => Q - 1 - n) ?_ ?_ ?_

        · intro n hn
          have hmem := Finset.mem_filter.mp hn
          have hb := Finset.mem_Ico.mp hmem.1
          exact
            (hstarts n hb.1 hb.2).mp hmem.2

        · intro n₁ hn₁ n₂ hn₂ he

          have hb₁ :=
            Finset.mem_Ico.mp
              (Finset.mem_filter.mp hn₁).1

          have hb₂ :=
            Finset.mem_Ico.mp
              (Finset.mem_filter.mp hn₂).1

          omega

        · intro x hx

          have hmem := Finset.mem_Ico.mp hx

          have hxt : x < t :=
            lt_of_lt_of_le
              hmem.2 (min_le_left _ _)

          let n := Q - 1 - x

          have hnlo : a * h ≤ n := by
            dsimp [n]
            omega

          have hnhi : n < Q := by
            dsimp [n]
            omega

          have hnx : Q - 1 - n = x := by
            dsimp [n]
            omega

          have hnC : C n := by
            apply (hstarts n hnlo hnhi).mpr
            rw [hnx]
            exact hx

          refine ⟨n, ?_, hnx⟩

          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr
              ⟨hnlo, hnhi⟩, hnC⟩

      _ = min t ρ - (ρ - a) := by
        simp

  -- A1: unique anchor and actual gap sizes.

  have hanchor :
      ∀ n : ℕ, a * h ≤ n → n < Q →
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
              (if s = Q then a + 1 else 1)) := by

    intro n hnlo hnhi hnC

    obtain ⟨haR, hdR⟩ :=
      (hpoint n).mp hnC

    have hquot : n / a = h :=
      hdiv a n h ha hnlo hnhi

    have hrem : n % a = n - a * h := by
      have he := Nat.mod_add_div n a
      rw [hquot] at he
      omega

    have hreach : Q ≤ n + t := by
      rw [hrem] at haR
      omega

    have hend : n + t < Q + a := by
      omega

    have hunique :
        ∀ q : ℕ,
          (n < a * q ∧ a * q ≤ n + t) ↔
            q = h + 1 := by

      intro q
      constructor

      · intro hc

        have hlow : h < q := by
          by_contra hnq
          have hm := Nat.mul_le_mul_left a
            (show q ≤ h by omega)
          omega

        have hhigh : q < h + 2 := by
          by_contra hnq
          have hm := Nat.mul_le_mul_left a
            (show h + 2 ≤ q by omega)
          omega

        omega

      · intro hq
        subst q
        exact ⟨hnhi, hreach⟩

    let p := n / d
    let z := n % d

    have hz : z < a := hdR

    have hdec : n = d * p + z := by
      dsimp [p, z]
      have he := Nat.mod_add_div n d
      omega

    have hprev : d * p ≤ n := by
      omega

    have hnext : n + t < d * (p + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega

    have hnod :
        ∀ q : ℕ,
          ¬ (n < d * q ∧ d * q ≤ n + t) := by

      intro q hc
      by_cases hqp : q ≤ p

      · have hm := Nat.mul_le_mul_left d hqp
        omega

      · have hm := Nat.mul_le_mul_left d
          (show p + 1 ≤ q by omega)
        omega

    refine
      ⟨hnhi, hreach, hend,
        hunique, hnod, ?_⟩

    intro s hs₁ hs₂

    have hdL : (s - 1) / d = p :=
      hdiv d (s - 1) p hdpos
        (by omega) (by omega)

    have hdR' : s / d = p :=
      hdiv d s p hdpos
        (by omega) (by omega)

    by_cases hsQ : s = Q

    · have haL : (s - 1) / a = h :=
        hdiv a (s - 1) h ha
          (by omega) (by omega)

      have hsQL : Q ≤ s := Nat.le_of_eq hsQ.symm
      have hsQU : s < a * (h + 1 + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        change s < Q + a
        exact lt_of_le_of_lt hs₂ hend
      have haR' : s / a = h + 1 :=
        hdiv a s (h + 1) ha hsQL hsQU

      simp only [CollisionR05.w,
        haL, haR', hdL, hdR',
        if_pos hsQ, Nat.mul_add, Nat.mul_one]

      omega

    · by_cases hsBefore : s < Q

      · have haL : (s - 1) / a = h :=
          hdiv a (s - 1) h ha
            (by omega) (by omega)

        have haR' : s / a = h :=
          hdiv a s h ha
            (by omega) (by omega)

        simp only [CollisionR05.w,
          haL, haR', hdL, hdR',
          if_neg hsQ]

        omega

      · have hsQA : Q < s := by omega
        have hsQL : Q ≤ s := Nat.le_of_lt hsQA
        have hsPrevL : Q ≤ s - 1 := by omega
        have hsQU : s < a * (h + 1 + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          change s < Q + a
          exact lt_of_le_of_lt hs₂ hend
        have hsPrevU : s - 1 < a * (h + 1 + 1) :=
          lt_of_le_of_lt (Nat.sub_le s 1) hsQU
        have haL : (s - 1) / a = h + 1 :=
          hdiv a (s - 1) (h + 1) ha hsPrevL hsPrevU

        have haR' : s / a = h + 1 :=
          hdiv a s (h + 1) ha hsQL hsQU

        simp only [CollisionR05.w,
          haL, haR', hdL, hdR',
          if_neg hsQ]

        omega

  -- B4: exact three-region arithmetic.

  have hregions :
      PublicationIReconstruction.blockStartCount a (a + d) d d
        (a * h) (a * h + a) =
        if ρ ≤ t then ρ
        else if ρ < a then t
        else d - ρ := by

    rw [hcard]
    by_cases h₁ : ρ ≤ t

    · have hz : ρ - a = 0 := by omega
      simp [h₁, min_eq_right h₁, hz]

    · by_cases h₂ : ρ < a

      · have hm : min t ρ = t :=
          min_eq_left (by omega)

        have hz : ρ - a = 0 := by omega
        simp [h₁, h₂, hm, hz]

      · have hm : min t ρ = t :=
          min_eq_left (by omega)

        simp only [if_neg h₁, if_neg h₂, hm]
        omega

  -- S2: existing generalized-profile theorem.

  have hgeneral :=
    public_block_profile a d d h hd

  have hgeneralRegions :
      ((CollisionR05.branches a (a + d) d d).map
        (branchPopulation a d h)).sum =
        if ρ ≤ t then ρ
        else if ρ < a then t
        else d - ρ :=
    hgeneral.symm.trans hregions

  exact
    ⟨hstarts, hanchor,
      hregions, hgeneralRegions⟩

end PublicationIModularProfile
end
