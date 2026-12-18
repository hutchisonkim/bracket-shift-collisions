module

public import CollisionR06A

@[expose] public section
namespace CollisionRC03A

open CollisionR05 CollisionR06A

theorem interval_carry
    (m n j : ℕ) (e : Bool) (hm : 0 < m) :
    inInterval (n % m) (interval m j e) ↔
      carry m n j = bit e := by
  have hn := Nat.mod_lt n hm
  have hj := Nat.mod_lt j hm
  by_cases hc : m ≤ n % m + j % m <;>
    cases e <;>
    simp [inInterval, interval, carry, bit, hc] <;>
    omega

theorem positive_length
    (m j v : ℕ) (e : Bool)
    (hh : inInterval v (interval m j e)) :
    0 < lengthI m j e := by
  unfold inInterval at hh
  unfold lengthI
  omega

theorem mem_branches_iff
    (a b d k : ℕ) (B : Branch) :
    B ∈ branches a b d k ↔
      ∃ e f : Bool, branch a b d k (e,f) = some B := by
  unfold branches
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨e,f⟩, _, hb⟩
    exact ⟨e,f,hb⟩
  · rintro ⟨e,f,hb⟩
    refine ⟨(e,f), ?_, hb⟩
    cases e <;> cases f <;> simp

theorem branch_bits
    (a b d k : ℕ) (e f : Bool) (B : Branch)
    (hb : branch a b d k (e,f) = some B) :
    B.e = e ∧ B.f = f := by
  cases hi : inverse a b d
      ((k : ℤ) - (a : ℤ)*(bit e : ℤ) -
        (b : ℤ)*(bit f : ℤ)) with
  | none =>
    simp [branch, hi] at hb
  | some j =>
    simp only [branch, hi] at hb
    split at hb
    · have he := Option.some.inj hb
      rw [← he]
      exact ⟨rfl,rfl⟩
    · simp at hb

theorem exact_branches : ExactBranches := by
  intro a b d k n j h
  have hc := carry_law a b d n j h
  constructor
  · intro hw
    let e : Bool := decide (a ≤ n % a + j % a)
    let f : Bool := decide (d ≤ n % d + j % d)

    have he : carry a n j = bit e := by
      by_cases h' : a ≤ n % a + j % a <;>
        simp [e, carry, bit, h']

    have hf : carry d n j = bit f := by
      by_cases h' : d ≤ n % d + j % d <;>
        simp [f, carry, bit, h']

    have haHit :
        inInterval (n % a) (interval a j e) :=
      (interval_carry a n j e h.1).2 he

    have hdHit :
        inInterval (n % d) (interval d j f) :=
      (interval_carry d n j f h.2.2).2 hf

    have hla := positive_length a j (n % a) e haHit
    have hld := positive_length d j (n % d) f hdHit

    rw [he,hf] at hc

    have hsum :
        w a b d j + a*bit e + b*bit f = k := by
      omega

    have hsumZ :
        (w a b d j : ℤ) +
          (a : ℤ)*(bit e : ℤ) +
          (b : ℤ)*(bit f : ℤ) = (k : ℤ) := by
      exact_mod_cast hsum

    have ht :
        (w a b d j : ℤ) =
          (k : ℤ) - (a : ℤ)*(bit e : ℤ) -
            (b : ℤ)*(bit f : ℤ) := by
      omega

    have hi : inverse a b d
        ((k : ℤ) - (a : ℤ)*(bit e : ℤ) -
          (b : ℤ)*(bit f : ℤ)) = some j :=
      (inverse_sound_complete a b d _ j h).2 ht

    have hb :
        branch a b d k (e,f) = some ⟨j,e,f⟩ := by
      simp [branch, hi, hla, hld]

    refine ⟨⟨j,e,f⟩, ?_, rfl, ?_⟩
    · exact (mem_branches_iff a b d k _).2 ⟨e,f,hb⟩
    · exact ⟨haHit,hdHit⟩

  · rintro ⟨B,hB,hj,hHit⟩

    obtain ⟨e,f,hb⟩ :=
      (mem_branches_iff a b d k B).1 hB

    obtain ⟨he,hf⟩ := branch_bits a b d k e f B hb

    have ht := branch_target a b d k e f B h hb

    rw [← he, ← hf, hj] at ht

    have hsumZ :
        (w a b d j : ℤ) +
          (a : ℤ)*(bit B.e : ℤ) +
          (b : ℤ)*(bit B.f : ℤ) = (k : ℤ) := by
      omega

    have hsum :
        w a b d j + a*bit B.e + b*bit B.f = k := by
      exact_mod_cast hsumZ

    have hca :=
      (interval_carry a n B.j B.e h.1).1 hHit.1

    have hcd :=
      (interval_carry d n B.j B.f h.2.2).1 hHit.2

    rw [hj] at hca hcd
    rw [hca,hcd] at hc
    omega

theorem hit_unique
    (a b d k n : ℕ) (B C : Branch)
    (h : Domain a b d)
    (hB : B ∈ branches a b d k)
    (hC : C ∈ branches a b d k)
    (hBh : hit a d n B)
    (hCh : hit a d n C) :
    B = C := by
  have hwB := (exact_branches a b d k n B.j h).2
    ⟨B,hB,rfl,hBh⟩

  have hwC := (exact_branches a b d k n C.j h).2
    ⟨C,hC,rfl,hCh⟩

  have hn : n+B.j = n+C.j :=
    (w_strict a b d h).injective (hwB.trans hwC.symm)

  have hj : B.j = C.j := by omega

  have hbe :=
    (interval_carry a n B.j B.e h.1).1 hBh.1

  have hce :=
    (interval_carry a n C.j C.e h.1).1 hCh.1

  have hbf :=
    (interval_carry d n B.j B.f h.2.2).1 hBh.2

  have hcf :=
    (interval_carry d n C.j C.f h.2.2).1 hCh.2

  rw [hj] at hbe hbf

  have hbi : Function.Injective bit := by
    intro x y hxy
    cases x <;> cases y <;> simp_all [bit]

  have he : B.e = C.e :=
    hbi (hbe.symm.trans hce)

  have hf : B.f = C.f :=
    hbi (hbf.symm.trans hcf)

  cases B
  cases C
  simp_all

theorem period_correct : PeriodCorrect := by
  intro a b d n h

  have hLa : a ∣ period a d := by
    unfold period
    first
    | exact Nat.dvd_lcm_left a d
    | exact Nat.dvd_lcm_left
    | exact?

  have hLd : d ∣ period a d := by
    unfold period
    first
    | exact Nat.dvd_lcm_right a d
    | exact Nat.dvd_lcm_right
    | exact?

  have hma : period a d % a = 0 :=
    Nat.mod_eq_zero_of_dvd hLa

  have hmd : period a d % d = 0 :=
    Nat.mod_eq_zero_of_dvd hLd

  have hra := Nat.mod_lt n h.1
  have hrd := Nat.mod_lt n h.2.2

  have hca : carry a n (period a d) = 0 := by
    simp [carry, hma, not_le.mpr hra]

  have hcd : carry d n (period a d) = 0 := by
    simp [carry, hmd, not_le.mpr hrd]

  have hc := carry_law a b d n (period a d) h
  rw [hca,hcd] at hc
  simpa [heap] using hc









end CollisionRC03A

end
