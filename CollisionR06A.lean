module

public import CollisionR05

@[expose] public section
/- Proofs of soundness and completeness for the inverse decoder. -/


namespace CollisionR06A
open CollisionR05

-- Use explicit Euclidean decomposition and bound; no appeal to a guessed
-- quotient/remainder uniqueness API in the pinned Mathlib version.
theorem euclid_unique (m n q r : ℕ) (hm : 0 < m) (hr : r < m)
    (hn : n = m*q+r) : n/m = q ∧ n%m = r := by
  have hdecomp := Nat.div_add_mod n m
  have hrem := Nat.mod_lt n hm
  have hq : n/m = q := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul := Nat.mul_le_mul_left m (show n/m+1 ≤ q by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    · have hmul := Nat.mul_le_mul_left m (show q+1 ≤ n/m by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
  constructor
  · exact hq
  · rw [hq] at hdecomp
    omega

theorem div_mono_explicit (m x y : ℕ) (hm : 0 < m) (hxy : x ≤ y) :
    x/m ≤ y/m := by
  have hx := Nat.div_add_mod x m
  have hy := Nat.div_add_mod y m
  have hr := Nat.mod_lt y hm
  by_contra h
  have hmul := Nat.mul_le_mul_left m (show y/m+1 ≤ x/m by omega)
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

theorem quotient_carry (m n j : ℕ) (hm : 0 < m) :
    (n+j)/m = n/m+j/m+carry m n j := by
  have hn := Nat.div_add_mod n m
  have hj := Nat.div_add_mod j m
  have hr := Nat.mod_lt n hm
  have hu := Nat.mod_lt j hm
  unfold carry
  split
  · rename_i h
    have hrem : n%m+j%m-m < m := by omega
    have heq : n+j = m*(n/m+j/m+1)+(n%m+j%m-m) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    exact (euclid_unique m (n+j) (n/m+j/m+1) (n%m+j%m-m) hm hrem heq).1
  · rename_i h
    have hrem : n%m+j%m < m := by omega
    have heq : n+j = m*(n/m+j/m+0)+(n%m+j%m) := by
      simp only [Nat.add_zero, Nat.mul_add]
      omega
    exact (euclid_unique m (n+j) (n/m+j/m+0) (n%m+j%m) hm hrem heq).1

theorem carry_law : CarryLaw := by
  intro a b d n j h
  rcases h with ⟨ha, hab, hd⟩
  unfold w
  rw [quotient_carry a n j ha, quotient_carry d n j hd]
  ring

theorem w_strict (a b d : ℕ) (h : Domain a b d) : StrictMono (w a b d) := by
  rcases h with ⟨ha, hab, hd⟩
  intro x y hxy
  have ha' := Nat.mul_le_mul_left a (div_mono_explicit a x y ha (Nat.le_of_lt hxy))
  have hd' := Nat.mul_le_mul_left b (div_mono_explicit d x y hd (Nat.le_of_lt hxy))
  unfold w
  omega

theorem anti_a : AntiA := by
  intro a b d x y h heq
  have hm := w_strict a b d h
  rcases h with ⟨ha, hab, hd⟩
  have hxy : y < x := by
    by_contra hnot
    have hle : x ≤ y := by omega
    have hw := hm.monotone hle
    omega
  have hqa := div_mono_explicit a y x ha (Nat.le_of_lt hxy)
  have hqd := div_mono_explicit d y x hd (Nat.le_of_lt hxy)
  have hma := Nat.mul_le_mul_left a hqa
  have hmd := Nat.mul_le_mul_left b hqd
  unfold w at heq
  have ea : x/a = y/a := by
    by_contra hne
    have hh := Nat.mul_le_mul_left a (show y/a+1 ≤ x/a by omega)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega
  have ed : x/d = y/d := by
    by_contra hne
    have hh := Nat.mul_le_mul_left b (show y/d+1 ≤ x/d by omega)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega
  rw [ea, ed] at heq
  have hx : x = y+a := by omega
  have hy := Nat.div_add_mod y a
  have hrem := Nat.mod_lt y ha
  have hdecomp : x = a*(y/a+1)+y%a := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hbad := (euclid_unique a x (y/a+1) (y%a) ha hrem hdecomp).1
  omega

-- Candidate decoder contract for every quotient, preserving every guard.
theorem decode_iff (a b d t q j : ℕ) (h : Domain a b d) :
    decode a b d t q = some j ↔ w a b d j = t ∧ j/d = q := by
  rcases h with ⟨ha, hab, hd⟩
  constructor
  · intro hdec
    unfold decode at hdec
    split at hdec
    · simp at hdec
    · rename_i hz
      dsimp only at hdec
      split at hdec
      · rename_i hg
        have hj : a*((t-b*q)/(2*a))+(t-b*q)%(2*a) = j := Option.some.inj hdec
        have hr : (t-b*q)%(2*a) < a := hg.1
        have hq : j/d = q := by rw [← hj]; exact hg.2
        have hdiv := (euclid_unique a j ((t-b*q)/(2*a)) ((t-b*q)%(2*a)) ha hr hj.symm).1
        have hzdec := Nat.div_add_mod (t-b*q) (2*a)
        constructor
        · unfold w
          rw [hdiv,hq,← hj]
          -- normalize the doubled product in the decomposition
          rw [Nat.mul_assoc] at hzdec
          omega
        · exact hq
      · simp at hdec
  · rintro ⟨ht,hq⟩
    unfold w at ht
    rw [hq] at ht
    have hz : ¬ b*q > t := by omega
    have hr := Nat.mod_lt j ha
    have hj := Nat.div_add_mod j a
    have heq : t-b*q = (2*a)*(j/a)+j%a := by
      rw [Nat.mul_assoc, two_mul]
      omega
    have hu := euclid_unique (2*a) (t-b*q) (j/a) (j%a) (by omega) (by omega) heq
    unfold decode
    simp only [if_neg hz]
    rw [hu.1,hu.2]
    have hrec : a*(j/a)+j%a = j := hj
    rw [hrec]
    simp [hr,hq]

-- Locate the true quotient among the two algorithmic candidates.
theorem quotient_candidates (a b d j : ℕ) (h : Domain a b d) :
    j/d = w a b d j/(2*d+b) ∨ j/d = w a b d j/(2*d+b)+1 := by
  rcases h with ⟨ha, hab, hd⟩
  let D := 2*d+b
  let t := w a b d j
  let Q := j/d
  let q := t/D
  have hD : 0 < D := by dsimp [D]; omega
  have hu := Nat.mod_lt j ha
  have hv := Nat.mod_lt j hd
  have hj := Nat.div_add_mod j a
  have hj' := Nat.div_add_mod j d
  have ht : t+j%a = D*Q+2*(j%d) := by
    change w a b d j+j%a = (2*d+b)*(j/d)+2*(j%d)
    calc
      w a b d j+j%a = 2*j+b*(j/d) := by unfold w; omega
      _ = 2*(d*(j/d)+j%d)+b*(j/d) := by rw [hj']
      _ = (2*d+b)*(j/d)+2*(j%d) := by ring
  have htd := Nat.div_add_mod t D
  have htr := Nat.mod_lt t hD
  have hlow : q ≤ Q := by
    by_contra hh
    have hmul := Nat.mul_le_mul_left D (show Q+1 ≤ q by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    change D*q+t%D = t at htd
    dsimp [D] at hD
    have hDv : 2*(j%d) < D := by dsimp [D]; omega
    omega
  have hhigh : Q ≤ q+1 := by
    by_contra hh
    have hmul := Nat.mul_le_mul_left D (show q+2 ≤ Q by omega)
    rw [Nat.mul_add, Nat.mul_two] at hmul
    change D*q+t%D = t at htd
    have hDu : j%a < D := by dsimp [D]; omega
    omega
  change Q = q ∨ Q = q+1
  omega

theorem inverse_sound_complete : InverseSoundComplete := by
  intro a b d t j h
  have hinj := (w_strict a b d h).injective
  by_cases ht : t < 0
  · unfold inverse
    rw [if_pos ht]
    constructor
    · intro hh; cases hh
    · intro hh; omega
  · have ht' : 0 ≤ t := by omega
    have hcast : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht'
    let q := t.toNat/(2*d+b)
    unfold inverse
    rw [if_neg ht]
    change (match decode a b d t.toNat q with
      | some x => some x
      | none => decode a b d t.toNat (q+1)) = some j ↔ (w a b d j : ℤ) = t
    cases he : decode a b d t.toNat q with
    | none =>
      change decode a b d t.toNat (q+1) = some j ↔ (w a b d j : ℤ) = t
      rw [decode_iff a b d t.toNat (q+1) j h]
      constructor
      · rintro ⟨hw, _⟩; omega
      · intro hw
        have hwn : w a b d j = t.toNat := by omega
        have hc := quotient_candidates a b d j h
        rw [hwn] at hc
        rcases hc with hc | hc
        · have hb := (decode_iff a b d t.toNat q j h).2 ⟨hwn,hc⟩
          rw [he] at hb
          cases hb
        · exact ⟨hwn,hc⟩
    | some x =>
      change some x = some j ↔ (w a b d j : ℤ) = t
      have hx := (decode_iff a b d t.toNat q x h).1 he
      constructor
      · intro hj; cases hj; omega
      · intro hj
        have hw : w a b d x = w a b d j := by omega
        rw [hinj hw]

theorem inverse_none : InverseNone := by
  intro a b d t h
  constructor
  · intro hn hex
    obtain ⟨j,hj⟩ := hex
    have hs := (inverse_sound_complete a b d t j h).2 hj
    rw [hn] at hs
    cases hs
  · intro hn
    cases he : inverse a b d t with
    | none => rfl
    | some j => exact False.elim (hn ⟨j,(inverse_sound_complete a b d t j h).1 he⟩)

-- Every successful branch pins its original carry bits and target.
theorem branch_target (a b d k : ℕ) (e f : Bool) (B : Branch)
    (h : Domain a b d) (hb : branch a b d k (e,f) = some B) :
    (w a b d B.j : ℤ) = (k : ℤ)-(a : ℤ)*(bit e : ℤ)-(b : ℤ)*(bit f : ℤ) := by
  cases hi : inverse a b d ((k : ℤ)-(a : ℤ)*(bit e : ℤ)-(b : ℤ)*(bit f : ℤ)) with
  | none => simp [branch,hi] at hb
  | some j =>
    simp only [branch,hi] at hb
    split at hb
    · have he := Option.some.inj hb
      rw [← he]
      exact (inverse_sound_complete a b d _ j h).1 hi
    · simp at hb

theorem branch_exclusion (a b d k : ℕ) (f : Bool) (h : Domain a b d)
    (B C : Branch) (hb : branch a b d k (false,f) = some B)
    (hc : branch a b d k (true,f) = some C) : False := by
  have h1 := branch_target a b d k false f B h hb
  have h2 := branch_target a b d k true f C h hc
  simp [bit] at h1 h2
  exact anti_a a b d B.j C.j h (by omega)

theorem sharp_bound : SharpBound := by
  intro a b d k h
  have h0 : branch a b d k (false,false) = none ∨ branch a b d k (true,false) = none := by
    cases hb : branch a b d k (false,false) with
    | none => exact Or.inl rfl
    | some B =>
      cases hc : branch a b d k (true,false) with
      | none => exact Or.inr rfl
      | some C => exact False.elim (branch_exclusion a b d k false h B C hb hc)
  have h1 : branch a b d k (false,true) = none ∨ branch a b d k (true,true) = none := by
    cases hb : branch a b d k (false,true) with
    | none => exact Or.inl rfl
    | some B =>
      cases hc : branch a b d k (true,true) with
      | none => exact Or.inr rfl
      | some C => exact False.elim (branch_exclusion a b d k true h B C hb hc)
  cases h00 : branch a b d k (false,false) <;>
    cases h01 : branch a b d k (false,true) <;>
    cases h10 : branch a b d k (true,false) <;>
    cases h11 : branch a b d k (true,true) <;>
    simp [branches, h00, h01, h10, h11] at *

-- Concrete lower-bound witness (kernel reduction, not native_decide).
-- The upper bound still requires the branch exclusion proof.
theorem sharp_witness : (branches 3 8 5 10).length = 2 := by decide















end CollisionR06A

end
