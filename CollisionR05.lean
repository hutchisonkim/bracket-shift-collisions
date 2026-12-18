module

public import Q20RegistrySpec
public import Mathlib

@[expose] public section
/- Arithmetic definitions and proof obligations for the collision count. -/


namespace CollisionR05

def Domain (a b d : ℕ) : Prop := 0 < a ∧ a < b ∧ 0 < d


def period (a d : ℕ) : ℕ := Nat.lcm a d
def heap (a b d : ℕ) : ℕ := w a b d (period a d)
def carry (m n j : ℕ) : ℕ := if m ≤ n % m + j % m then 1 else 0

-- Every subtraction that can be negative is performed in Int or guarded.


















def inInterval (v : ℕ) (I : ℕ × ℕ) : Prop := I.1 ≤ v ∧ v < I.2

def hit (a d n : ℕ) (B : Branch) : Prop :=
  inInterval (n%a) (interval a B.j B.e) ∧ inInterval (n%d) (interval d B.j B.f)

noncomputable def countSpec (a b d k : ℕ) : ℕ := by
  classical
  exact ((Finset.range (period a d)).filter fun n => ∃ j : ℕ, w a b d (n+j) = w a b d n+k).card

noncomputable def weightSpec (a d j : ℕ) (e f : Bool) : ℕ := by
  classical
  exact (((Finset.range a).product (Finset.range d)).filter fun rs =>
    inInterval rs.1 (interval a j e) ∧ inInterval rs.2 (interval d j f) ∧
    rs.1 % Nat.gcd a d = rs.2 % Nat.gcd a d).card

-- Exact theorem interfaces: proof obligations; deliberately not axioms.
def CarryLaw : Prop := ∀ a b d n j, Domain a b d →
  w a b d (n+j) = w a b d n+w a b d j+a*carry a n j+b*carry d n j

def AntiA : Prop := ∀ a b d x y, Domain a b d → w a b d x ≠ w a b d y+a

def InverseSoundComplete : Prop := ∀ a b d t j, Domain a b d →
  (inverse a b d t = some j ↔ (w a b d j : ℤ) = t)

def InverseNone : Prop := ∀ a b d t, Domain a b d →
  (inverse a b d t = none ↔ ¬ ∃ j : ℕ, (w a b d j : ℤ)=t)

def ExactBranches : Prop := ∀ a b d k n j, Domain a b d →
  (w a b d (n+j)=w a b d n+k ↔ ∃ B ∈ branches a b d k, B.j=j ∧ hit a d n B)

def SharpBound : Prop := ∀ a b d k, Domain a b d → (branches a b d k).length ≤ 2

def WeightCorrect : Prop := ∀ a b d j e f, Domain a b d →
  weight (Nat.gcd a d) (lengthI a j e) (lengthI d j f) e f = weightSpec a d j e f

def CountCorrect : Prop := ∀ a b d k, Domain a b d → count a b d k = countSpec a b d k

def PeriodCorrect : Prop := ∀ a b d n, Domain a b d →
  w a b d (n+period a d)=w a b d n+heap a b d

-- Arithmetic lemmas for excluding alternative targets.
theorem two_targets_excluded (W : ℤ → Prop) (a k c : ℤ)
    (h : ∀ x, W x → ¬ W (x+a)) : ¬ (W (k-c) ∧ W (k-c-a)) := by
  intro hpair
  have hv : W ((k-c-a)+a) := by
    have heq : (k-c-a)+a = k-c := by omega
    rw [heq]
    exact hpair.1
  exact h (k-c-a) hpair.2 hv

theorem inverse_residual_bound (a b d u v : ℤ)
    (ha : 0 < a) (hb : a < b) (hd : 0 < d)
    (hu : 0 ≤ u ∧ u < a) (hv : 0 ≤ v ∧ v < d) :
    -(2*d+b) < 2*v-u ∧ 2*v-u < 2*d+b := by omega



end CollisionR05

end
