module

public import Mathlib

@[expose] public section
namespace CollisionR05

/-- The bracket value at index n; in the public question b is a plus delta. -/
def w (a b d n : ℕ) : ℕ := n + a * (n / a) + b * (n / d)

/-- Test one possible quotient n/d when inverting a bracket value. -/
def decode (a b d t q : ℕ) : Option ℕ :=
  if b*q > t then none else
    let z := t - b*q
    let p := z / (2*a)
    let u := z % (2*a)
    let j := a*p+u
    if u < a ∧ j / d = q then some j else none

/-- Invert a bracket value by trying its two possible quotient candidates. -/
def inverse (a b d : ℕ) (t : ℤ) : Option ℕ :=
  if t < 0 then none else
    let v := t.toNat
    let q := v / (2*d+b)
    match decode a b d v q with
    | some j => some j
    | none => decode a b d v (q+1)

/-- An index increment j paired with the floor carry bits e and f. -/
structure Branch where
  j : ℕ
  e : Bool
  f : Bool
  deriving DecidableEq, Repr

/-- Convert a floor carry bit to its numerical value. -/
def bit (e : Bool) : ℕ := if e then 1 else 0

/-- Half-open interval of start residues realizing the specified carry. -/
def interval (m j : ℕ) (e : Bool) : ℕ × ℕ :=
  if e then (m-j%m,m) else (0,m-j%m)

/-- Number of allowed residues in the carry interval. -/
def lengthI (m j : ℕ) (e : Bool) : ℕ :=
  (interval m j e).2 - (interval m j e).1

/-- Retain an inverse and carry pair only when both residue intervals are nonempty. -/
def branch (a b d k : ℕ) (ef : Bool × Bool) : Option Branch :=
  let (e,f) := ef
  match inverse a b d ((k : ℤ) - (a : ℤ)*(bit e : ℤ) - (b : ℤ)*(bit f : ℤ)) with
  | none => none
  | some j => if 0 < lengthI a j e ∧ 0 < lengthI d j f then some ⟨j,e,f⟩ else none

/-- The retained branches drawn from the four Boolean carry pairs. -/
def branches (a b d k : ℕ) : List Branch :=
  ([(false,false),(false,true),(true,false),(true,true)] : List (Bool × Bool)).filterMap (branch a b d k)

/-- Number of compatible residue pairs for the two intervals, using the denominator gcd. -/
def weight (g x y : ℕ) (e f : Bool) : ℕ :=
  let p := x/g
  let r := x%g
  let q := y/g
  let s := y%g
  g*p*q+p*s+q*r+(if e=f then min r s else r+s-g)

/-- Sum of the compatible-residue counts for all surviving branches. -/
def count (a b d k : ℕ) : ℕ :=
  ((branches a b d k).map fun B => weight (Nat.gcd a d) (lengthI a B.j B.e) (lengthI d B.j B.f) B.e B.f).sum

end CollisionR05

namespace Q20PublicCandidate

/-- Positive parameters and coprime public denominators. -/
def Domain (a delta k : Nat) : Prop :=
  0 < a ∧ 0 < delta ∧ 0 < k ∧ Nat.gcd a delta = 1

/-- The bracket value at index n; in the public question b is a plus delta. -/
def w (a delta n : Nat) : Nat :=
  n + a * (n/a) + (a+delta) * (n/delta)

/-- Designated heap period, not a least-period assertion. -/
def H (a delta : Nat) : Nat := a*(3*delta+a)

/-- Existence of an index with the given bracket value. -/
def Image (a delta x : Nat) : Prop := ∃ n : Nat, w a delta n = x

/-- The lower endpoint and its translate by k both lie in the bracket image. -/
def Collision (a delta k x : Nat) : Prop :=
  Image a delta x ∧ Image a delta (x+k)

/-- Bounded Boolean search for membership in the bracket image. -/
def imageTest (a delta x : Nat) : Bool :=
  (List.range (x+1)).any (fun n => w a delta n == x)

/-- Boolean membership test for both ends of a shift collision. -/
def collisionTest (a delta k x : Nat) : Bool :=
  imageTest a delta x && imageTest a delta (x+k)

/-- Number of distinct lower endpoints in the half-open heap period from zero. -/
def Count (a delta k : Nat) : Nat :=
  ((List.range (H a delta)).filter (collisionTest a delta k)).length

end Q20PublicCandidate

namespace PublicationIReconstruction

/-- Number of start indices in the half-open interval admitting an index increment for the heap shift. -/
noncomputable def blockStartCount (a b d k s t : Nat) : Nat := by
  classical
  exact ((Finset.Ico s t).filter (fun n => ∃ j : Nat,
    CollisionR05.w a b d (n+j) = CollisionR05.w a b d n+k)).card

end PublicationIReconstruction

namespace PublicationIModularProfile

/-- Count up to but excluding x of residues in the half-open modular window. -/
def modularPrefix (d l u x : Nat) : Nat :=
  (x / d) * (u-l) + (min (x % d) u - l)

/-- Number of offsets in the a-block meeting both residue-window constraints. -/
def blockPopulation (a d h A E l u : Nat) : Nat :=
   modularPrefix d l u ((a*h)%d+E) - modularPrefix d l u ((a*h)%d+A)

/-- Contribution of one carry branch to the specified start-index block. -/
def branchPopulation (a d h : Nat) (B : CollisionR05.Branch) : Nat :=
   blockPopulation a d h (CollisionR05.interval a B.j B.e).1
     (CollisionR05.interval a B.j B.e).2 (CollisionR05.interval d B.j B.f).1
     (CollisionR05.interval d B.j B.f).2

end PublicationIModularProfile

end
