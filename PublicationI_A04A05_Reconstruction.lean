module

public import CollisionRC04FinalR1

@[expose] public section
-- Reconstruction and correctness of the public collision predicates.
namespace Q20PublicCandidate





def P (a delta : Nat) : Nat := a*delta







-- Reference-only computation, never an admitted expression operator.






def IndexCount (a delta k : Nat) : Nat :=
  ((List.range (P a delta)).filter
    (fun n => imageTest a delta (w a delta n+k))).length

-- Public mathematical obligations. These propositions are not assumed axioms.
def Bridges : Prop := ∀ a delta k, Domain a delta k →
  0 < P a delta ∧ 0 < H a delta ∧
  (∀ n m, n < m → w a delta n < w a delta m) ∧
  (∀ n, n ≤ w a delta n) ∧
  (∀ x, imageTest a delta x = true ↔ Image a delta x) ∧
  (∀ x, collisionTest a delta k x = true ↔ Collision a delta k x) ∧
  (∀ n, w a delta (n+P a delta) = w a delta n+H a delta) ∧
  (∀ n, n < P a delta ↔ w a delta n < H a delta) ∧
  (∀ x, Image a delta (x+H a delta) ↔ Image a delta x) ∧
  (∀ x, Collision a delta k (x+H a delta) ↔ Collision a delta k x) ∧
  Count a delta k = IndexCount a delta k ∧
  (0 < Count a delta k ↔ ∃ x : Nat, Collision a delta k x)


end Q20PublicCandidate

namespace Q20PublicCandidate

-- Basic bounds for the bracket value.

 theorem w_lower (a d n : Nat) : n ≤ w a d n := by
  unfold w
  exact Nat.le_trans (Nat.le_add_right n _) (Nat.le_add_right _ _)

 theorem w_strict (a d n m : Nat) (h : n < m) : w a d n < w a d m := by
  have mono (c : Nat) : n / c ≤ m / c := by
    cases c with
    | zero => simp
    | succ c =>
      exact (Nat.le_div_iff_mul_le (Nat.succ_pos c)).2
        (Nat.le_trans (Nat.div_mul_le_self n (Nat.succ c)) (Nat.le_of_lt h))
  have h1 : n / a ≤ m / a := mono a
  have h2 : n / d ≤ m / d := mono d
  have h3 := Nat.mul_le_mul_left a h1
  have h4 := Nat.mul_le_mul_left (a+d) h2
  unfold w
  calc
    _ < m + a * (n/a) + (a+d) * (n/d) :=
      Nat.add_lt_add_right (Nat.add_lt_add_right h _) _
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left h3 m) h4

 theorem image_test_iff (a d x : Nat) : imageTest a d x = true ↔ Image a d x := by
  unfold imageTest Image
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    have hl := w_lower a d n
    rw [hn] at hl
    exact ⟨n, Nat.lt_succ_of_le hl, hn⟩

 theorem collision_test_iff (a d k x : Nat) :
    collisionTest a d k x = true ↔ Collision a d k x := by
  simp [collisionTest, Collision, image_test_iff]

 theorem w_period (a d n : Nat) (ha : 0 < a) (hd : 0 < d) :
    w a d (n+P a d) = w a d n+H a d := by
  have h1 : (n+a*d)/a = n/a+d := Nat.add_mul_div_left n d ha
  have h2 : (n+a*d)/d = n/d+a := Nat.add_mul_div_right n a hd
  have ht : 3*d = d+d+d := by
    change (Nat.succ (Nat.succ (Nat.succ 0))) * d = d+d+d
    simp only [Nat.succ_mul, Nat.zero_mul, Nat.zero_add]
  simp only [w, P, H, h1, h2, ht, Nat.mul_add, Nat.add_mul, Nat.mul_comm d a]
  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.mul_comm]

 theorem w_zero (a d : Nat) : w a d 0 = 0 := by simp [w]

 theorem w_at_period (a d : Nat) (ha : 0 < a) (hd : 0 < d) :
    w a d (P a d) = H a d := by
  simpa [w_zero] using w_period a d 0 ha hd

 theorem index_period_iff (a d n : Nat) (ha : 0 < a) (hd : 0 < d) :
    n < P a d ↔ w a d n < H a d := by
  have hw := w_at_period a d ha hd
  constructor
  · intro h
    simpa [hw] using w_strict a d n (P a d) h
  · intro h
    by_cases hn : n < P a d
    · exact hn
    · have hh : P a d ≤ n := Nat.le_of_not_lt hn
      rcases Nat.eq_or_lt_of_le hh with he | he
      · rw [← he, hw] at h
        exact False.elim (Nat.lt_irrefl _ h)
      · have hh' := w_strict a d (P a d) n he
        rw [hw] at hh'
        exact False.elim (Nat.lt_asymm h hh')

 theorem image_period_iff (a d x : Nat) (ha : 0 < a) (hd : 0 < d) :
    Image a d (x+H a d) ↔ Image a d x := by
  constructor
  · rintro ⟨m, hm⟩
    have hmp : P a d ≤ m := by
      by_cases hh : P a d ≤ m
      · exact hh
      · have h := (index_period_iff a d m ha hd).mp (Nat.lt_of_not_ge hh)
        rw [hm] at h
        exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left (H a d) x) h)
    have he : m-P a d+P a d = m := Nat.sub_add_cancel hmp
    have hw := w_period a d (m-P a d) ha hd
    rw [he, hm] at hw
    exact ⟨m-P a d, (Nat.add_right_cancel hw).symm⟩
  · rintro ⟨n, hn⟩
    exact ⟨n+P a d, by rw [w_period a d n ha hd, hn]⟩

 theorem collision_period_iff (a d k x : Nat) (ha : 0 < a) (hd : 0 < d) :
    Collision a d k (x+H a d) ↔ Collision a d k x := by
  unfold Collision
  have he : x+H a d+k = x+k+H a d := by
    calc
      x+H a d+k = x+(H a d+k) := Nat.add_assoc _ _ _
      _ = x+(k+H a d) := congrArg (fun z => x+z) (Nat.add_comm _ _)
      _ = x+k+H a d := (Nat.add_assoc _ _ _).symm
  rw [he, image_period_iff a d x ha hd, image_period_iff a d (x+k) ha hd]

 def prefixCount (p : Nat → Bool) (n : Nat) : Nat := ((List.range n).filter p).length

 theorem prefix_step (p : Nat → Bool) (n : Nat) :
    prefixCount p (n+1) = prefixCount p n + (if p n then 1 else 0) := by
  unfold prefixCount
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : p n <;> simp [h]

 theorem prefix_gap (p : Nat → Bool) (s t : Nat)
    (h : ∀ x, s ≤ x → x < s+t → p x = false) :
    prefixCount p (s+t) = prefixCount p s := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h0 : ∀ x, s ≤ x → x < s+t → p x = false := by
      intro x hx hx'
      exact h x hx (Nat.lt_trans hx' (Nat.lt_succ_self (s+t)))
    have h1 := h (s+t) (Nat.le_add_right s t) (Nat.lt_succ_self (s+t))
    rw [show s+(t+1) = s+t+1 by rfl, prefix_step, h1, ih h0]
    simp

 theorem no_image_gap (a d n x : Nat) (hl : w a d n < x)
    (hr : x < w a d (n+1)) : ¬ Image a d x := by
  rintro ⟨m, hm⟩
  by_cases h : m ≤ n
  · rcases Nat.eq_or_lt_of_le h with he | he
    · subst m
      rw [hm] at hl
      exact Nat.lt_irrefl _ hl
    · have hh := w_strict a d m n he
      rw [hm] at hh
      exact Nat.lt_asymm hl hh
  · have hh : n+1 ≤ m := Nat.succ_le_of_lt (Nat.lt_of_not_ge h)
    rcases Nat.eq_or_lt_of_le hh with he | he
    · rw [← he] at hm
      rw [hm] at hr
      exact Nat.lt_irrefl _ hr
    · have hh' := w_strict a d (n+1) m he
      rw [hm] at hh'
      exact Nat.lt_asymm hr hh'

 theorem prefix_index (a d k n : Nat) :
    prefixCount (collisionTest a d k) (w a d n) =
    prefixCount (fun i => imageTest a d (w a d i+k)) n := by
  induction n with
  | zero => simp [w_zero, prefixCount]
  | succ n ih =>
    have hlt := w_strict a d n (n+1) (Nat.lt_succ_self n)
    let s := w a d n+1
    let t := w a d (n+1)-s
    have hs : s+t = w a d (n+1) := Nat.add_sub_of_le (Nat.succ_le_of_lt hlt)
    have hg : ∀ x, s ≤ x → x < s+t → collisionTest a d k x = false := by
      intro x hx hx'
      rw [hs] at hx'
      have hn := no_image_gap a d n x (Nat.lt_of_succ_le hx) hx'
      cases he : collisionTest a d k x with
      | false => rfl
      | true => exact False.elim (hn ((collision_test_iff a d k x).mp he).1)
    have hgap := prefix_gap (collisionTest a d k) s t hg
    rw [hs] at hgap
    change prefixCount (collisionTest a d k) (w a d (n+1)) = _
    rw [hgap]
    dsimp [s]
    rw [prefix_step, prefix_step, ih]
    have him : imageTest a d (w a d n) = true :=
      (image_test_iff a d (w a d n)).mpr ⟨n,rfl⟩
    simp [collisionTest, him]

 theorem count_index (a d k : Nat) (ha : 0 < a) (hd : 0 < d) :
    Count a d k = IndexCount a d k := by
  have h := prefix_index a d k (P a d)
  rw [w_at_period a d ha hd] at h
  exact h

 theorem prefix_positive (p : Nat → Bool) (n : Nat) :
    0 < prefixCount p n ↔ ∃ x, x < n ∧ p x = true := by
  induction n with
  | zero => simp [prefixCount]
  | succ n ih =>
    rw [prefix_step]
    constructor
    · intro h
      by_cases hp : p n = true
      · exact ⟨n, Nat.lt_succ_self n, hp⟩
      · have hf : p n = false := by cases h' : p n <;> simp_all
        rw [hf] at h
        have hpos : 0 < prefixCount p n := by simpa using h
        obtain ⟨x,hx,ht⟩ := ih.mp hpos
        exact ⟨x,Nat.lt_trans hx (Nat.lt_succ_self n),ht⟩
    · rintro ⟨x,hx,ht⟩
      by_cases he : x = n
      · subst x
        simp [ht]
      · have hxn : x < n := (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx)).resolve_left he
        have hpos := ih.mpr ⟨x,hxn,ht⟩
        exact Nat.lt_of_lt_of_le hpos (Nat.le_add_right _ _)

 theorem collision_reduce (a d k x : Nat) (ha : 0 < a) (hd : 0 < d)
    (hh : 0 < H a d) (hc : Collision a d k x) :
    ∃ r, r < H a d ∧ Collision a d k r := by
  revert hc
  refine Nat.strongRecOn x ?_
  intro x ih hc
  by_cases hx : x < H a d
  · exact ⟨x,hx,hc⟩
  · have hle : H a d ≤ x := Nat.le_of_not_lt hx
    have he : x-H a d+H a d = x := Nat.sub_add_cancel hle
    have hr := (collision_period_iff a d k (x-H a d) ha hd).mp (by simpa only [he] using hc)
    exact ih (x-H a d) (Nat.sub_lt (Nat.lt_of_lt_of_le hh hle) hh) hr

 theorem count_positive (a d k : Nat) (ha : 0 < a) (hd : 0 < d)
    (hh : 0 < H a d) : 0 < Count a d k ↔ ∃ x, Collision a d k x := by
  change 0 < prefixCount (collisionTest a d k) (H a d) ↔ _
  rw [prefix_positive]
  constructor
  · rintro ⟨x,_,hx⟩
    exact ⟨x,(collision_test_iff a d k x).mp hx⟩
  · rintro ⟨x,hx⟩
    obtain ⟨r,hr,hc⟩ := collision_reduce a d k x ha hd hh hx
    exact ⟨r,hr,(collision_test_iff a d k r).mpr hc⟩

 theorem bridges_candidate : Bridges := by
  intro a d k h
  obtain ⟨ha,hd,_,_⟩ := h
  have hp : 0 < P a d := Nat.mul_pos ha hd
  have hh : 0 < H a d := Nat.mul_pos ha (Nat.lt_of_lt_of_le ha (Nat.le_add_left a (3*d)))
  exact ⟨hp,hh,w_strict a d,w_lower a d,image_test_iff a d,
    collision_test_iff a d k,fun n => w_period a d n ha hd,
    fun n => index_period_iff a d n ha hd,fun x => image_period_iff a d x ha hd,
    fun x => collision_period_iff a d k x ha hd,count_index a d k ha hd,
    count_positive a d k ha hd hh⟩

-- An arbitrary length-H interval has the same count, using prefix differences.
 theorem prefix_period_delta (p : Nat → Bool) (h : Nat)
    (hp : ∀ x, p (x+h) = p x) (t : Nat) :
    prefixCount p (t+h) = prefixCount p t + prefixCount p h := by
  induction t with
  | zero => simp [prefixCount]
  | succ t ih =>
    have he : t+1+h = t+h+1 := by
      calc
        t+1+h = t+(1+h) := Nat.add_assoc _ _ _
        _ = t+(h+1) := congrArg (fun z => t+z) (Nat.add_comm _ _)
        _ = t+h+1 := (Nat.add_assoc _ _ _).symm
    rw [he, prefix_step, prefix_step, hp, ih]
    simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

 theorem interval_count (a d k t : Nat) (ha : 0 < a) (hd : 0 < d) :
    prefixCount (collisionTest a d k) (t+H a d) -
      prefixCount (collisionTest a d k) t = Count a d k := by
  have hp : ∀ x, collisionTest a d k (x+H a d) = collisionTest a d k x := by
    intro x
    have hi : collisionTest a d k (x+H a d) = true ↔ collisionTest a d k x = true :=
      (collision_test_iff a d k (x+H a d)).trans
        ((collision_period_iff a d k x ha hd).trans (collision_test_iff a d k x).symm)
    cases h1 : collisionTest a d k (x+H a d) <;>
      cases h2 : collisionTest a d k x <;> simp_all
  rw [prefix_period_delta _ _ hp t]
  change prefixCount (collisionTest a d k) t + Count a d k - _ = _
  exact Nat.add_sub_cancel_left _ _

 theorem domain_nonempty : Domain 1 1 1 := by
  unfold Domain
  decide
 theorem count_positive_control : 0 < Count 1 1 4 := by decide
 theorem count_zero_control : Count 1 1 1 = 0 := by decide

 
















































end Q20PublicCandidate

-- Connect the public statements to the counting specification.
namespace PublicationIReconstruction
open Q20PublicCandidate

-- The original theorem is invoked as an opaque checked declaration.
theorem specialization_domain (a d k : Nat) (h : Q20PublicCandidate.Domain a d k) :
    CollisionR05.Domain a (a+d) d := by
  rcases h with ⟨ha,hd,_,_⟩
  exact ⟨ha,by omega,hd⟩

theorem specialization_w (a d n : Nat) :
    Q20PublicCandidate.w a d n = CollisionR05.w a (a+d) d n := rfl

theorem specialization_period (a d k : Nat) (h : Q20PublicCandidate.Domain a d k) :
    CollisionR05.period a d = Q20PublicCandidate.P a d := by
  rcases h with ⟨_,_,_,hg⟩
  unfold CollisionR05.period Q20PublicCandidate.P
  exact Nat.Coprime.lcm_eq_mul hg

theorem specialization_heap (a d k : Nat) (h : Q20PublicCandidate.Domain a d k) :
    CollisionR05.heap a (a+d) d = Q20PublicCandidate.H a d := by
  unfold CollisionR05.heap
  rw [specialization_period a d k h, ← specialization_w]
  exact Q20PublicCandidate.w_at_period a d h.1 h.2.1

-- Convert a nonnegative image partner to a forward index, without counting pairs twice.
theorem partner_iff (a d k n : Nat) :
    Q20PublicCandidate.Image a d (Q20PublicCandidate.w a d n+k) ↔
      ∃ j : Nat, CollisionR05.w a (a+d) d (n+j) =
        CollisionR05.w a (a+d) d n+k := by
  constructor
  · rintro ⟨m,hm⟩
    have hnm : n ≤ m := by
      by_contra hn
      have hlt := Q20PublicCandidate.w_strict a d m n (Nat.lt_of_not_ge hn)
      omega
    refine ⟨m-n,?_⟩
    have hm' : Q20PublicCandidate.w a d (n+(m-n)) = Q20PublicCandidate.w a d n+k := by
      rw [show n+(m-n)=m by omega]
      exact hm
    simpa only [specialization_w] using hm'
  · rintro ⟨j,hj⟩
    exact ⟨n+j,by simpa only [specialization_w] using hj⟩

-- The list has distinct indices; the comparison specification uses a finite set.
theorem index_count_spec (a d k : Nat) (h : Q20PublicCandidate.Domain a d k) :
    Q20PublicCandidate.IndexCount a d k = CollisionR05.countSpec a (a+d) d k := by
  classical
  unfold Q20PublicCandidate.IndexCount CollisionR05.countSpec
  rw [specialization_period a d k h]
  let L := (List.range (Q20PublicCandidate.P a d)).filter
    (fun n => Q20PublicCandidate.imageTest a d (Q20PublicCandidate.w a d n+k))
  have hn : L.Nodup := by
    dsimp [L]
    exact List.Nodup.filter _ List.nodup_range
  have he : L.toFinset = ((Finset.range (Q20PublicCandidate.P a d)).filter
      (fun n => ∃ j : Nat, CollisionR05.w a (a+d) d (n+j) =
        CollisionR05.w a (a+d) d n+k)) := by
    ext n
    simp only [L,List.mem_toFinset,List.mem_filter,List.mem_range,
      Finset.mem_filter,Finset.mem_range,Q20PublicCandidate.image_test_iff]
    exact and_congr_right (fun _ => partner_iff a d k n)
  change L.length = _
  rw [← he]
  exact (List.toFinset_card_of_nodup hn).symm

theorem exact_public_count (a d k : Nat) (h : Q20PublicCandidate.Domain a d k) :
    Q20PublicCandidate.Count a d k = CollisionR05.count a (a+d) d k := by
  calc
    _ = Q20PublicCandidate.IndexCount a d k :=
      Q20PublicCandidate.count_index a d k h.1 h.2.1
    _ = CollisionR05.countSpec a (a+d) d k := index_count_spec a d k h
    _ = _ := (CollisionRC04FinalR1.count_correct a (a+d) d k
      (specialization_domain a d k h)).symm

theorem exact_public_existence (a d k : Nat) (h : Q20PublicCandidate.Domain a d k) :
    0 < CollisionR05.count a (a+d) d k ↔ ∃ x, Q20PublicCandidate.Collision a d k x := by
  rw [← exact_public_count a d k h]
  exact Q20PublicCandidate.count_positive a d k h.1 h.2.1
    (Q20PublicCandidate.bridges_candidate a d k h).2.1

theorem exact_public_interval_count (a d k t : Nat) (h : Q20PublicCandidate.Domain a d k) :
    Q20PublicCandidate.prefixCount (Q20PublicCandidate.collisionTest a d k)
      (t+Q20PublicCandidate.H a d) -
    Q20PublicCandidate.prefixCount (Q20PublicCandidate.collisionTest a d k) t =
      CollisionR05.count a (a+d) d k := by
  rw [Q20PublicCandidate.interval_count a d k t h.1 h.2.1]
  exact exact_public_count a d k h

-- Generic prefix identity for a periodic predicate.
theorem periodic_prefix_blocks (p : Nat → Bool) (h q r : Nat)
    (hp : ∀ x, p (x+h) = p x) :
    Q20PublicCandidate.prefixCount p (q*h+r) =
      q*Q20PublicCandidate.prefixCount p h + Q20PublicCandidate.prefixCount p r := by
  induction q with
  | zero => simp
  | succ q ih =>
    simp only [Nat.succ_mul]
    rw [show q*h+h+r = q*h+r+h by omega,
      Q20PublicCandidate.prefix_period_delta p h hp (q*h+r), ih]
    omega

-- Reduce an interval count to quotient and remainder contributions.
theorem periodic_prefix_modulo (p : Nat → Bool) (h n : Nat)
    (hp : ∀ x, p (x+h) = p x) :
    Q20PublicCandidate.prefixCount p n =
      (n/h)*Q20PublicCandidate.prefixCount p h + Q20PublicCandidate.prefixCount p (n%h) := by
  have he : n/h*h+n%h = n := by
    simpa only [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div n h
  calc
    _ = Q20PublicCandidate.prefixCount p (n/h*h+n%h) := congrArg _ he.symm
    _ = _ := periodic_prefix_blocks p h (n/h) (n%h) hp

-- Generic finite block decomposition: branches and hit predicates remain opaque.


theorem block_partition (a b d k s t : Nat) (h : CollisionR05.Domain a b d) :
    blockStartCount a b d k s t =
      ((CollisionR05.branches a b d k).map (fun B =>
        (CollisionRC04CR1.oneHit (Finset.Ico s t) (CollisionR05.hit a d) B).card)).sum := by
  classical
  let A := Finset.Ico s t
  let L := CollisionR05.branches a b d k
  let H := CollisionR05.hit a d
  have hu : ∀ n ∈ A, ∀ B ∈ L, ∀ C ∈ L, H n B → H n C → B=C := by
    intro n _ B hB C hC hBhit hChit
    exact CollisionRC03A.hit_unique a b d k n B C h hB hC hBhit hChit
  have hd := CollisionRC04CR1.count_disjoint A L H
    (CollisionRC04CR1.branches_nodup a b d k) hu
  have he : blockStartCount a b d k s t = (CollisionRC04CR1.covered A L H).card := by
    unfold blockStartCount CollisionRC04CR1.covered
    congr 1
    ext n
    simp only [A,L,H,Finset.mem_filter]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨j,hj⟩
      obtain ⟨B,hB,_,hh⟩ := (CollisionRC03A.exact_branches a b d k n j h).mp hj
      exact ⟨B,hB,hh⟩
    · rintro ⟨B,hB,hh⟩
      exact ⟨B.j,(CollisionRC03A.exact_branches a b d k n B.j h).mpr ⟨B,hB,rfl,hh⟩⟩
  exact he.trans hd.symm

theorem block_partition_public (a d k h : Nat) (hd : Q20PublicCandidate.Domain a d k) :
    blockStartCount a (a+d) d k (a*h) (a*h+a) =
      ((CollisionR05.branches a (a+d) d k).map (fun B =>
        (CollisionRC04CR1.oneHit (Finset.Ico (a*h) (a*h+a)) (CollisionR05.hit a d) B).card)).sum :=
  block_partition a (a+d) d k (a*h) (a*h+a) (specialization_domain a d k hd)

-- Reuse the exact nine original theorem interfaces rather than re-proving them.
theorem original_nine : CollisionR05.CarryLaw ∧ CollisionR05.AntiA ∧
    CollisionR05.InverseSoundComplete ∧ CollisionR05.InverseNone ∧
    CollisionR05.ExactBranches ∧ CollisionR05.SharpBound ∧
    CollisionR05.WeightCorrect ∧ CollisionR05.CountCorrect ∧ CollisionR05.PeriodCorrect :=
  ⟨CollisionR06A.carry_law, CollisionR06A.anti_a,
    CollisionR06A.inverse_sound_complete, CollisionR06A.inverse_none,
    CollisionRC03A.exact_branches, CollisionR06A.sharp_bound,
    CollisionRC04FinalR1.weight_correct, CollisionRC04FinalR1.count_correct,
    CollisionRC03A.period_correct⟩

-- Public counting aggregate only; NOT the complete Publication I theorem.
theorem counting_aggregate :
    ∀ a d k, Q20PublicCandidate.Domain a d k →
      Q20PublicCandidate.Count a d k = CollisionR05.count a (a+d) d k ∧
      (0 < CollisionR05.count a (a+d) d k ↔ ∃ x, Q20PublicCandidate.Collision a d k x) ∧
      (∀ t, Q20PublicCandidate.prefixCount (Q20PublicCandidate.collisionTest a d k)
         (t+Q20PublicCandidate.H a d) -
         Q20PublicCandidate.prefixCount (Q20PublicCandidate.collisionTest a d k) t =
         CollisionR05.count a (a+d) d k) := by
  intro a d k h
  exact ⟨exact_public_count a d k h,exact_public_existence a d k h,
    fun t => exact_public_interval_count a d k t h⟩
















end PublicationIReconstruction

end
