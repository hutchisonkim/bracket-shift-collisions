module

public import CollisionRC03A

@[expose] public section
namespace CollisionRC04WR1
open CollisionR05
open scoped BigOperators

def matchR (g : ℕ) (same : Bool) (u v : ℕ) : Prop :=
  if same then u % g = v % g else u % g + v % g + 1 = g

instance (g : ℕ) (same : Bool) (u v : ℕ) : Decidable (matchR g same u v) := by
  unfold matchR
  split <;> infer_instance

def rect (g : ℕ) (same : Bool) (x y : ℕ) : ℕ :=
  ∑ u ∈ Finset.range x, ∑ v ∈ Finset.range y, if matchR g same u v then 1 else 0

theorem periodic_sum (g p r : ℕ) (F : ℕ → ℕ)
    (h : ∀ i, F (g+i) = F i) :
    (∑ i ∈ Finset.range (g*p+r), F i) =
      p*(∑ i ∈ Finset.range g, F i) + ∑ i ∈ Finset.range r, F i := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show g*(p+1)+r = g+(g*p+r) by ring, Finset.sum_range_add]
    have hh : (∑ i ∈ Finset.range (g*p+r), F (g+i)) =
        ∑ i ∈ Finset.range (g*p+r), F i := by
      apply Finset.sum_congr rfl
      intro i _
      exact h i
    rw [hh, ih]
    ring

theorem match_sym (g : ℕ) (same : Bool) (u v : ℕ) :
    matchR g same u v ↔ matchR g same v u := by
  cases same <;> simp [matchR] <;> omega

theorem rect_sym (g : ℕ) (same : Bool) (x y : ℕ) :
    rect g same x y = rect g same y x := by
  unfold rect
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : matchR g same u v
  · have hv := (match_sym g same u v).1 h
    simp only [if_pos h, if_pos hv]
  · have hv : ¬ matchR g same v u := fun h' => h ((match_sym g same u v).2 h')
    simp only [if_neg h, if_neg hv]

theorem rect_split (g : ℕ) (same : Bool) (p r y : ℕ) :
    rect g same (g*p+r) y = p*rect g same g y + rect g same r y := by
  unfold rect
  apply periodic_sum
  intro i
  apply Finset.sum_congr rfl
  intro v _
  have hm : (g+i)%g = i%g := by simp [Nat.add_mod]
  simp [matchR, hm]

def target (g : ℕ) (same : Bool) (u : ℕ) : ℕ :=
  if same then u%g else g-1-u%g

theorem target_lt (g : ℕ) (same : Bool) (u : ℕ) (hg : 0 < g) :
    target g same u < g := by
  have hu := Nat.mod_lt u hg
  cases same <;> simp [target] <;> omega

theorem target_iff (g : ℕ) (same : Bool) (u v : ℕ)
    (hg : 0 < g) (hv : v < g) :
    matchR g same u v ↔ v = target g same u := by
  have hu := Nat.mod_lt u hg
  cases same <;> simp [matchR, target, Nat.mod_eq_of_lt hv] <;> omega

theorem row_tail (g : ℕ) (same : Bool) (u s : ℕ)
    (hg : 0 < g) (hs : s ≤ g) :
    (∑ v ∈ Finset.range s, if matchR g same u v then 1 else 0) =
      if target g same u < s then 1 else 0 := by
  by_cases ht : target g same u < s
  · rw [if_pos ht]
    rw [Finset.sum_eq_single (target g same u)]
    · rw [if_pos ((target_iff g same u _ hg (target_lt g same u hg)).2 rfl)]
    · intro v hv hne
      have hv' : v < g := lt_of_lt_of_le (Finset.mem_range.mp hv) hs
      exact if_neg (fun h => hne ((target_iff g same u v hg hv').1 h))
    · intro h
      exact (h (Finset.mem_range.mpr ht)).elim
  · rw [if_neg ht]
    apply Finset.sum_eq_zero
    intro v hv
    have hv' : v < g := lt_of_lt_of_le (Finset.mem_range.mp hv) hs
    apply if_neg
    intro h
    have he := (target_iff g same u v hg hv').1 h
    exact ht (he ▸ Finset.mem_range.mp hv)

theorem rect_full (g : ℕ) (same : Bool) (x : ℕ) (hg : 0 < g) :
    rect g same x g = x := by
  unfold rect
  have h : ∀ u ∈ Finset.range x,
      (∑ v ∈ Finset.range g, if matchR g same u v then 1 else 0) = (1:ℕ) := by
    intro u _
    rw [row_tail g same u g hg le_rfl, if_pos (target_lt g same u hg)]
  rw [Finset.sum_congr rfl h]
  simp

theorem rect_tail (g : ℕ) (same : Bool) (r s : ℕ)
    (hg : 0 < g) (hr : r < g) (hs : s < g) :
    rect g same r s = if same then min r s else r+s-g := by
  classical
  unfold rect
  have h : (∑ u ∈ Finset.range r, ∑ v ∈ Finset.range s,
      if matchR g same u v then (1:ℕ) else 0) =
      ∑ u ∈ Finset.range r, if target g same u < s then (1:ℕ) else 0 := by
    apply Finset.sum_congr rfl
    intro u _
    exact row_tail g same u s hg (Nat.le_of_lt hs)
  rw [h, ← Finset.sum_filter]
  have hs1 (S : Finset ℕ) : (∑ u ∈ S, (1:ℕ)) = S.card := by simp
  rw [hs1]
  cases same
  · have he : ((Finset.range r).filter fun u => target g false u < s) =
        Finset.Ico (g-s) r := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hu, ht⟩
        have hug := lt_trans hu hr
        simp [target, Nat.mod_eq_of_lt hug] at ht
        omega
      · rintro ⟨hu, hur⟩
        have hug := lt_trans hur hr
        simp [target, Nat.mod_eq_of_lt hug]
        omega
    rw [he]
    simp [Nat.card_Ico] <;> omega
  · have he : ((Finset.range r).filter fun u => target g true u < s) =
        Finset.range (min r s) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
      constructor
      · rintro ⟨hu, ht⟩
        exact ⟨hu, by simpa [target, Nat.mod_eq_of_lt (lt_trans hu hr)] using ht⟩
      · rintro ⟨hu, hus⟩
        exact ⟨hu, by simpa [target, Nat.mod_eq_of_lt (lt_trans hu hr)] using hus⟩
    simp [he]

theorem rect_formula (g : ℕ) (same : Bool) (x y : ℕ) (hg : 0 < g) :
    rect g same x y =
      g*(x/g)*(y/g)+(x/g)*(y%g)+(y/g)*(x%g)+
        (if same then min (x%g) (y%g) else x%g+y%g-g) := by
  have hx := Nat.mod_add_div x g
  have hy := Nat.mod_add_div y g
  have h1 : rect g same x y =
      (x/g)*rect g same g y + rect g same (x%g) y := by
    conv_lhs => rw [show x = g*(x/g)+x%g by omega]
    exact rect_split g same (x/g) (x%g) y
  have h2 : ∀ t, rect g same t y =
      (y/g)*rect g same g t + rect g same (y%g) t := by
    intro t
    rw [rect_sym g same t y]
    conv_lhs => rw [show y = g*(y/g)+y%g by omega]
    exact rect_split g same (y/g) (y%g) t
  rw [h1, h2 g, h2 (x%g), rect_full g same g hg, rect_full g same (y%g) hg,
    rect_sym g same g (x%g), rect_full g same (x%g) hg,
    rect_sym g same (y%g) (x%g),
    rect_tail g same (x%g) (y%g) hg (Nat.mod_lt x hg) (Nat.mod_lt y hg)]
  ring

def orient (m : ℕ) (e : Bool) (u : ℕ) : ℕ :=
  if e then m-1-u else u

theorem orient_interval (m j : ℕ) (e : Bool) (u : ℕ) (hm : 0 < m) :
    (u < lengthI m j e) ↔
      (orient m e u < m ∧ inInterval (orient m e u) (interval m j e)) := by
  have hj := Nat.mod_lt j hm
  cases e
  · simp [orient, lengthI, interval, inInterval] <;> omega
  · -- The converse needs an explicit bound on u: truncated subtraction can
    -- otherwise map out-of-range indices to zero. The suffix begins above zero.
    simp [orient, lengthI, interval, inInterval] <;> omega

theorem orient_involution (m : ℕ) (e : Bool) (u : ℕ) (hu : u < m) :
    orient m e (orient m e u) = u := by
  cases e <;> simp [orient] <;> omega

theorem orient_bound (m : ℕ) (e : Bool) (u : ℕ) (hu : u < m) :
    orient m e u < m := by
  cases e <;> simp [orient] <;> omega

theorem flip_mod (m g u : ℕ) (hg : 0 < g) (hd : g ∣ m) (hu : u < m) :
    (m-1-u)%g = g-1-u%g := by
  have hv := Nat.mod_lt (m-1-u) hg
  have hr := Nat.mod_lt u hg
  have hs : m-1-u+u+1=m := by omega
  have hz : (m-1-u+u+1)%g=0 := by rw [hs, Nat.mod_eq_zero_of_dvd hd]
  have hh : (((m-1-u)%g+u%g)+1)%g=0 := by
    calc
      _ = (m-1-u+u+1)%g := by
        simp only [Nat.add_mod, Nat.mod_mod]
      _ = 0 := hz
  let t := (m-1-u)%g+u%g+1
  change t%g=0 at hh
  have ht : 0 < t ∧ t < g+g := by dsimp [t]; omega
  have he : t=g := by
    by_cases h : t<g
    · rw [Nat.mod_eq_of_lt h] at hh
      omega
    · have hge : g≤t := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (show t-g<g by omega)] at hh
      omega
  dsimp [t] at he
  omega

theorem oriented_match (a d g : ℕ) (e f : Bool) (u v : ℕ)
    (hg : 0 < g) (ha : g ∣ a) (hd : g ∣ d) (hu : u<a) (hv : v<d) :
    (orient a e u)%g = (orient d f v)%g ↔ matchR g (decide (e=f)) u v := by
  have h1 := Nat.mod_lt u hg
  have h2 := Nat.mod_lt v hg
  have h3 := flip_mod a g u hg ha hu
  have h4 := flip_mod d g v hg hd hv
  cases e <;> cases f <;> simp [orient, matchR, h3, h4] <;> omega

theorem length_le (m j : ℕ) (e : Bool) : lengthI m j e ≤ m := by
  cases e <;> simp [lengthI, interval] <;> omega

theorem weight_rect (a d j : ℕ) (e f : Bool) (ha : 0<a) (hd : 0<d) :
    weightSpec a d j e f =
      rect (Nat.gcd a d) (decide (e=f)) (lengthI a j e) (lengthI d j f) := by
  classical
  let g := Nat.gcd a d
  let x := lengthI a j e
  let y := lengthI d j f
  have hg : 0<g := Nat.gcd_pos_of_pos_left d ha
  have hga : g ∣ a := Nat.gcd_dvd_left a d
  have hgd : g ∣ d := Nat.gcd_dvd_right a d
  let T := ((Finset.range x).product (Finset.range y)).filter
    (fun uv => matchR g (decide (e=f)) uv.1 uv.2)
  have hc : T.card = rect g (decide (e=f)) x y := by
    dsimp [T,rect]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  rw [← hc]
  symm
  unfold weightSpec
  apply Finset.card_bij (fun uv _ => (orient a e uv.1, orient d f uv.2))
  · intro uv huv
    have h := Finset.mem_filter.mp huv
    have hu := Finset.mem_range.mp (Finset.mem_product.mp h.1).1
    have hv := Finset.mem_range.mp (Finset.mem_product.mp h.1).2
    have hU := (orient_interval a j e uv.1 ha).1 hu
    have hV := (orient_interval d j f uv.2 hd).1 hv
    have hu' := lt_of_lt_of_le hu (length_le a j e)
    have hv' := lt_of_lt_of_le hv (length_le d j f)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hU.1,
      Finset.mem_range.mpr hV.1⟩, hU.2, hV.2,
      (oriented_match a d g e f uv.1 uv.2 hg hga hgd hu' hv').2 h.2⟩
  · intro u hu v hv he
    have hu0 := Finset.mem_product.mp (Finset.mem_filter.mp hu).1
    have hv0 := Finset.mem_product.mp (Finset.mem_filter.mp hv).1
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    have h3 := congrArg (orient a e) h1
    have h4 := congrArg (orient d f) h2
    rw [orient_involution a e _ (lt_of_lt_of_le (Finset.mem_range.mp hu0.1) (length_le a j e)),
      orient_involution a e _ (lt_of_lt_of_le (Finset.mem_range.mp hv0.1) (length_le a j e))] at h3
    rw [orient_involution d f _ (lt_of_lt_of_le (Finset.mem_range.mp hu0.2) (length_le d j f)),
      orient_involution d f _ (lt_of_lt_of_le (Finset.mem_range.mp hv0.2) (length_le d j f))] at h4
    exact Prod.ext h3 h4
  · intro uv huv
    have h := Finset.mem_filter.mp huv
    have hu := Finset.mem_range.mp (Finset.mem_product.mp h.1).1
    have hv := Finset.mem_range.mp (Finset.mem_product.mp h.1).2
    let u := orient a e uv.1
    let v := orient d f uv.2
    have hu' : u<a := orient_bound a e uv.1 hu
    have hv' : v<d := orient_bound d f uv.2 hv
    have heu : orient a e u=uv.1 := orient_involution a e uv.1 hu
    have hev : orient d f v=uv.2 := orient_involution d f uv.2 hv
    have hU : u<x := (orient_interval a j e u ha).2 (by rw [heu]; exact ⟨hu,h.2.1⟩)
    have hV : v<y := (orient_interval d j f v hd).2 (by rw [hev]; exact ⟨hv,h.2.2.1⟩)
    refine ⟨(u,v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hU,
      Finset.mem_range.mpr hV⟩, ?_⟩, Prod.ext heu hev⟩
    apply (oriented_match a d g e f u v hg hga hgd hu' hv').1
    rw [heu,hev]
    exact h.2.2.2

theorem weight_correct : WeightCorrect := by
  intro a b d j e f h
  rw [weight_rect a d j e f h.1 h.2.2, rect_formula _ _ _ _ (Nat.gcd_pos_of_pos_left d h.1)]
  cases e <;> cases f <;> simp [weight]

end CollisionRC04WR1




















end
