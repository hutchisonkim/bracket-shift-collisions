module

public import CollisionRC03A

@[expose] public section
namespace CollisionRC04CR1
open CollisionR05 CollisionRC03A

def compatible (a d : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range a).product (Finset.range d)).filter
    (fun rs => rs.1 % Nat.gcd a d = rs.2 % Nat.gcd a d)

def residues (a d n : ℕ) : ℕ × ℕ := (n%a,n%d)

theorem mod_dvd_sub (n m q : ℕ) (hle : m≤n) (he : n%q=m%q) :
    q ∣ n-m := by
  have hn := Nat.mod_add_div n q
  have hm := Nat.mod_add_div m q
  refine ⟨n/q-m/q, ?_⟩
  rw [Nat.mul_sub]
  omega

theorem residues_injective (a d n m : ℕ)
    (hn : n<period a d) (hm : m<period a d)
    (he : residues a d n = residues a d m) : n=m := by
  have ha : n%a=m%a := congrArg Prod.fst he
  have hd : n%d=m%d := congrArg Prod.snd he
  rcases le_total m n with h | h
  · have hdiv : period a d ∣ n-m := Nat.lcm_dvd
      (mod_dvd_sub n m a h ha) (mod_dvd_sub n m d h hd)
    by_cases hne : n = m
    · exact hne
    · have hp : 0 < n - m := by omega
      have hle := Nat.le_of_dvd hp hdiv
      omega
  · have hdiv : period a d ∣ m-n := Nat.lcm_dvd
      (mod_dvd_sub m n a h ha.symm) (mod_dvd_sub m n d h hd.symm)
    by_cases hne : n = m
    · exact hne
    · have hp : 0 < m - n := by omega
      have hle := Nat.le_of_dvd hp hdiv
      omega

theorem residues_compatible (a d n : ℕ) (ha : 0<a) (hd : 0<d) :
    residues a d n ∈ compatible a d := by
  have hga : Nat.gcd a d ∣ a := Nat.gcd_dvd_left a d
  have hgd : Nat.gcd a d ∣ d := Nat.gcd_dvd_right a d
  have hm1 : (n%a)%Nat.gcd a d = n%Nat.gcd a d := by
    first | exact Nat.mod_mod_of_dvd n hga | exact?
  have hm2 : (n%d)%Nat.gcd a d = n%Nat.gcd a d := by
    first | exact Nat.mod_mod_of_dvd n hgd | exact?
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt n ha),Finset.mem_range.mpr (Nat.mod_lt n hd)⟩,
    hm1.trans hm2.symm⟩

theorem compatible_card_of_weight (hw : WeightCorrect) (a b d : ℕ) (h : Domain a b d) :
    (compatible a d).card = period a d := by
  let g := Nat.gcd a d
  have hg : 0<g := Nat.gcd_pos_of_pos_left d h.1
  have hga : g ∣ a := Nat.gcd_dvd_left a d
  have hgd : g ∣ d := Nat.gcd_dvd_right a d
  have hA : g*(a/g)=a := by
    rw [Nat.mul_comm, Nat.div_mul_cancel hga]
  have hD : g*(d/g)=d := by
    rw [Nat.mul_comm, Nat.div_mul_cancel hgd]
  have h0 : g*(g*(a/g)*(d/g))=g*period a d := by
    calc
      _ = (g*(a/g))*(g*(d/g)) := by ring
      _ = a*d := by rw [hA,hD]
      _ = _ := by exact (Nat.gcd_mul_lcm a d).symm
  have hp : g*(a/g)*(d/g)=period a d := by
    first | exact Nat.eq_of_mul_eq_mul_left hg h0 | exact?
  have hsp : weightSpec a d 0 false false = (compatible a d).card := by
    unfold weightSpec compatible
    congr 1
    ext uv
    simp [interval,inInterval] <;> tauto
  have hweight := hw a b d 0 false false h
  rw [hsp] at hweight
  rw [← hweight]
  have ham : a % Nat.gcd a d = 0 := Nat.mod_eq_zero_of_dvd hga
  have hdm : d % Nat.gcd a d = 0 := Nat.mod_eq_zero_of_dvd hgd
  simpa [weight, lengthI, interval, ham, hdm, g] using hp

theorem residues_surjective_of_weight (hw : WeightCorrect) (a b d : ℕ)
    (h : Domain a b d) (uv : ℕ × ℕ) (huv : uv ∈ compatible a d) :
    ∃ n < period a d, residues a d n = uv := by
  classical
  let I := (Finset.range (period a d)).image (residues a d)
  have hsub : I ⊆ compatible a d := by
    intro v hv
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hv
    exact residues_compatible a d n h.1 h.2.2
  have hcard : (Finset.range (period a d)).card=I.card := by
    apply Finset.card_bij (fun n _ => residues a d n)
    · intro n hn
      exact Finset.mem_image.mpr ⟨n,hn,rfl⟩
    · intro n hn m hm he
      exact residues_injective a d n m (Finset.mem_range.mp hn) (Finset.mem_range.mp hm) he
    · intro v hv
      obtain ⟨n, hn, he⟩ := Finset.mem_image.mp (show v ∈
        (Finset.range (period a d)).image (residues a d) from hv)
      exact ⟨n, hn, he⟩
  have hI : I.card=(compatible a d).card := by
    rw [compatible_card_of_weight hw a b d h, ← hcard, Finset.card_range]
  have he : I=compatible a d := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : uv ∈ I := by rw [he]; exact huv
  obtain ⟨n,hn,heq⟩ := Finset.mem_image.mp hmem
  exact ⟨n,Finset.mem_range.mp hn,heq⟩

noncomputable def hits (a d : ℕ) (B : Branch) : Finset ℕ := by
  classical
  exact (Finset.range (period a d)).filter (fun n => hit a d n B)

theorem hits_card_of_weight (hw : WeightCorrect) (a b d : ℕ) (B : Branch)
    (h : Domain a b d) :
    (hits a d B).card = weightSpec a d B.j B.e B.f := by
  classical
  unfold hits weightSpec
  apply Finset.card_bij (fun n _ => residues a d n)
  · intro n hn
    have hh := (Finset.mem_filter.mp hn).2
    have hc := Finset.mem_filter.mp (residues_compatible a d n h.1 h.2.2)
    exact Finset.mem_filter.mpr ⟨hc.1,hh.1,hh.2,hc.2⟩
  · intro n hn m hm he
    exact residues_injective a d n m (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hm).1) he
  · intro uv huv
    have hh := Finset.mem_filter.mp huv
    have hc : uv ∈ compatible a d := Finset.mem_filter.mpr ⟨hh.1,hh.2.2.2⟩
    obtain ⟨n,hn,he⟩ := residues_surjective_of_weight hw a b d h uv hc
    refine ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn,?_⟩,he⟩
    change inInterval (residues a d n).1 (interval a B.j B.e) ∧
      inInterval (residues a d n).2 (interval d B.j B.f)
    rw [he]
    exact ⟨hh.2.1,hh.2.2.1⟩

theorem filter_branches_nodup (a b d k : ℕ) (L : List (Bool × Bool)) (hL : L.Nodup) :
    (L.filterMap (branch a b d k)).Nodup := by
  induction L with
  | nil => simp
  | cons ef L ih =>
    have hnot := (List.nodup_cons.mp hL).1
    have ht := ih (List.nodup_cons.mp hL).2
    cases hb : branch a b d k ef with
    | none => simpa [List.filterMap,hb] using ht
    | some B =>
      simp only [List.filterMap,hb]
      apply List.nodup_cons.mpr
      refine ⟨?_,ht⟩
      intro hm
      obtain ⟨uv,huv,huvb⟩ := List.mem_filterMap.mp hm
      have h1 := branch_bits a b d k ef.1 ef.2 B hb
      have h2 := branch_bits a b d k uv.1 uv.2 B huvb
      have he : ef=uv := Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
      exact hnot (he.symm ▸ huv)

theorem branches_nodup (a b d k : ℕ) : (branches a b d k).Nodup := by
  unfold branches
  apply filter_branches_nodup
  decide

noncomputable def covered (A : Finset ℕ) (L : List Branch) (H : ℕ → Branch → Prop) :
    Finset ℕ := by
  classical
  exact A.filter (fun n => ∃ B ∈ L, H n B)

noncomputable def oneHit (A : Finset ℕ) (H : ℕ → Branch → Prop) (B : Branch) :
    Finset ℕ := by
  classical
  exact A.filter (fun n => H n B)

theorem count_disjoint (A : Finset ℕ) (L : List Branch) (H : ℕ → Branch → Prop)
    (hn : L.Nodup)
    (hu : ∀ n ∈ A, ∀ B ∈ L, ∀ C ∈ L, H n B → H n C → B=C) :
    ((L.map fun B => (oneHit A H B).card).sum) = (covered A L H).card := by
  classical
  induction L with
  | nil => simp [covered]
  | cons B L ih =>
    have hnot := (List.nodup_cons.mp hn).1
    have ht := (List.nodup_cons.mp hn).2
    have htail : ∀ n ∈ A, ∀ C ∈ L, ∀ D ∈ L, H n C → H n D → C=D := by
      intro n hA C hC D hD
      exact hu n hA C (List.mem_cons_of_mem B hC) D (List.mem_cons_of_mem B hD)
    have he : covered A (B::L) H = oneHit A H B ∪ covered A L H := by
      ext n
      simp only [covered,oneHit,Finset.mem_filter,Finset.mem_union,List.mem_cons]
      constructor
      · rintro ⟨hA,C,hC,hH⟩
        rcases hC with rfl | hC
        · exact Or.inl ⟨hA,hH⟩
        · exact Or.inr ⟨hA,C,hC,hH⟩
      · rintro (⟨hA,hH⟩ | ⟨hA,C,hC,hH⟩)
        · exact ⟨hA,B,Or.inl rfl,hH⟩
        · exact ⟨hA,C,Or.inr hC,hH⟩
    have hd : Disjoint (oneHit A H B) (covered A L H) := by
      apply Finset.disjoint_left.mpr
      intro n h1 h2
      obtain ⟨hA,hB⟩ := Finset.mem_filter.mp h1
      obtain ⟨_,C,hC,hHC⟩ := Finset.mem_filter.mp h2
      have hBC := hu n hA B (by simp) C (List.mem_cons_of_mem B hC) hB hHC
      exact hnot (hBC.symm ▸ hC)
    simp only [List.map_cons,List.sum_cons]
    rw [ih ht htail,he,Finset.card_union_of_disjoint hd]

theorem count_correct_of_weight (hw : WeightCorrect) : CountCorrect := by
  intro a b d k h
  classical
  let A := Finset.range (period a d)
  let L := branches a b d k
  let H := fun n B => hit a d n B
  have hu : ∀ n ∈ A, ∀ B ∈ L, ∀ C ∈ L, H n B → H n C → B=C := by
    intro n _ B hB C hC hBh hCh
    exact hit_unique a b d k n B C h hB hC hBh hCh
  have hcount := count_disjoint A L H (branches_nodup a b d k) hu
  have hmap : L.map (fun B => weight (Nat.gcd a d)
      (lengthI a B.j B.e) (lengthI d B.j B.f) B.e B.f) =
      L.map (fun B => (oneHit A H B).card) := by
    apply List.map_congr_left
    intro B _
    rw [hw a b d B.j B.e B.f h]
    exact (hits_card_of_weight hw a b d B h).symm
  have hspec : countSpec a b d k = (covered A L H).card := by
    unfold countSpec covered
    congr 1
    ext n
    simp only [A,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨hn,j,hj⟩
      obtain ⟨B,hB,_,hBh⟩ := (exact_branches a b d k n j h).1 hj
      exact ⟨hn,B,hB,hBh⟩
    · rintro ⟨hn,B,hB,hBh⟩
      exact ⟨hn,B.j,(exact_branches a b d k n B.j h).2 ⟨B,hB,rfl,hBh⟩⟩
  change (L.map (fun B => weight (Nat.gcd a d) (lengthI a B.j B.e)
      (lengthI d B.j B.f) B.e B.f)).sum = countSpec a b d k
  rw [hmap,hcount,hspec]

end CollisionRC04CR1












end
