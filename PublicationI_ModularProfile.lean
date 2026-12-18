module

public import PublicationI_A04A05_Reconstruction

@[expose] public section
/- Block counts obtained from modular residue intervals. -/


namespace PublicationIModularProfile
open Q20PublicCandidate
open PublicationIReconstruction

 def intervalTest (l u x : Nat) : Bool := decide (l ≤ x ∧ x < u)
 def residueTest (d l u x : Nat) : Bool := intervalTest l u (x % d)


 theorem interval_prefix (l u t : Nat) :
     prefixCount (intervalTest l u) t = min t u - l := by
   induction t with
   | zero => simp [prefixCount]
   | succ t ih =>
     rw [prefix_step, ih]
     by_cases ht : t < u
     · have hs : t+1 ≤ u := by omega
       rw [min_eq_left (Nat.le_of_lt ht), min_eq_left hs]
       by_cases hl : l ≤ t
       · simp [intervalTest, hl, ht] <;> omega
       · simp [intervalTest, hl, ht] <;> omega
     · have hu : u ≤ t := by omega
       rw [min_eq_right hu, min_eq_right (show u ≤ t+1 by omega)]
       simp [intervalTest, ht]

 theorem residue_period (d l u x : Nat) :
     residueTest d l u (x+d) = residueTest d l u x := by
   unfold residueTest
   congr 1
   simp [Nat.add_mod]

 theorem residue_prefix_small (d l u t : Nat) (ht : t ≤ d) :
     prefixCount (residueTest d l u) t = prefixCount (intervalTest l u) t := by
   induction t with
   | zero => simp [prefixCount]
   | succ t ih =>
     have hh : t < d := by omega
     rw [prefix_step, prefix_step, ih (Nat.le_of_lt hh)]
     simp [residueTest, Nat.mod_eq_of_lt hh]

 theorem residue_prefix_exact (d l u x : Nat) (hd : 0 < d) (hu : u ≤ d) :
     prefixCount (residueTest d l u) x = modularPrefix d l u x := by
   rw [periodic_prefix_modulo (residueTest d l u) d x (residue_period d l u)]
   rw [residue_prefix_small d l u d (le_refl d),
       residue_prefix_small d l u (x%d) (Nat.le_of_lt (Nat.mod_lt x hd))]
   rw [interval_prefix l u d, interval_prefix l u (x%d), min_eq_right hu] <;> rfl

 theorem prefix_as_card (p : Nat → Bool) (n : Nat) :
     prefixCount p n = ((Finset.range n).filter (fun x => p x = true)).card := by
   classical
   let L := (List.range n).filter p
   have hn : L.Nodup := by
     dsimp [L]
     exact List.Nodup.filter _ List.nodup_range
   have he : L.toFinset = ((Finset.range n).filter (fun x => p x = true)) := by
     ext x
     simp [L]
   change L.length = _
   rw [← he]
   exact (List.toFinset_card_of_nodup hn).symm

 theorem interval_card_prefix_delta (p : Nat → Bool) (s t : Nat) (hst : s ≤ t) :
     ((Finset.Ico s t).filter (fun x => p x = true)).card =
       prefixCount p t - prefixCount p s := by
   classical
   let S := (Finset.range s).filter (fun x => p x = true)
   let T := (Finset.Ico s t).filter (fun x => p x = true)
   have he : ((Finset.range t).filter (fun x => p x = true)) = S ∪ T := by
     ext x
     by_cases hx : p x = true
     · simp [S,T,hx] <;> omega
     · simp [S,T,hx]
   have hd : Disjoint S T := by
     apply Finset.disjoint_left.mpr
     intro x hs ht
     have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
     have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).1
     omega
   rw [prefix_as_card p t, prefix_as_card p s, he, Finset.card_union_of_disjoint hd]
   change T.card = S.card + T.card - S.card
   omega

 theorem residue_interval_card (d l u s t : Nat) (hd : 0 < d) (hu : u ≤ d)
     (hst : s ≤ t) :
     ((Finset.Ico s t).filter (fun x => residueTest d l u x = true)).card =
       modularPrefix d l u t - modularPrefix d l u s := by
   rw [interval_card_prefix_delta _ s t hst,
       residue_prefix_exact d l u t hd hu, residue_prefix_exact d l u s hd hu]

 -- The translated block lemma uses only the residue windows.



 theorem translated_block_population (a d h A E l u : Nat)
     (hae : A ≤ E) (hea : E ≤ a) (hd : 0 < d) (hud : u ≤ d) :
     ((Finset.Ico (a*h) (a*h+a)).filter (fun n =>
       (A ≤ n%a ∧ n%a < E) ∧ (l ≤ n%d ∧ n%d < u))).card =
       blockPopulation a d h A E l u := by
   classical
   let rho := (a*h)%d
   let P := fun n : Nat => (A ≤ n%a ∧ n%a < E) ∧ (l ≤ n%d ∧ n%d < u)
   have hm (r : Nat) (hr : r < a) :
       P (a*h+r) ↔ (A ≤ r ∧ r < E) ∧ residueTest d l u (rho+r) = true := by
     have ha' : (a*h+r)%a = r := by
       rw [Nat.add_mod]
       simp [Nat.mod_eq_of_lt hr]
     have hd' : (a*h+r)%d = (rho+r)%d := by
       dsimp [rho]
       rw [Nat.add_mod (a*h) r d, Nat.add_mod ((a*h)%d) r d]
       simp only [Nat.mod_mod]
     unfold P
     rw [ha', hd']
     simp [residueTest, intervalTest]
   let S := (Finset.Ico (a*h) (a*h+a)).filter P
   let T := (Finset.Ico (rho+A) (rho+E)).filter (fun x => residueTest d l u x = true)
   have hc : S.card = T.card := by
     apply Finset.card_bij (fun n _ => rho+(n-a*h))
     · intro n hn
       have hh := Finset.mem_filter.mp (show n ∈ (Finset.Ico (a*h) (a*h+a)).filter P from hn)
       have hn0 := Finset.mem_Ico.mp hh.1
       have hr : n-a*h < a := by omega
       have he : a*h+(n-a*h) = n := by omega
       have hm' := (hm (n-a*h) hr).mp (by rw [he]; exact hh.2)
       exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,hm'.2⟩
     · intro n hn m hm' he
       have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp (show n ∈
         (Finset.Ico (a*h) (a*h+a)).filter P from hn)).1).1
       have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp (show m ∈
         (Finset.Ico (a*h) (a*h+a)).filter P from hm')).1).1
       omega
     · intro z hz
       have hh := Finset.mem_filter.mp (show z ∈
         (Finset.Ico (rho+A) (rho+E)).filter (fun x => residueTest d l u x = true) from hz)
       have hz0 := Finset.mem_Ico.mp hh.1
       have hr : z-rho < a := by omega
       have he : rho+(z-rho) = z := by omega
       refine ⟨a*h+(z-rho),?_,by omega⟩
       exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,
         (hm (z-rho) hr).mpr ⟨⟨by omega,by omega⟩,by rw [he]; exact hh.2⟩⟩
   change S.card = modularPrefix d l u (rho+E) - modularPrefix d l u (rho+A)
   rw [hc]
   exact residue_interval_card d l u (rho+A) (rho+E) hd hud (by omega)

 -- Instantiation of generic interval arithmetic against the retained opaque
 -- interfaces; no source of the original proof implementations is copied.
 theorem interval_bounds (m j : Nat) (e : Bool) :
     (CollisionR05.interval m j e).1 ≤ (CollisionR05.interval m j e).2 ∧
     (CollisionR05.interval m j e).2 ≤ m := by
   cases e <;> simp [CollisionR05.interval]



 theorem branch_population (a b d h : Nat) (B : CollisionR05.Branch)
     (hd : CollisionR05.Domain a b d) :
     (CollisionRC04CR1.oneHit (Finset.Ico (a*h) (a*h+a)) (CollisionR05.hit a d) B).card =
       branchPopulation a d h B := by
   classical
   have hpop := translated_block_population a d h
     (CollisionR05.interval a B.j B.e).1 (CollisionR05.interval a B.j B.e).2
     (CollisionR05.interval d B.j B.f).1 (CollisionR05.interval d B.j B.f).2
     (interval_bounds a B.j B.e).1 (interval_bounds a B.j B.e).2 hd.2.2
     (interval_bounds d B.j B.f).2
   unfold branchPopulation
   rw [← hpop]
   apply congrArg Finset.card
   apply Finset.ext
   intro n
   unfold CollisionRC04CR1.oneHit
   rw [Finset.mem_filter] <;> try rw [Finset.mem_filter] <;> rfl

 theorem block_profile (a b d k h : Nat) (hd : CollisionR05.Domain a b d) :
     blockStartCount a b d k (a*h) (a*h+a) =
       ((CollisionR05.branches a b d k).map (branchPopulation a d h)).sum := by
   rw [block_partition a b d k (a*h) (a*h+a) hd]
   apply congrArg List.sum
   apply List.map_congr_left
   intro B _
   exact branch_population a b d h B hd

 theorem public_block_profile (a d k h : Nat) (hd : Q20PublicCandidate.Domain a d k) :
     blockStartCount a (a+d) d k (a*h) (a*h+a) =
       ((CollisionR05.branches a (a+d) d k).map (branchPopulation a d h)).sum :=
   block_profile a (a+d) d k h (specialization_domain a d k hd)

 -- The public Q20(i) bridge was specialized. This additional bridge makes
 -- the manuscript's general-domain distinct-value cardinality explicit.
 noncomputable def generalValueCount (a b d k : Nat) : Nat := by
   classical
   exact ((Finset.range (CollisionR05.heap a b d)).filter (fun x =>
     (∃ n : Nat, CollisionR05.w a b d n = x) ∧
     (∃ m : Nat, CollisionR05.w a b d m = x+k))).card

 theorem general_value_count (a b d k : Nat) (hd : CollisionR05.Domain a b d) :
     generalValueCount a b d k = CollisionR05.count a b d k := by
   classical
   rw [CollisionRC04FinalR1.count_correct a b d k hd]
   unfold generalValueCount CollisionR05.countSpec
   symm
   have hs := CollisionR06A.w_strict a b d hd
   apply Finset.card_bij (fun n _ => CollisionR05.w a b d n)
   · intro n hn
     have hh := Finset.mem_filter.mp hn
     obtain ⟨j,hj⟩ := hh.2
     exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hs (Finset.mem_range.mp hh.1)),
       ⟨n,rfl⟩,⟨n+j,hj⟩⟩
   · intro n _ m _ he
     exact hs.injective he
   · intro x hx
     have hh := Finset.mem_filter.mp hx
     obtain ⟨⟨n,hn⟩,⟨m,hm⟩⟩ := hh.2
     have hnl : n < CollisionR05.period a d := by
       by_contra hn'
       have hle := hs.monotone (Nat.le_of_not_lt hn')
       have hlt := Finset.mem_range.mp hh.1
       change x < CollisionR05.w a b d (CollisionR05.period a d) at hlt
       rw [hn] at hle
       omega
     have hnm : n ≤ m := by
       by_contra hn'
       have hlt := hs (Nat.lt_of_not_ge hn')
       rw [hm,hn] at hlt
       omega
     refine ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnl,m-n,?_⟩,hn⟩
     rw [show n+(m-n)=m by omega,hm,hn]

 -- Aggregate of the mandatory core only. Least period, density, complexity and
 -- game-theoretic consequences are not silently added to this contract.
 theorem core_aggregate :
     (CollisionR05.CarryLaw ∧ CollisionR05.AntiA ∧
      CollisionR05.InverseSoundComplete ∧ CollisionR05.InverseNone ∧
      CollisionR05.ExactBranches ∧ CollisionR05.SharpBound ∧
      CollisionR05.WeightCorrect ∧ CollisionR05.CountCorrect ∧ CollisionR05.PeriodCorrect) ∧
     (∀ a b d, CollisionR05.Domain a b d → StrictMono (CollisionR05.w a b d)) ∧
     (CollisionR05.branches 3 8 5 10).length = 2 ∧
     (∀ a b d k, CollisionR05.Domain a b d → generalValueCount a b d k = CollisionR05.count a b d k) ∧
     (∀ a d k, Q20PublicCandidate.Domain a d k →
       Count a d k = CollisionR05.count a (a+d) d k ∧
       (0 < CollisionR05.count a (a+d) d k ↔ ∃ x, Collision a d k x) ∧
       (∀ t, prefixCount (collisionTest a d k) (t+H a d) - prefixCount (collisionTest a d k) t =
         CollisionR05.count a (a+d) d k)) ∧
     (∀ a b d k h, CollisionR05.Domain a b d →
       blockStartCount a b d k (a*h) (a*h+a) =
         ((CollisionR05.branches a b d k).map (branchPopulation a d h)).sum) :=
   ⟨original_nine, CollisionR06A.w_strict, CollisionR06A.sharp_witness,
     general_value_count, counting_aggregate, block_profile⟩

end PublicationIModularProfile

end
