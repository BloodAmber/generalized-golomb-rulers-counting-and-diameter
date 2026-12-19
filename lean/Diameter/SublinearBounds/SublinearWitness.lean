import Diameter.Sublinear.SublinearSpan

noncomputable section
namespace Sublinear
open Classical Finset RulerWindowTV Real Filter Topology ExactRuler

theorem sample_witness {p c η τ : ℝ} {f : ℕ → ℕ}
    (hp : 0 < p) (hc : 0 < c) (he : 0 < η) (he' : 4*η ≤ 1) (ht : 0 < τ)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c)) :
    ∀ᶠ K : ℕ in atTop, ∀ s : Settings, s.K = K → 1-s.δ = p →
      τ*K ≤ (s.L:ℝ)+1 → ∀ m : ℕ, 3 ≤ m → (m:ℝ) ≤ (1-4*η)*c*(K:ℝ)^(-s.δ)*s.Z →
      ∀ j ≤ m, ∃ g, Valid f j g ∧ (g.sum:ℝ) <
        s.K * s.weightedCutoff (s.firstMoment / s.Z / s.K) m (delay K) s.K η (c*(K:ℝ)^p) := by
  filter_upwards [all_distances hp hc he he' ht hf,delay_estimates 1 le_rfl (by decide) hp hc hc he,
    eventually_ge_atTop 2] with K hd hr hk s hsk hsp hcut m hm3 hm j hj
  subst K
  have h := add_le_add (hd s rfl hsp hcut m hm3 hm)
    ((s.span_tail (delay s.K) (Nat.le_ceil _) he (c*(s.K:ℝ)^p) m).trans hr.2)
  rw [← sum_union_inter] at h
  have hn := (isProb_markovPathDist s.chain m).nonneg
  have hk' : (2:ℝ) ≤ s.K := by exact_mod_cast hk
  have hlt : 4/(s.K:ℝ)^4 + 1/(s.K:ℝ)^4 < 1 := by
    rw [← add_div,div_lt_one (by positivity)]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hk' 4]
  have hu := lt_of_le_of_lt (le_add_of_nonneg_right (sum_nonneg (fun w _ => hn w))) (h.trans_lt hlt)
  by_contra habs
  apply (not_le_of_gt hu)
  rw [← (isProb_markovPathDist s.chain m).sum_eq_one]
  apply sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => hn w)
  intro w _
  rw [mem_union,mem_filter,mem_filter]
  by_cases hb : ∃ d, 0 < d ∧ f d < (Greedy.segSums (s.gaps w)).count d
  · exact Or.inl ⟨mem_univ _,hb⟩
  have hv : Valid f m (s.gaps w) := by
    refine ⟨s.gaps_pos w,by simp [Settings.gaps],fun d => ?_⟩
    cases d with
    | zero => rw [Saturation.count_segSums_zero (s.gaps_pos w)]; omega
    | succ d => exact le_of_not_gt fun hbad => hb ⟨_,Nat.succ_pos d,hbad⟩
  obtain ⟨hval,hle⟩ := Settings.take_valid hv hj
  refine Or.inr ⟨mem_univ _,le_of_not_gt fun hsmall => ?_⟩
  exact habs ⟨_,hval,(Nat.cast_le.mpr hle).trans_lt hsmall⟩

end Sublinear
#print axioms Sublinear.sample_witness
