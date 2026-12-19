import Counting.LowerBounds.LowerEnvelope

namespace RulerInterval
open Real Filter Topology

theorem cutoff_bounds {γ b : ℝ} (hg : γ ≤ 1/8) (hb : 0 < b) :
    ∀ᶠ K : ℕ in atTop, 1 ≤ cutoff K ∧ (cutoff K:ℝ) ≤ slack γ K*K ∧
      1 ≤ slack γ K*cutoff K ∧ 48*log K ≤ b*(slack γ K)^2*cutoff K := by
  have ha : (0:ℝ) < 1/2-γ := by linarith
  have ha' : (0:ℝ) < 1/2-2*γ := by linarith
  filter_upwards [(grow ha).eventually (eventually_ge_atTop (2:ℝ)),
    (log_error ha').eventually (gt_mem_nhds (show 0 < b/48 by positivity)),
    eventually_ge_atTop 1] with K hk ht hk'
  have hp : 1 ≤ (K:ℝ) := by exact_mod_cast hk'
  have hK : 0 < (K:ℝ) := by positivity
  have h1 : (1:ℝ) ≤ (K:ℝ)^(1/2:ℝ) := one_le_rpow hp (by norm_num)
  have h2 : (K:ℝ)^(1/2:ℝ) ≤ cutoff K := Nat.le_ceil _
  have h3 : (cutoff K:ℝ) < (K:ℝ)^(1/2:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have he : slack γ K*(K:ℝ)^(1/2:ℝ) = (K:ℝ)^(1/2-γ) := by
    unfold slack
    rw [← rpow_add hK,sub_eq_neg_add]
  have he' : (slack γ K)^2*(K:ℝ)^(1/2:ℝ) = (K:ℝ)^(1/2-2*γ) := by
    unfold slack
    rw [← rpow_natCast,← rpow_mul hK.le,← rpow_add hK]
    congr 1
    push_cast
    ring
  have hs : 0 < slack γ K := by unfold slack; positivity
  refine ⟨by exact_mod_cast h1.trans h2,?_,?_,?_⟩
  · have hm := mul_le_mul_of_nonneg_right (show 2 ≤ (K:ℝ)^(1/2-γ) from hk)
      (show 0 ≤ (K:ℝ)^(1/2:ℝ) by positivity)
    rw [← he,mul_assoc,← rpow_add hK,show (1:ℝ)/2+1/2=1 by norm_num,rpow_one] at hm
    linarith
  · exact le_trans (by rw [he]; linarith) (mul_le_mul_of_nonneg_left h2 hs.le)
  · rw [div_lt_iff₀ (by positivity : 0 < (K:ℝ)^(1/2-2*γ)),← he'] at ht
    linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ b*slack γ K^2 by positivity)]

lemma small_slack {γ c ε : ℝ} (hg : 0 < γ) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, 0 < slack γ K ∧ slack γ K ≤ 1/16 ∧
      0 ≤ c/2-(10*c+10)*slack γ K ∧ (20*c+20)*slack γ K*(log K+1) ≤ ε := by
  have hs : Tendsto (slack γ) atTop (𝓝 0) := by
    apply (grow hg).inv_tendsto_atTop.congr
    exact fun K => (rpow_neg (Nat.cast_nonneg K) γ).symm
  have ht := (log_error hg).const_mul (20*c+20)
  rw [mul_zero] at ht
  filter_upwards [hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/16)),
    hs.eventually (gt_mem_nhds (show 0 < c/2/(10*c+10) by positivity)),
    ht.eventually (gt_mem_nhds he),eventually_ge_atTop 1] with K h1 h2 h3 hk
  rw [lt_div_iff₀ (by positivity : 0 < 10*c+10)] at h2
  refine ⟨by unfold slack; positivity,h1.le,by linarith,?_⟩
  unfold slack
  rw [rpow_neg (Nat.cast_nonneg _)]
  apply le_trans _ h3.le
  exact le_of_eq (by rw [div_eq_mul_inv]; ring)

end RulerInterval
#print axioms RulerInterval.cutoff_bounds
#print axioms RulerInterval.small_slack
