import Counting.Interval.IntervalAsymptotic
import Counting.Interval.IntervalLayer
import Counting.Optimal.CountLayer

namespace RulerInterval
open Filter Topology Real Greedy LMScale

theorem interval_upper {c ε : ℝ} {f : ℕ → ℕ}
    (hc : 0 < c) (hf : LinearUpper f c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, log (sets n f).card ≤
      mainTerm c (layer c n) + ε*(layer c n:ℝ)^2 := by
  filter_upwards [(layer_limit hc).eventually (interval_upper_K hc hf he)] with n hn
  exact hn n (layer_bracket hc n).2

lemma lm_upper : LinearUpper lmCap 1 := by
  refine ⟨0,1,le_rfl,by norm_num,Eventually.of_forall fun i => ?_⟩
  simp only [one_mul,zero_mul,add_zero]
  exact Nat.cast_le.mpr (Nat.sub_le i 1)

lemma fits {K n : ℕ} (hs : ((K:ℝ)+1)^3/3 ≤ n) :
    greedySum lmCap (K+1) 0 < n := by
  rw [greedySum_lmCap_eq,zero_mul,add_zero]
  have he : K*(K+1)*(K+2) < 3*n := by
    have : (K:ℝ)*(K+1)*(K+2) < 3*n := by nlinarith [Nat.cast_nonneg (α:=ℝ) K]
    exact_mod_cast this
  omega

lemma lm_comparison {k m : ℝ} (hk : 1 < k) (hm : 2*m = k*(k-1)) :
    k^2/2*(log k-1/2) ≤ m/2*(log (2*m)-1) + k/2*log k := by
  have hk0 : 0 < k := by linarith
  have hm0 : 0 < 2*m := by rw [hm]; exact mul_pos hk0 (by linarith)
  have h := log_le_sub_one_of_pos (div_pos (pow_pos hk0 2) hm0)
  rw [log_div (by positivity) hm0.ne',log_pow] at h
  push_cast at h
  have hh := mul_le_mul_of_nonneg_right h hm0.le
  rw [sub_mul (k^2 / _),div_mul_cancel₀ _ hm0.ne'] at hh
  have hmul := congrArg (fun x : ℝ => x*log k) hm
  dsimp at hmul
  linarith

lemma lm_error {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ (K:ℝ)^2 →
      120*(m:ℝ)^((37:ℝ)/40) + (K:ℝ)/2*log K ≤ ε*(K:ℝ)^2 := by
  have hp := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/20)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [hp.eventually (eventually_ge_atTop (240/ε)),
    (log_error (by norm_num : (0:ℝ)<1)).eventually (gt_mem_nhds he),
    eventually_ge_atTop 1] with K h1 h2 hk
  intro m hm
  have hK : 0 < (K:ℝ) := by positivity
  change 240/ε ≤ (K:ℝ)^((3:ℝ)/20) at h1
  rw [rpow_one,div_lt_iff₀ hK] at h2
  have ht : (m:ℝ)^((37:ℝ)/40) ≤ (K:ℝ)^((37:ℝ)/20) := by
    apply (rpow_le_rpow (Nat.cast_nonneg _) hm (by norm_num : (0:ℝ) ≤ 37/40)).trans
    rw [← rpow_natCast,← rpow_mul hK.le]
    norm_num
  have hu := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp h1)
    (rpow_nonneg hK.le ((37:ℝ)/20))
  rw [mul_right_comm _ ε,← rpow_add hK,show (3:ℝ)/20+37/20=2 by norm_num,rpow_two] at hu
  linarith [mul_le_mul_of_nonneg_right h2.le hK.le]

end RulerInterval
#print axioms RulerInterval.interval_upper
#print axioms RulerInterval.lm_comparison
#print axioms RulerInterval.lm_error
