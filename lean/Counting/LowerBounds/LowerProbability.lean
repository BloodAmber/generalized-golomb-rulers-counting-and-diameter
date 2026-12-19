import Counting.LowerBounds.FiniteLower

namespace RulerInterval
open Real Finset

lemma scaled_tail {k a x : ℝ} (hk : 2 ≤ k) (_ha : 0 ≤ a) (hu : a ≤ k^4)
    (hx : 6*log k ≤ x) : a*exp (-x) ≤ 1/k^2 := by
  have hp : 0 < k := by linarith
  have ht : k^6 ≤ exp x := by
    rw [← log_le_iff_le_exp (by positivity : 0 < k^6),log_pow]
    norm_num
    exact hx
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg k)]

lemma scaled_prob {k n l η c b : ℝ} (hk : 2 ≤ k) (hn : 0 ≤ n) (hn' : n ≤ k^4)
    (hl : 0 ≤ l) (hu : l ≤ k) (he : 0 < η) (he' : η ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1) (hc : b ≤ c)
    (hs : 48*log k ≤ b*η^2*l) :
    k*exp (-(log (1+η)*η*l)) +
      n*exp (-(((1+η)*log (1+η)-η)*(c*k)/2)) ≤ 2/k^2 := by
  have hp : 1 ≤ k := by linarith
  have hr : η^2/4 ≤ (1+η)*log (1+η)-η := by
    apply le_trans _ (RulerConcentration.kl_rate_ge_quadratic he.le)
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right he' (sq_nonneg η),sq_nonneg η]
  have ht : η ≤ 2*log (1+η) := by
    linarith [log_rate he.le,mul_le_mul_of_nonneg_right he'
      (log_nonneg (show 1 ≤ 1+η by linarith))]
  have h1 : 6*log k ≤ log (1+η)*η*l := by
    linarith [mul_le_mul_of_nonneg_right ht (mul_nonneg he.le hl),
      mul_le_mul_of_nonneg_right hb' (mul_nonneg (sq_nonneg η) hl),
      mul_nonneg (sq_nonneg η) hl]
  have h2 : 6*log k ≤ ((1+η)*log (1+η)-η)*(c*k)/2 := by
    have h := mul_le_mul hc hu hl (hb.le.trans hc)
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg η),
      mul_le_mul_of_nonneg_right hr (mul_nonneg (hb.le.trans hc) (hl.trans hu))]
  rw [show 2/k^2 = 1/k^2+1/k^2 by ring]
  linarith [scaled_tail hk (hl.trans hu) (le_self_pow₀ hp (by norm_num : (4:ℕ) ≠ 0)) h1,
    scaled_tail hk hn hn' h2]

lemma prob_bound {k n l η c b : ℝ} (hk : 2 ≤ k) (hn : 0 ≤ n) (hn' : n ≤ k^4)
    (hl : 0 ≤ l) (hu : l ≤ k) (he : 0 < η) (he' : η ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1) (hc : b ≤ c)
    (hs : 48*log k ≤ b*η^2*l) :
    k*exp (-(log (1+η)*η*l)) +
      n*exp (-(((1+η)*log (1+η)-η)*(c*k)/2)) ≤ 1/2 := by
  apply (scaled_prob hk hn hn' hl hu he he' hb hb' hc hs).trans
  rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
  nlinarith

end RulerInterval
#print axioms RulerInterval.prob_bound
