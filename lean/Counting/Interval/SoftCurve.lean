import Counting.Interval.SoftBasel

noncomputable section
namespace RulerInterval.Soft
open Finset Real
variable {a : ℝ} {n x y : ℕ}

lemma tangent {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    v*(log u - log v) ≤ u-v := by
  have h := log_le_sub_one_of_pos (div_pos hu hv)
  rw [log_div hu.ne' hv.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hv.le
  rw [mul_sub v (u/v),mul_div_cancel₀ _ hv.ne'] at h'
  linarith

lemma perspective {s t c : ℝ} (hs : 0 < s) (hst : s ≤ t) (hc : 0 < c) :
    s*log (1+c/s) ≤ t*log (1+c/t) := by
  have ht := hs.trans_le hst
  have h1 := tangent (by positivity : 0 < 1+c/s) (by positivity : 0 < 1+c/t)
  have h2 := tangent zero_lt_one (by positivity : 0 < 1+c/t)
  rw [log_one] at h2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+c/t)
  have h3 := mul_le_mul_of_nonneg_left h1 hs.le
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hst)
  linarith only [h3,h4,mul_div_cancel₀ c hs.ne',mul_div_cancel₀ c ht.ne']

lemma lift_log {s z : ℝ} (hs : 0 ≤ s) (hz : 0 < z) (hu : z ≤ 1) :
    (1+s)*log (1+z) ≤ log (1+z*exp (2*s)) := by
  let R := (1+z*exp (2*s))/(1+z)
  have hr : 0 < R := by unfold R; positivity
  have h1 := tangent zero_lt_one hr
  have h2 := tangent (exp_pos (2*s)) hr
  rw [log_one] at h1
  rw [log_exp] at h2
  have h3 : R*(1+z) = 1+z*exp (2*s) := div_mul_cancel₀ _ (by positivity)
  have h4 : 2*s*z ≤ (1+z)*log R := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [h1,mul_le_mul_of_nonneg_left h2 hz.le,h3]
  have h5 : (1+z)*log (1+z) ≤ 2*z := by
    have ht := log_le_sub_one_of_pos (by positivity : 0 < 1+z)
    nlinarith [mul_le_mul_of_nonneg_left ht hz.le]
  unfold R at h4
  rw [log_div (by positivity) (by positivity)] at h4
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+z)
  linarith only [h4,mul_le_mul_of_nonneg_left h5 hs]

end RulerInterval.Soft
#print axioms RulerInterval.Soft.perspective
#print axioms RulerInterval.Soft.lift_log
