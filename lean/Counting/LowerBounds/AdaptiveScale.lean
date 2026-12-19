import Counting.LowerBounds.AdaptiveTail

noncomputable section
namespace RulerInterval
open Real Filter Topology

def width (K : ℕ) := √(log (K:ℝ))/5

lemma width_top : Tendsto width atTop atTop := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  unfold width
  simpa [Function.comp_def, Real.sqrt_eq_rpow,div_eq_mul_inv,mul_comm] using
    h.const_mul_atTop (show (0:ℝ) < 5⁻¹ by positivity)

lemma width_sq (K : ℕ) (hk : 1 ≤ (K:ℝ)) : width K ^ 2 = log K / 25 := by
  rw [width,div_pow,Real.sq_sqrt (log_nonneg hk)]
  norm_num

lemma width_ready {K : ℕ} (hk : 1 ≤ (K:ℝ)) (hz : 12 ≤ width K) :
    40 ≤ ((3/width K)^2/4)*log K ∧ width K ^ 2 ≤ K := by
  have hp : 0 < width K := by linarith
  have hs := width_sq K hk
  constructor
  · rw [show log K = 25*width K^2 by linarith]
    field_simp
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hp]
  · linarith [log_le_sub_one_of_pos (by linarith : (0:ℝ) < K)]

lemma scale_tolerance {K r s : ℕ} {c ε z : ℝ} (hzK : z^2 ≤ K) (hc : 0 < c) (hk : 1 ≤ (K:ℝ))
    (hcK : 8 ≤ c*K) (hz : 12 ≤ z) (he : 0 < ε)
    (hs : 4*(3/4:ℝ)^((s+1)/2) ≤ ε/4)
    (h : ((s+r:ℕ):ℝ) ≤ ε/200*z) :
    tolerance K r s c (3/z) ≤ ε := by
  have hp : 0 < z := by linarith
  have hk' : 0 < (K:ℝ) := by linarith
  have hu : z ≤ K := by nlinarith [hzK]
  have hb : z ≤ c*(K:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hcK hk'.le]
  have hh : 32*(3/z)*((s+r:ℕ):ℝ) ≤ 96*ε/200 := by
    field_simp
    rw [div_le_iff₀ hp]
    push_cast at h
    linarith
  have h1 : 6*r/((K:ℝ)+1) ≤ 6*ε/200 := by
    rw [div_le_iff₀ (by positivity)]
    have hr : (r:ℝ) ≤ ((s+r:ℕ):ℝ) := by exact_mod_cast (Nat.le_add_left r s)
    linarith [mul_le_mul_of_nonneg_left hu he.le]
  have h2 : 24*((s+r:ℕ):ℝ)/(c*(K:ℝ)^2) ≤ 24*ε/200 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hb he.le]
  unfold tolerance mixError
  linarith

end RulerInterval
#print axioms RulerInterval.scale_tolerance
