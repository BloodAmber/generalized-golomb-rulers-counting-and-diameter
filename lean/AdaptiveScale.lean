import AdaptiveTail

noncomputable section
namespace RulerInterval
open Real Filter Topology

def width (K : ℕ) := (log (K:ℝ))^((1:ℝ)/6)

lemma width_top : Tendsto width atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma width_six (K : ℕ) (hk : 1 ≤ (K:ℝ)) : width K ^ 6 = log K := by
  unfold width
  rw [← rpow_mul_natCast (log_nonneg hk)]
  norm_num

lemma width_ready {K : ℕ} (hk : 1 ≤ (K:ℝ)) (hz : 12 ≤ width K) :
    7 ≤ ((3/width K)^2/4)^3*log K ∧ width K ^ 2 ≤ K := by
  have hp : 0 < width K := by linarith
  rw [← width_six K hk]
  constructor
  · field_simp
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show 0 < width K ^ 6 by positivity]
  · have h := pow_le_pow_right₀ (by linarith : 1 ≤ width K) (by decide : 2 ≤ 6)
    rw [width_six K hk] at h
    linarith [log_le_sub_one_of_pos (by linarith : (0:ℝ) < K)]

lemma width_tolerance {K r s : ℕ} {c ε : ℝ} (hc : 0 < c) (hk : 1 ≤ (K:ℝ))
    (hcK : 8 ≤ c*K) (hz : 12 ≤ width K) (he : 0 < ε)
    (hs : 4*(3/4:ℝ)^((s+1)/2) ≤ ε/4)
    (h : ((s+r:ℕ):ℝ) ≤ ε/200*width K) :
    tolerance K r s c (3/width K) ≤ ε := by
  have hp : 0 < width K := by linarith
  have hk' : 0 < (K:ℝ) := by linarith
  have hu : width K ≤ K := by nlinarith [(width_ready hk hz).2]
  have hb : width K ≤ c*(K:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hcK hk'.le]
  have hh : 32*(3/width K)*((s+r:ℕ):ℝ) ≤ 96*ε/200 := by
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
#print axioms RulerInterval.width_tolerance
