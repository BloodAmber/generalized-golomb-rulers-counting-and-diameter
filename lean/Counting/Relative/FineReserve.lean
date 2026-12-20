import Counting.Relative.FineKernel

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real LMTransfer
open LMScale (base base_large base_pow)
variable {K n H m S : ℕ}

def toll (K : ℕ) := 1/(log K)^2

lemma reserve (hk : 30 ≤ K) (hl : 12000000 ≤ log K) (y : ℕ) :
    Y K y + 1 + (16*base K^80+1)*exp (log K/6) ≤ Y K y * exp (toll K) := by
  have ha := positive hk
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < (K:ℝ) := by linarith
  have hl' : 0 < log K := by linarith
  have hy : 1 ≤ Y K y := MarkTilt.height_one ha _ _
  have he : (K:ℝ) ≤ log K * Y K y := by
    unfold Y Soft.height
    split
    · have h := Soft.floor_bound ha y
      rw [show temp K = log K/(K*4) by unfold temp; ring,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h
      rw [show temp K = log K/(K*4) by unfold temp; ring]
      linarith
    push_cast
    nlinarith
  have hb : 18 ≤ base K := by nlinarith [base_large K hl]
  have h1 : 1 ≤ base K := by linarith
  have h2 : log K ≤ base K := by nlinarith [base_large K hl]
  have hx : exp (log K/6) = base K^20 := by
    unfold base
    rw [← exp_nat_mul]
    congr 1
    norm_num
    ring
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (toll K)) (by linarith : 0 ≤ Y K y))
  rw [mul_add,mul_one,add_assoc,add_comm (Y K y),add_le_add_iff_right,toll,← mul_div_assoc,
    mul_one,le_div_iff₀ (by positivity),hx]
  apply le_of_mul_le_mul_left _ hl'
  apply le_trans _ he
  apply le_trans (mul_le_mul h2 (mul_le_mul_of_nonneg_left (base_large K hl)
    (by positivity : 0 ≤ 1+(16*base K^80+1)*base K^20)) (by positivity) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ base K^102),
    pow_le_pow_right₀ h1 (by decide : 2 ≤ 102),pow_le_pow_right₀ h1 (by decide : 22 ≤ 102),
    pow_le_pow_right₀ h1 (by decide : 103 ≤ 120),base_pow K (by omega)]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.reserve
