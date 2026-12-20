import Counting.Relative.FineTiltKernel
import Counting.Relative.FineReserve

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real LMTransfer
open LMScale (base base_large base_pow)
variable {K n H m S R : ℕ} {c : ℝ}

variable (h : TiltRange K R c)
include h

lemma tilt_reserve (y : ℕ) :
    height K R c y + 1 + (11*base K^81+1)*exp (log K/6) ≤ height K R c y * exp (toll K) := by
  have hk := h.hk
  have hl := h.hl
  have hc := h.pos
  have ha := heat_pos h
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < (K:ℝ) := by linarith
  have hl' : 0 < log K := by linarith
  have hy : 1 ≤ height K R c y := MarkTilt.height_one ha _ _
  have he : (K:ℝ) ≤ base K * log K * height K R c y := by
    have hb := h.cap
    have hr : (1:ℝ) ≤ R := by exact_mod_cast h.hr
    have hbase : 1 ≤ base K := by nlinarith [base_large K hl]
    unfold height Soft.height
    split
    · have h := Soft.floor_bound ha y
      rw [show heat K c = c*log K/(K*4) by unfold heat; ring,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h
      rw [show heat K c = c*log K/(K*4) by unfold heat; ring]
      have hy' := MarkTilt.height_one ha (R*K) y
      unfold Soft.height at hy'
      split at hy' <;> try contradiction
      rw [show heat K c = c*log K/(K*4) by unfold heat; ring] at hy'
      apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hl'.le) (zero_le_one.trans hy'))
      linarith
    push_cast
    have hbl : 1 ≤ base K*log K := one_le_mul_of_one_le_of_one_le hbase (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hbl (by positivity : 0 ≤ (R:ℝ)*K+1)]
  have hb : 18 ≤ base K := by nlinarith [base_large K hl]
  have h1 : 1 ≤ base K := by linarith
  have h2 : log K ≤ base K := by nlinarith [base_large K hl]
  have hx : exp (log K/6) = base K^20 := by
    unfold base
    rw [← exp_nat_mul]
    congr 1
    norm_num
    ring
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (toll K)) (by linarith : 0 ≤ height K R c y))
  rw [mul_add,mul_one,add_assoc,add_comm (height K R c y),add_le_add_iff_right,toll,← mul_div_assoc,
    mul_one,le_div_iff₀ (by positivity),hx]
  apply le_of_mul_le_mul_left _ (show 0 < base K*log K by positivity)
  apply le_trans _ he
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ base K)) (mul_le_mul_of_nonneg_left (base_large K hl)
    (by positivity : 0 ≤ 1+(11*base K^81+1)*base K^20)) (by positivity) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ base K^104),
    pow_le_pow_right₀ h1 (by decide : 3 ≤ 104),pow_le_pow_right₀ h1 (by decide : 23 ≤ 104),
    pow_le_pow_right₀ h1 (by decide : 105 ≤ 120),base_pow K (by omega)]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.tilt_reserve
