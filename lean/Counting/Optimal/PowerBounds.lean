import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Real
namespace LMScale

/-- Common base for the rational powers of K in Part II. -/
def base (K : ℕ) := exp (log K / 120)

lemma base_pow (K : ℕ) (h : 0 < K) : base K ^ 120 = (K : ℝ) := by
  unfold base
  rw [← exp_nat_mul]
  convert exp_log (by positivity : 0 < (K : ℝ)) using 2
  norm_num
  ring

lemma base_large (K : ℕ) (hl : 12000000 ≤ log K) : log K ^ 2 ≤ base K := by
  have h := Real.pow_div_factorial_le_exp (x := log K / 120) (by linarith) 3
  refine le_trans ?_ h
  norm_num [Nat.factorial]
  nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (log K))]

lemma loss_req {x r q D : ℝ} (hx : 100000 ≤ x) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hr' : r ≤ 2*x^20) (hq' : q ≤ 51*x) (hD : x^45 / 2 ≤ D) :
    (r*q)^2 / D ≤ 1/2 := by
  have hx0 : 0 < x := by linarith
  have hp : 0 < D := lt_of_lt_of_le (by positivity) hD
  rw [div_le_iff₀ hp]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul hr' hq' hq (by positivity)) 2).trans ?_
  have h1 : 100000 ≤ x^3 := hx.trans (le_self_pow₀ (by linarith) (by decide))
  linarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ x^42 by positivity)]

lemma budget {x r q B : ℝ} (hx : 100000 ≤ x)
    (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hr' : r ≤ 2*x^20) (hq' : q ≤ 51*x) (hB' : B ≤ x^45) :
    2 * (q*(B^2+B)+2*q*r) ≤ (1 / (10*x^18)) * x^120 := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h1 : B^2+B ≤ 2*x^90 := by
    have h := pow_le_pow_left₀ hB hB' 2
    have h' := pow_le_pow_right₀ hx1 (by decide : 45 ≤ 90)
    linarith
  have h2 := mul_le_mul hq' h1 (by positivity) (by positivity)
  have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hq' (by norm_num : (0:ℝ) ≤ 2))
    hr' hr (by positivity)
  have h4 := pow_le_pow_right₀ hx1 (by decide : 21 ≤ 91)
  have h5 : 100000 ≤ x^11 := hx.trans (le_self_pow₀ hx1 (by decide))
  have h6 : 2 * (q*(B^2+B)+2*q*r) ≤ 612*x^91 := by linarith
  refine h6.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith [show 0 ≤ x^109 by positivity, mul_le_mul_of_nonneg_right h5 (show 0 ≤ x^109 by positivity)]

#print axioms budget
#print axioms loss_req
#print axioms base_large

lemma margin {x U : ℝ} (hx : 100000 ≤ x) (hu : U ≤ x^102) (hu' : x^102 ≤ U+1) :
    1 / (10*x^18) * (x^120+3+U) ≤ U+1 := by
  have hx1 : 1 ≤ x := by linarith
  have ha := pow_le_pow_right₀ hx1 (by decide : 102 ≤ 120)
  have hb := one_le_pow₀ (n:=120) hx1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hu' (show 0 ≤ x^18 by positivity)]

lemma gain {x r L : ℝ} (hl : 12000000 ≤ L) (hL : L^2 ≤ x) (hr : x^20 ≤ r) :
    -r * (1 / (10*x^18)) / 2 ≤ -(10*L) := by
  have hx : 0 < x := by nlinarith
  have hh : 200*L ≤ x^2 := by nlinarith [sq_nonneg (x-1)]
  rw [mul_one_div, div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ x^18 by positivity)]

#print axioms margin
#print axioms gain
end LMScale
