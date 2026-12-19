import Diameter.SublinearBounds.SublinearLongCut

noncomputable section
namespace Sublinear.Settings
open Real
variable (s : Settings) {d : ℕ} {c : ℝ}

lemma ratio_margin (hd : 2*s.K < d) :
    (s.budgetCoeff d + 1/2000)*(s.K:ℝ)^(1-s.δ) ≤
      9999/10000*(d:ℝ)^(1-s.δ) := by
  let x : ℝ := if 10*d ≤ 21*s.K then 2 else 21/10
  have hx : 2 ≤ x ∧ x ≤ 21/10 := by unfold x; split <;> norm_num
  have hp : 0 < x := by linarith
  have hxk : x*s.K ≤ (d:ℝ) := by
    unfold x
    split
    · exact_mod_cast hd.le
    · next h =>
      have ht : 21*(s.K:ℝ) ≤ 10*d := by exact_mod_cast (le_of_not_ge h)
      linarith
  have hu := s.upperBound
  have ht := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ x-1 by linarith) s.lower (by linarith)
  rw [add_sub_cancel] at ht
  have hb : x^s.δ ≤ 100001/100000 := by
    nlinarith [mul_le_mul hu (show x-1 ≤ 11/10 by linarith) (by linarith) (by norm_num)]
  have hm : s.budgetCoeff d + 1/2000 ≤ 9999/10000*x^(1-s.δ) := by
    rw [rpow_sub hp,rpow_one,← mul_div_assoc,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hb (by unfold budgetCoeff; split <;> norm_num :
      0 ≤ s.budgetCoeff d + 1/2000)).trans ?_
    unfold budgetCoeff x
    split <;> norm_num
  refine (mul_le_mul_of_nonneg_right hm (by positivity :
    0 ≤ (s.K:ℝ)^(1-s.δ))).trans ?_
  rw [mul_assoc,← mul_rpow hp.le (by positivity)]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hxk (by linarith)) (by norm_num)

theorem exponent_margin (hd : 2*s.K < d) (hc : 0 < c) (f : ℕ → ℕ)
    (hf : 9999/10000*c*(d:ℝ)^(1-s.δ) ≤ f d) :
    ((exp (log (10001/10000))-1)*(s.budgetCoeff d * (c*(s.K:ℝ)^(1-s.δ))) -
      log (10001/10000)*(f d))/2 ≤ -(c*(s.K:ℝ)^(1-s.δ)/100000000) := by
  have hu := log_le_sub_one_of_pos (show 0 < ((10001/10000:ℝ))⁻¹ by norm_num)
  rw [log_inv] at hu
  have hl : 1/10001 ≤ log (10001/10000) := by linarith
  have hb : s.budgetCoeff d ≤ 2001/1000 := by unfold budgetCoeff; split <;> norm_num
  rw [exp_log (by norm_num)]
  linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (f d) (α:=ℝ)),
    mul_le_mul_of_nonneg_left (s.ratio_margin hd) hc.le,
    mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ c*(s.K:ℝ)^(1-s.δ))]

end Sublinear.Settings
#print axioms Sublinear.Settings.exponent_margin
