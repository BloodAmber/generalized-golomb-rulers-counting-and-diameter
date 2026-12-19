import Diameter.SmallExponent.CellZero
import Diameter.Grid.CellSensitivity
noncomputable section
namespace RulerGrid
open Real Filter Topology

lemma coeff_loss {p M : ℝ} (hp : 0 < p) (hm : 0 < M) :
    coeff p M ≤ (1+5/M)^2*coeff p (M+5) := by
  have h := scaled_coeff hp (show 0 < M+5 by positivity)
    (show 1 ≤ 1+5/M by simp; positivity)
  rw [show (M+5)/(1+5/M) = M by field_simp] at h
  exact h

lemma coeff_simp {p M : ℝ} (hp : 0 < p) (hm : 0 < M) :
    coeff p M*M^2 = M^(p/(p+1)) := by
  unfold coeff factor
  rw [one_div M,inv_rpow hm.le,← rpow_neg hm.le,
    show p/(p+1) = -(1/(p+1))+1 by field_simp,
    rpow_add_one hm.ne']
  field_simp
  ring

theorem power_lower {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    p^(p/(p+1))/(1+p) ≤ constant p := by
  let massAt := fun T : ℕ => p*(T:ℝ)^(p+1)
  have htop : Tendsto massAt atTop atTop :=
    ((tendsto_rpow_atTop (show 0 < p+1 by positivity)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hp
  have h := ((((tendsto_const_nhds (x:=(5:ℝ))).div_atTop htop).const_add 1).pow 2).mul_const
    (constant p)
  rw [add_zero,one_pow,one_mul] at h
  apply ge_of_tendsto h
  filter_upwards [eventually_gt_atTop 0] with T ht
  have hm : 0 < massAt T := by unfold massAt; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (edge_lower hp hp' hm ht) (sq_nonneg _))
  rw [← mul_div_assoc,← mul_assoc]
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (coeff_loss hp hm) (sq_nonneg (massAt T))) (by positivity))
  rw [coeff_simp hp hm]
  unfold massAt
  rw [mul_rpow hp.le (by positivity),← rpow_mul (by positivity),
    mul_div_cancel₀ _ (by positivity : p+1 ≠ 0),rpow_add_one (by positivity : (T:ℝ) ≠ 0)]
  apply le_of_eq
  field_simp
  ring

theorem power_upper {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    constant p ≤ (4:ℝ)^(p/(p+1)) := by
  rw [← coeff_simp hp (by norm_num : (0:ℝ) < 4),show (4:ℝ)^2 = 16 by norm_num]
  exact edge_upper hp hp'

end RulerGrid
#print axioms RulerGrid.power_lower
#print axioms RulerGrid.power_upper
