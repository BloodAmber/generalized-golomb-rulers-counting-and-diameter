import Diameter.SmallExponent.ShiftPacking
noncomputable section
namespace RulerGrid
open Real Filter Topology

theorem shift_lower {p b : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hb : 0 < b) :
    b^(p/(p+1))/(b+triFactor p) ≤ constant p := by
  have hf : 0 < triFactor p := by unfold triFactor; positivity
  let massAt := fun T : ℕ => b*(T:ℝ)^(p+1)
  have htop : Tendsto massAt atTop atTop :=
    ((tendsto_rpow_atTop (show 0 < p+1 by positivity)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hb
  have h := ((((tendsto_const_nhds (x:=(5:ℝ))).div_atTop htop).const_add 1).pow 2).mul_const
    (constant p)
  rw [add_zero,one_pow,one_mul] at h
  have ht₀ : Tendsto (triBudget p) atTop (𝓝 (triFactor p)) := by
    have h₀ := ((tendsto_const_nhds (x:=2/(p+1))).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_add (triFactor p)
    rw [add_zero] at h₀
    exact h₀
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds (x:=b^(p/(p+1)))).div
    (ht₀.const_add b) (by positivity)) h
  filter_upwards [eventually_gt_atTop 0] with T ht
  have hB : 0 < triBudget p T := by unfold triBudget; positivity
  have hm : 0 < massAt T := by unfold massAt; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (edge_sharp hp hp' hm ht) (sq_nonneg _))
  rw [← mul_div_assoc,← mul_assoc]
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (coeff_loss hp hm) (sq_nonneg (massAt T))) (by positivity))
  rw [coeff_simp hp hm]
  unfold massAt
  rw [mul_rpow hb.le (by positivity),← rpow_mul (by positivity),
    mul_div_cancel₀ _ (by positivity : p+1 ≠ 0),rpow_add_one (by positivity : (T:ℝ) ≠ 0)]
  apply le_of_eq
  field_simp
  ring

end RulerGrid
#print axioms RulerGrid.shift_lower
