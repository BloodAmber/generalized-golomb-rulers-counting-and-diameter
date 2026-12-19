import Diameter.Construction.CellUniform
noncomputable section
namespace RulerGrid
open Real Filter Topology
variable {p M : ℝ} {h : ℕ}

lemma unit_error (hh : 0 < h) (hp : 0 < p) (hp' : p ≤ 1)
    (hm : 0 < M) (he : M+1 = (h:ℝ)^(p+1)) :
    constant p ≤ (1+1/M)^2 := by
  have hc := scaled_coeff hp (show 0 < M+1 by positivity)
    (show 1 ≤ 1+1/M by simp; positivity)
  rw [show (M+1)/(1+1/M) = M by field_simp] at hc
  have hf : factor p (M+1) = 1/h := by
    rw [factor,he,one_div,inv_rpow (by positivity),← rpow_mul (by positivity),
      mul_one_div_cancel (by positivity : p+1 ≠ 0),rpow_one,one_div]
  apply (grid_width hh hp hp' hm he).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ M+1)) (Nat.cast_nonneg (α:=ℝ) h)).trans_eq
  rw [coeff,hf]
  field_simp
  ring

theorem unit_upper (hp : 0 < p) (hp' : p ≤ 1) : constant p ≤ 1 := by
  have h0 := (tendsto_rpow_atTop (show 0 < p+1 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht : Tendsto (fun h : ℕ => (h:ℝ)^(p+1)-1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [h0.eventually (eventually_ge_atTop (b+1))] with h hh
    exact le_sub_iff_add_le.mpr hh
  have hu := (((tendsto_const_nhds (x:=(1:ℝ))).div_atTop ht).const_add 1).pow 2
  rw [add_zero,one_pow] at hu
  apply ge_of_tendsto hu
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop 0)] with h hh hm
  exact unit_error hh hp hp' hm (sub_add_cancel _ _)

end RulerGrid
#print axioms RulerGrid.unit_upper
