import Diameter.Construction.CellCoinUpper
noncomputable section
namespace RulerGrid
open Real Filter Topology

theorem edge_upper {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    constant p ≤ coeff p 4*16 := by
  obtain ⟨G,hg,hg'⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop 4))).exists
  have ht := (tendsto_const_nhds (x:=(G:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := (ht.const_add 1).const_mul (coeff p 4*16)
  rw [add_zero,mul_one] at h
  apply ge_of_tendsto h
  filter_upwards [eventually_gt_atTop 0] with W hw
  have hc : 0 < coeff p 4 := div_pos (factor_pos p (by norm_num)) (by norm_num)
  apply (bounds hp hp' hw (by norm_num : (0:ℝ) < 4) hg hg').2.trans
  unfold hi
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (coin_cost hp hw) hc.le)
    (show 0 ≤ (W+G:ℝ) by positivity)).trans_eq
  field_simp

lemma coeff_continuous {M : ℝ} (hm : 0 < M) :
    ContinuousAt (fun p => coeff p M) 0 := by
  unfold coeff factor
  fun_prop (disch := first | positivity | norm_num)

lemma coeff_zero (M : ℝ) : coeff 0 M = 1/M^2 := by
  simp [coeff,factor,sq,div_eq_mul_inv]

theorem small_upper {y : ℝ} (hy : 1 < y) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, constant p < y := by
  have ht := (coeff_continuous (show (0:ℝ) < 4 by norm_num)).tendsto.mul_const 16
  rw [coeff_zero] at ht
  norm_num at ht
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,
    (ht.eventually (gt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds] with p hp hp' he
  exact (edge_upper hp hp'.le).trans_lt he

end RulerGrid
#print axioms RulerGrid.small_upper
