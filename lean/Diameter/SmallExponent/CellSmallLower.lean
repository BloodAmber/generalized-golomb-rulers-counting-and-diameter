import Diameter.Grid.CellPacking
import Diameter.Grid.CellEdge
noncomputable section
namespace RulerGrid
open Real Filter Topology
variable {p M : ℝ} {T : ℕ}

theorem edge_lower (hp : 0 < p) (hp' : p ≤ 1) (hm : 0 < M) (ht : 0 < T) :
    coeff p (M+5)*M^2/(M/T+(T:ℝ)^p) ≤ constant p := by
  obtain ⟨G,hg,hg'⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop M))).exists
  have h := ((tendsto_const_nhds (x:=(T:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_add 1
  rw [add_zero] at h
  let X := coeff p (M+5)*M^2/(M/T+(T:ℝ)^p)
  have hl := (tendsto_const_nhds (x:=X)).div h one_ne_zero
  rw [div_one] at hl
  apply le_of_tendsto hl
  filter_upwards [eventually_gt_atTop 0] with W hw
  apply le_trans _ (bounds hp hp' hw hm hg hg').1
  have hc : 0 < coeff p (M+5) := div_pos (factor_pos p (by positivity)) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (packing hw ht hp hm) hc.le) (Nat.cast_nonneg (α:=ℝ) W))
  apply le_of_eq
  unfold X
  field_simp
  ring

lemma lower_at_zero (hm : 0 < M) (ht : 0 < T) :
    Tendsto (fun p : ℝ => coeff p (M+5)*M^2/(M/T+(T:ℝ)^p))
      (𝓝 0) (𝓝 ((1/(M+5)^2)*M^2/(M/T+1))) := by
  have h : ContinuousAt (fun p : ℝ => M/T+(T:ℝ)^p) 0 := by
    fun_prop (disch := positivity)
  have h' := h.tendsto
  simp only [rpow_zero] at h'
  have h1 := (coeff_continuous (show 0 < M+5 by positivity)).tendsto
  rw [coeff_zero] at h1
  exact (h1.mul_const _).div h' (by positivity)

lemma scale_infty (M : ℝ) :
    Tendsto (fun T : ℕ => (1/(M+5)^2)*M^2/(M/T+1)) atTop
      (𝓝 ((1/(M+5)^2)*M^2)) := by
  have h := ((tendsto_const_nhds (x:=M)).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))).add_const 1
  rw [zero_add] at h
  have h' := (tendsto_const_nhds (x:=(1/(M+5)^2)*M^2)).div h one_ne_zero
  rw [div_one] at h'
  exact h'

lemma mass_infty :
    Tendsto (fun M : ℝ => (1/(M+5)^2)*M^2) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x:=(5:ℝ))).div_atTop
    (tendsto_id : Tendsto id atTop atTop)).const_add 1
  rw [add_zero] at h
  have h' := (h.pow 2).inv₀ (by norm_num)
  simp only [one_pow,inv_one] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hm
  simp only [id]
  field_simp


end RulerGrid
#print axioms RulerGrid.edge_lower
#print axioms RulerGrid.mass_infty
