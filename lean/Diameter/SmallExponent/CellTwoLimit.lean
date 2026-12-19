import Diameter.SmallExponent.CellTwoWidth
noncomputable section
namespace RulerGrid
open Real Filter Topology
variable {p r M : ℝ} {h H k l : ℕ}

lemma blend_error (hp : 0 < p) (hp' : p ≤ 1) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hh : 0 < h) (hh' : 0 < H) (he : (H:ℝ) = r*h)
    (hm : 0 < M) (hM : M = (h:ℝ)^(p+1)*moment p r 2-1) :
    constant p ≤ (1+1/M)^2*(coeff p (moment p r 2)*moment p r 3) := by
  have hc := scaled_coeff hp (show 0 < M+1 by positivity)
    (show 1 ≤ 1+1/M by simp; positivity)
  rw [show (M+1)/(1+1/M) = M by field_simp] at hc
  have ha := zero_lt_one.trans_le (moment_one hp hr 2)
  have hb := zero_lt_one.trans_le (moment_one hp hr 3)
  have hh0 : 0 < (h:ℝ) := by positivity
  have hf : factor p (M+1) = factor p (moment p r 2)/h := by
    rw [factor,hM,sub_add_cancel,mul_comm ((h:ℝ)^(p+1)),← div_div,
      div_rpow (by positivity) (by positivity),← rpow_mul hh0.le,
      mul_one_div_cancel (by positivity : p+1 ≠ 0),rpow_one]
    rfl
  apply (blend_width hp hp' hr hr' hh hh' he hm hM).trans
  apply (mul_le_mul_of_nonneg_right hc
    (show 0 ≤ (h:ℝ)^(p+1)*h*moment p r 3 by positivity)).trans_eq
  have hM' : M+1 = (h:ℝ)^(p+1)*moment p r 2 := by linarith
  rw [coeff,hf,hM',coeff]
  field_simp
  <;> ring

theorem mixture (hp : 0 < p) (hp' : p ≤ 1) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hk : 0 < k) (hl : 0 < l) (he : (l:ℝ) = r*k) :
    constant p ≤ coeff p (moment p r 2)*moment p r 3 := by
  have hw : Tendsto (fun n : ℕ => k*n) atTop atTop := by
    refine tendsto_atTop_mono (f:=id) ?_ tendsto_id
    exact fun n => Nat.le_mul_of_pos_left n hk
  have ha := zero_lt_one.trans_le (moment_one hp hr 2)
  have h0 := ((tendsto_rpow_atTop (show 0 < p+1 by positivity)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hw)).atTop_mul_const ha
  have ht : Tendsto (fun n : ℕ => (↑(k*n:ℕ):ℝ)^(p+1)*moment p r 2-1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [h0.eventually (eventually_ge_atTop (b+1))] with n hn
    exact le_sub_iff_add_le.mpr hn
  have hu := ((((tendsto_const_nhds (x:=(1:ℝ))).div_atTop ht).const_add 1).pow 2).mul_const
    (coeff p (moment p r 2)*moment p r 3)
  rw [add_zero,one_pow,one_mul] at hu
  apply ge_of_tendsto hu
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop 0)] with n hn hm
  exact blend_error hp hp' hr hr' (Nat.mul_pos hk hn) (Nat.mul_pos hl hn)
    (by rw [Nat.cast_mul,Nat.cast_mul,he,mul_assoc]) hm rfl

end RulerGrid
#print axioms RulerGrid.mixture
