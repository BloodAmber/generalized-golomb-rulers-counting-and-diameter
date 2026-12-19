import Diameter.SmallExponent.CellBlend
noncomputable section
namespace RulerGrid
open Real Filter Topology
variable {p r M : ℝ} {h H : ℕ}

lemma blend_width (hp : 0 < p) (hp' : p ≤ 1) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hh : 0 < h) (hh' : 0 < H) (he : (H:ℝ) = r*h)
    (hm : 0 < M) (hM : M = (h:ℝ)^(p+1)*moment p r 2-1) :
    constant p ≤ coeff p M*((h:ℝ)^(p+1)*h*moment p r 3) := by
  obtain ⟨G,hg,hg'⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop M))).exists
  let W := fun n : ℕ => n*H*h
  have hw : Tendsto W atTop atTop := by
    refine tendsto_atTop_mono (f:=id) ?_ tendsto_id
    intro n
    exact (Nat.le_mul_of_pos_right n hh').trans (Nat.le_mul_of_pos_right _ hh)
  have ht := (tendsto_const_nhds (x:=(G:ℝ))).div_atTop
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hw)
  have hlim := (ht.const_add 1).const_mul (coeff p M*((h:ℝ)^(p+1)*h*moment p r 3))
  rw [add_zero,mul_one] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hw' : 0 < W n := Nat.mul_pos (Nat.mul_pos hn hh') hh
  obtain ⟨u,hu⟩ := grid_profile hh (Nat.mul_pos hn hh') (W:=W n) rfl
  obtain ⟨v,hv⟩ := grid_profile hh' (Nat.mul_pos hn hh) (W:=W n) (by unfold W; ring)
  obtain ⟨w,hf,hmass,hcost⟩ := blend hp hp' hr hr' hh he hu hv
  have hopt : optimum (W n) p M ≤ cost (W n) w := by
    have hx := scaled_bound hf one_pos hm (by rw [one_mul,hM]; exact hmass)
    rwa [one_mul] at hx
  have hc : 0 < coeff p M := div_pos (factor_pos p hm) hm
  apply (bounds hp hp' hw' hm hg hg').2.trans
  unfold hi
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hopt hc.le)
    (show 0 ≤ (W n+G:ℝ) by positivity)).trans_eq
  simp only [Function.comp_apply]
  rw [← hcost]
  field_simp
  <;> ring

end RulerGrid
#print axioms RulerGrid.blend_width
