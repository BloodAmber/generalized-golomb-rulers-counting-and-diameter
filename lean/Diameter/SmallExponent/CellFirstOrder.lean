import Diameter.SmallExponent.CellLogBounds
noncomputable section
namespace RulerGrid
open Real Filter Topology

def depth (p : ℝ) := -log p

lemma depth_top : Tendsto depth (𝓝[>] 0) atTop := tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero

lemma depth_small : Tendsto (fun p => 8*p*depth p) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero one_pos).const_mul (-8)
  rw [mul_zero] at h
  refine h.congr fun p => ?_
  rw [rpow_one,depth]
  ring

theorem log_first_order :
    Tendsto (fun p => -log (constant p)/(p*depth p)) (𝓝[>] 0) (𝓝 1) := by
  have ht := depth_top
  have hL : Tendsto (fun p => log (depth p)/depth p) (𝓝[>] 0) (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have hc (x : ℝ) := (tendsto_const_nhds (x:=x)).div_atTop ht
  have h0 : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hd := h0.add_const 1
  rw [zero_add] at hd
  have hlow := ((((tendsto_const_nhds (x:=(1:ℝ))).sub hL).sub (hc (log 8))).div hd
    one_ne_zero).sub (hc 2)
  have hupp := (hc 1).const_add 1
  simp only [sub_zero,div_one,add_zero] at hlow hupp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp
  · filter_upwards [self_mem_nhdsWithin,h0.eventually (gt_mem_nhds zero_lt_one),
      ht.eventually (eventually_ge_atTop 1),depth_small.eventually (gt_mem_nhds zero_lt_one)]
      with p hp hp' hl hs
    have hpos : 0 < p := hp
    have hl' := zero_lt_one.trans_le hl
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (log_upper hpos hp'.le hl rfl hs.le)
    apply le_of_eq
    field_simp
    ring
  filter_upwards [self_mem_nhdsWithin,h0.eventually (gt_mem_nhds zero_lt_one),
    ht.eventually (eventually_gt_atTop 0)] with p hp hp' hl
  have hpos : 0 < p := hp
  rw [div_le_iff₀ (by positivity)]
  apply (log_lower hpos hp'.le).trans_eq
  change p*depth p+p = _
  field_simp
  ring

theorem first_order :
    Tendsto (fun p => (1-constant p)/(p*log (1/p))) (𝓝[>] 0) (𝓝 1) := by
  have h := zero_limit.mul log_first_order
  rw [one_mul] at h
  have he : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p ∧ p < 1 ∧ 0 < depth p := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
      depth_top.eventually (eventually_gt_atTop 0)] with p hp hp' hd
    exact ⟨hp,hp',hd⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h log_first_order
  · filter_upwards [he] with p hp
    obtain ⟨hp,hp',hd⟩ := hp
    have hc := constant_pos hp hp'.le
    rw [one_div,log_inv,← depth,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have ht := log_le_sub_one_of_pos (inv_pos.mpr hc)
    rw [log_inv] at ht
    apply (mul_le_mul_of_nonneg_left ht hc.le).trans_eq
    rw [mul_sub,mul_inv_cancel₀ hc.ne',mul_one]
  filter_upwards [he] with p hp
  obtain ⟨hp,hp',hd⟩ := hp
  rw [one_div,log_inv,← depth]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [log_le_sub_one_of_pos (constant_pos hp hp'.le)]

end RulerGrid
#print axioms RulerGrid.first_order
