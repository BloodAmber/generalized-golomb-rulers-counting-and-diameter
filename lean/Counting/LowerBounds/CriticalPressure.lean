import Counting.LowerBounds.CriticalBracket

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers.Scale MarkTilt Deletion
open scoped Topology
variable {K n j : ℕ} {f : ℕ → ℕ} {c d r s t u v : ℝ}

variable {C : ℕ → ℝ}

lemma moving_upper (hf : Profile f s) (hc : 0 < c) (hC : Tendsto C atTop (𝓝 c))
    (ht : potential s c < t) : ∀ᶠ n in atTop, pressure f (C n) n < t := by
  obtain ⟨w,hw,hw'⟩ := exists_between ht
  obtain ⟨u,v,hu,hu',hv,h1,h2⟩ := brackets s hc hw
  filter_upwards [pressure_upper hf hu h1,pressure_upper hf (hc.trans hv) h2,
    hC.eventually (lt_mem_nhds hu'),hC.eventually (gt_mem_nhds hv),
    speed.eventually (eventually_gt_atTop (log 2/(t-w))),
    speed.eventually (eventually_gt_atTop 0)] with n h1 h2 hl hr he hp
  have hh := bracket f n hl.le hr.le
  rw [centered_exp f _ n hp,centered_exp f _ n hp,centered_exp f _ n hp] at hh
  apply lt_of_mul_lt_mul_right _ hp.le
  apply exp_lt_exp.mp
  apply hh.trans_lt
  have hx := (div_lt_iff₀ (sub_pos.mpr hw')).mp he
  have hu := exp_lt_exp.mpr (mul_lt_mul_of_pos_right h1 hp)
  have hv := exp_lt_exp.mpr (mul_lt_mul_of_pos_right h2 hp)
  apply (add_lt_add hu hv).trans
  rw [← two_mul,← exp_log (by norm_num : (0:ℝ)<2),← exp_add,exp_lt_exp]
  linarith only [hx]

theorem pressure_limit (hf : Profile f s) (hc : 0 < c) (hC : Tendsto C atTop (𝓝 c)) :
    Tendsto (fun n => pressure f (C n) n) atTop (𝓝 (π^2/6/c+c*s/6)) := by
  apply tendsto_order.2
  refine ⟨?_,fun _ ht => moving_upper hf hc hC ht⟩
  intro t ht
  let z := π^2/6
  have hz : 0 < z := by unfold z; positivity
  let d := z/c^2-s/6
  have he : d+s/6 = z/c^2 := sub_add_cancel _ _
  have hd : 0 < d+s/6 := he.symm ▸ (show 0 < z/c^2 by positivity)
  let m := fun n => target d (layer 1 n)
  have hh := layer_limit one_pos
  have hm : Tendsto (fun n => gapDeficit (layer 1 n) (m n)) atTop (𝓝 d) :=
    (target_limit d).comp hh
  have h := (hf.fixed_limit hd hm).add ((hC.const_sub 1).mul (hm.sub (extra.comp hh)))
  rw [sub_zero] at h
  have hu : t < 2*√(π^2/6)*√(d+s/6)-d+(1-c)*d := by
    change t < 2*√z*√(d+s/6)-d+(1-c)*d
    rw [he,Real.sqrt_div hz.le,Real.sqrt_sq hc.le]
    change t < z/c+c*s/6 at ht
    apply lt_of_lt_of_eq ht
    rw [show 2*√z*(√z/c) = 2*z/c by
      rw [← mul_div_assoc,mul_assoc,Real.mul_self_sqrt hz.le]]
    unfold d
    field_simp
    ring
  filter_upwards [h.eventually (lt_mem_nhds hu),hf.positive_fixed hd hm,hh.eventually positive]
    with n hn hp hk
  exact lt_of_lt_of_le hn (pressure_slice hk.1 hk.2 rfl hp.1 (C n))

end RulerInterval.Critical
#print axioms RulerInterval.Critical.pressure_limit
