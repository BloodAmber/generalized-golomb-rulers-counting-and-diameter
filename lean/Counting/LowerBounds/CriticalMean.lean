import Counting.LowerBounds.CriticalSlope

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers.Scale MarkTilt Deletion
open scoped Topology
variable {K n j : ℕ} {f : ℕ → ℕ} {c d r s t u v : ℝ}

variable {C : ℕ → ℝ}

lemma secant (hf : Profile f s) (hc : 0 < c) (hC : Tendsto C atTop (𝓝 c))
    (ht : 0 < t) (hne : t ≠ c) :
    Tendsto (fun n => (pressure f t n-pressure f (C n) n)/(t-C n)) atTop
      (𝓝 (s/6-π^2/6/(t*c))) := by
  have h := ((pressure_limit hf ht tendsto_const_nhds).sub (pressure_limit hf hc hC)).div
    (hC.const_sub t) (sub_ne_zero.mpr hne)
  convert h using 2
  field_simp [sub_ne_zero.mpr hne]
  ring

theorem slope_limit (hf : Profile f s) (hc : 0 < c) (hC : Tendsto C atTop (𝓝 c)) :
    Tendsto (fun n => slope f (C n) n) atTop (𝓝 (s/6-π^2/6/c^2)) := by
  rw [sq c]
  have h : ContinuousAt (fun t => s/6-π^2/6/(t*c)) c := by fun_prop (disch:=positivity)
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨t,ht,hp,hu⟩ := ((show ∀ᶠ t : ℝ in 𝓝[<] c, t < c from self_mem_nhdsWithin).and
      (((show ∀ᶠ t in 𝓝 c, 0 < t from lt_mem_nhds hc).filter_mono nhdsWithin_le_nhds).and
        (h.continuousWithinAt.eventually (lt_mem_nhds hx)))).exists
    filter_upwards [(secant hf hc hC hp ht.ne).eventually (lt_mem_nhds hu),
      hC.eventually (lt_mem_nhds ht),speed.eventually (eventually_gt_atTop 0)] with n hn hl hs
    exact hn.trans_le ((div_le_iff_of_neg (sub_neg.mpr hl)).mpr
      (by rw [mul_comm]; exact support f (C n) t n hs))
  intro x hx
  obtain ⟨t,ht,hu⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] c, c < t from self_mem_nhdsWithin).and
    (h.continuousWithinAt.eventually (gt_mem_nhds hx))).exists
  filter_upwards [(secant hf hc hC (hc.trans ht) ht.ne').eventually (gt_mem_nhds hu),
    hC.eventually (gt_mem_nhds ht),speed.eventually (eventually_gt_atTop 0)] with n hn hl hs
  exact lt_of_le_of_lt ((le_div_iff₀ (sub_pos.mpr hl)).mpr
    (by rw [mul_comm]; exact support f (C n) t n hs)) hn

end RulerInterval.Critical
#print axioms RulerInterval.Critical.slope_limit
