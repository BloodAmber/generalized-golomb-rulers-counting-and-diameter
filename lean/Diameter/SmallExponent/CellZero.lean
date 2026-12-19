import Diameter.SmallExponent.CellSmallLower
noncomputable section
namespace RulerGrid
open Real Filter Topology

theorem small_lower {y : ℝ} (hy : y < 1) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, y < constant p := by
  obtain ⟨M,hm,hy'⟩ := ((eventually_gt_atTop 0).and
    (mass_infty.eventually (lt_mem_nhds hy))).exists
  obtain ⟨T,ht,hy''⟩ := ((eventually_gt_atTop 0).and
    ((scale_infty M).eventually (lt_mem_nhds hy'))).exists
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,
    ((lower_at_zero hm ht).eventually (lt_mem_nhds hy'')).filter_mono nhdsWithin_le_nhds]
    with p hp hp' he
  exact he.trans_le (edge_lower hp hp'.le hm ht)

theorem zero_limit : Tendsto constant (𝓝[>] 0) (𝓝 1) :=
  tendsto_order.2 ⟨fun _ => small_lower, fun _ => small_upper⟩

end RulerGrid
#print axioms RulerGrid.zero_limit
