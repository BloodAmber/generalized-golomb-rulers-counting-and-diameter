import Counting.Relative.EdgeScale

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open Layers Marks MarkTilt
variable {r : ℕ → ℕ} {ε : ℝ}

theorem edge_lower (hr : Tendsto (fun n => depthAt n (r n)) atTop (𝓝 0)) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S, LMTransfer.firstSpan (r n+1) ≤ S → ∀ x, atSize (r n+1) S x →
      0 < x ∧ -ε < score n x := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp all_span_lower
  have hh := layer_limit one_pos
  have ht := depth_limit r hr
  have hv := (log_limit.comp hh).inv_tendsto_atTop.const_mul (120:ℝ)
  rw [mul_zero] at hv
  filter_upwards [hh.eventually Layers.Scale.positive,
    hh.eventually (eventually_ge_atTop (4*M+4)),
    (log_limit.comp hh).eventually (eventually_ge_atTop 12000000),
    Metric.tendsto_nhds.mp ht 1 one_pos, ht.eventually (gt_mem_nhds (half_pos he)),
    hv.eventually (gt_mem_nhds (half_pos he))] with n hk hK hl hg hd hv'
  let K := layer 1 n
  change 12000000 ≤ log K at hl
  change 120*(log K)⁻¹ < ε/2 at hv'
  rw [Real.dist_eq,sub_zero] at hg
  obtain ⟨h1,h2⟩ := edge_scale hk.1 (by linarith) hg
  have ha : 4*(M:ℝ)+4 ≤ K := by exact_mod_cast hK
  have h3 : (M:ℝ) ≤ r n ∧ 0 < (r n:ℝ) := by
    change (K:ℝ)^2/4 ≤ r n at h1
    constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) M]
  intro S hs x hx
  obtain ⟨hp,hc⟩ := hM (r n) (Nat.cast_le.mp h3.1) S x hs hx
  have hp' : 0 < loss K := div_pos (sq_pos_of_pos hk.1) hk.2
  have hu := edge_tangent hk.1 hk.2 h3.2
  have hb := (div_le_iff₀ hp').mp (edge_power hk.1 hl h2)
  refine ⟨hp,(lt_div_iff₀ hp').mpr ?_⟩
  change gapDeficit K (r n) < ε/2 at hd
  change mainTerm 1 K - gapDeficit K (r n)*loss K ≤ _ at hu
  change -ε * loss K < log x - mainTerm 1 K
  linarith only [hu,hc,hb,mul_lt_mul_of_pos_right hd hp',mul_lt_mul_of_pos_right hv' hp']

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.edge_lower
