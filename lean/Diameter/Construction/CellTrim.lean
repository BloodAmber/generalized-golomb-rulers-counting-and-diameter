import Diameter.Construction.CellSpan
noncomputable section
namespace RulerGrid
open Finset Real Filter Topology Sublinear
variable {p b c M : ℝ} {f : ℕ → ℕ} {W : ℕ}

theorem eventual_compress (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 < c) (hbc : c < b)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c))
    (hw : 0 < W) (hm : 0 < M) :
    ∀ᶠ h : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → minimumSpan f n ∈ spans f n →
      b*h*(h:ℝ)^p*(M+5) ≤ n →
      (b*h*(h:ℝ)^p*optimum W p M-2)*(W:ℝ)*h ≤ minimumSpan f n := by
  have hb := hc.trans hbc
  obtain ⟨H,hH⟩ := eventually_atTop.1 (hf.eventually (gt_mem_nhds hbc))
  let D : ℝ := ∑ i ∈ range H, (f i:ℝ)
  have hd : 0 ≤ D := by unfold D; positivity
  have hl (d : ℕ) (hd : 0 < d) (h : H ≤ d) : (f d:ℝ) ≤ b*(d:ℝ)^p :=
    ((div_lt_iff₀ (by positivity)).mp (hH d h)).le
  have hall (d : ℕ) (hd' : 0 < d) : (f d:ℝ) ≤ b*(d:ℝ)^p+D := by
    by_cases h : H ≤ d
    · exact (hl d hd' h).trans (le_add_of_nonneg_right hd)
    apply le_add_of_nonneg_of_le (by positivity)
    exact single_le_sum (f:=fun i => (f i:ℝ)) (fun _ _ => by positivity)
      (mem_range.mpr (lt_of_not_ge h))
  have ht := ((tendsto_rpow_atTop hp).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop hb
  filter_upwards [eventually_ge_atTop H,eventually_gt_atTop 0,
    ht.eventually (eventually_ge_atTop (2*D))] with h hH' hh hd'
  intro n hn hs hsize
  refine span_lower hs hn hh hw hp.le hp' hb hm hd
    (fun d hd => hl d (hh.trans_le hd) (hH'.trans hd)) hall (le_trans ?_ hsize)
  change 2*D ≤ b*(h:ℝ)^p at hd'
  have hu : (2:ℝ)^p ≤ 2 := by
    simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp'
  push_cast
  rw [mul_rpow (by norm_num) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu
    (show 0 ≤ 2*b*h*(h:ℝ)^p by positivity),
    mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α:=ℝ) h)]

end RulerGrid
#print axioms RulerGrid.eventual_compress
