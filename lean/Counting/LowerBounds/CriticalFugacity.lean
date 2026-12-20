import Counting.LowerBounds.CriticalResponse

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers.Scale MarkTilt Deletion
open scoped Topology
variable {K n j : ℕ} {f : ℕ → ℕ} {c d r s t u v : ℝ}

theorem fixed_weight (hf : Profile f s) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n => (log ((∑ A ∈ sets n f, y^A.card)/(sets n f).card)
      - log y*((layer 1 n:ℝ)^2/2))/widthAt n) atTop (𝓝 (log y*(s/6-π^2/6))) := by
  have h := response hf one_pos (C := fun _ => 1) (H := fun _ => log y)
    tendsto_const_nhds tendsto_const_nhds
  rw [one_pow,div_one] at h
  apply h.congr'
  filter_upwards [(layer_limit one_pos).eventually positive] with n hk
  have he : activity (changeWeight (fun _ => 1) (fun _ => log y) n) (layer 1 n) = y := by
    rw [activity,changeWeight,add_sub_cancel_left,div_mul_cancel₀ _ hk.2.ne',exp_log hy]
  have hp := partition_pos f (changeWeight (fun _ => 1) (fun _ => log y) n) n
  rw [partition,he] at hp
  rw [log_div hp.ne' (positive_count n f).ne',partition,he,partition]
  simp [activity]

end RulerInterval.Critical
#print axioms RulerInterval.Critical.fixed_weight
