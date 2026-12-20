import Counting.LowerBounds.CriticalMean
import Counting.LowerBounds.DeletionDistance

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers.Scale MarkTilt Deletion
open scoped Topology
variable {K n j : ℕ} {f : ℕ → ℕ} {c d r s t u v : ℝ}

variable {C H : ℕ → ℝ}

theorem mean_limit (hf : Profile f s) (hc : 0 < c) (hC : Tendsto C atTop (𝓝 c)) :
    Tendsto (fun n => (meanMarks f (C n) n-(layer 1 n:ℝ)^2/2)/widthAt n)
      atTop (𝓝 (s/6-π^2/6/c^2)) := by
  apply (slope_limit hf hc hC).congr'
  filter_upwards [(layer_limit one_pos).eventually positive] with n hk
  unfold slope widthAt unit size
  field_simp [hk.1.ne',hk.2.ne']
  ring

def changeWeight (C H : ℕ → ℝ) (n : ℕ) := C n + H n/log (layer 1 n)

theorem response (hf : Profile f s) (hc : 0 < c) (hC : Tendsto C atTop (𝓝 c))
    (hH : Tendsto H atTop (𝓝 t)) :
    Tendsto (fun n => (log (partition f (changeWeight C H n) n)-log (partition f (C n) n)
      - H n*((layer 1 n:ℝ)^2/2))/widthAt n) atTop (𝓝 (t*(s/6-π^2/6/c^2))) := by
  have hD : Tendsto (changeWeight C H) atTop (𝓝 c) := by
    simpa only [mul_zero,add_zero,div_eq_mul_inv,changeWeight,Function.comp_def] using
      hC.add (hH.mul (log_limit.comp (layer_limit one_pos)).inv_tendsto_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hH.mul (mean_limit hf hc hC))
    (hH.mul (mean_limit hf hc hD))
  · filter_upwards [(layer_limit one_pos).eventually positive] with n hk
    have h := support_log f (C n) (changeWeight C H n) n
    rw [changeWeight,add_sub_cancel_left,div_mul_cancel₀ _ hk.2.ne'] at h
    rw [← mul_div_assoc _ _ (widthAt n),mul_sub]
    exact div_le_div_of_nonneg_right (by unfold changeWeight; linarith only [h]) (by
      unfold widthAt unit
      exact mul_nonneg hk.1.le (div_nonneg hk.1.le (sq_nonneg _)))
  filter_upwards [(layer_limit one_pos).eventually positive] with n hk
  have h := support_log f (changeWeight C H n) (C n) n
  rw [show (C n-changeWeight C H n)*log (layer 1 n) = -H n by
    unfold changeWeight
    rw [show C n-(C n+H n/log (layer 1 n)) = -(H n/log (layer 1 n)) by ring,neg_mul,div_mul_cancel₀ _ hk.2.ne']] at h
  rw [← mul_div_assoc _ _ (widthAt n),mul_sub]
  apply div_le_div_of_nonneg_right _ (by
    unfold widthAt unit
    exact mul_nonneg hk.1.le (div_nonneg hk.1.le (sq_nonneg _)))
  linarith only [h]

end RulerInterval.Critical
#print axioms RulerInterval.Critical.mean_limit
#print axioms RulerInterval.Critical.response
