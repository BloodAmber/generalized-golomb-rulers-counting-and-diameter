import Counting.LowerBounds.CriticalResponse

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers.Scale MarkTilt Deletion
open scoped Topology
variable {K n j : ℕ} {f : ℕ → ℕ} {c d r s t u v : ℝ}

variable {C H : ℕ → ℝ}

theorem relative_ratio (hf : Profile f s) (hc : 0 < c) (hC : Tendsto C atTop (𝓝 c))
    (hH : Tendsto (fun n => H n*widthAt n) atTop (𝓝 t)) :
    Tendsto (fun n => partition f (changeWeight C H n) n /
      (partition f (C n) n * exp (H n*((layer 1 n:ℝ)^2/2)+t*(s/6-π^2/6/c^2))))
      atTop (𝓝 1) := by
  have hw : ∀ᶠ n in atTop, widthAt n ≠ 0 := by
    filter_upwards [(layer_limit one_pos).eventually positive] with n hk
    unfold widthAt unit
    exact (mul_pos hk.1 (div_pos hk.1 (sq_pos_of_pos hk.2))).ne'
  have hh : Tendsto H atTop (𝓝 0) := by
    have he : Tendsto (fun n => (widthAt n)⁻¹) atTop (𝓝 0) :=
      extra.comp (layer_limit one_pos)
    have h := hH.mul he
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hw] with n hn
    exact mul_inv_cancel_right₀ hn _
  let D := changeWeight C H
  have hD : Tendsto D atTop (𝓝 c) := by
    simpa only [mul_zero,zero_mul,add_zero,div_eq_mul_inv,D,changeWeight,Function.comp_def] using
      hC.add (hh.mul (log_limit.comp (layer_limit one_pos)).inv_tendsto_atTop)
  have aux : ∀ E : ℕ → ℝ, Tendsto E atTop (𝓝 c) →
      Tendsto (fun n => H n*(meanMarks f (E n) n-(layer 1 n:ℝ)^2/2))
        atTop (𝓝 (t*(s/6-π^2/6/c^2))) := by
    intro E hE
    apply (hH.mul (mean_limit hf hc hE)).congr'
    filter_upwards [hw] with n hn
    rw [mul_assoc,mul_div_cancel₀ _ hn]
  have hlog : Tendsto (fun n => log (partition f (D n) n)-log (partition f (C n) n)-
      H n*((layer 1 n:ℝ)^2/2)) atTop (𝓝 (t*(s/6-π^2/6/c^2))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (aux C hC) (aux D hD)
    · filter_upwards [(layer_limit one_pos).eventually positive] with n hk
      have h := support_log f (C n) (D n) n
      rw [show (D n-C n)*log (layer 1 n) = H n by
        unfold D changeWeight
        rw [add_sub_cancel_left,div_mul_cancel₀ _ hk.2.ne']] at h
      linarith only [h]
    filter_upwards [(layer_limit one_pos).eventually positive] with n hk
    have h := support_log f (D n) (C n) n
    rw [show (C n-D n)*log (layer 1 n) = -H n by
      rw [← neg_sub,neg_mul]
      unfold D changeWeight
      rw [add_sub_cancel_left,div_mul_cancel₀ _ hk.2.ne']] at h
    linarith only [h]
  have he := (hlog.sub_const (t*(s/6-π^2/6/c^2))).rexp
  rw [sub_self,exp_zero] at he
  apply he.congr
  intro n
  rw [sub_sub,sub_sub,exp_sub,exp_log (partition_pos f (D n) n),exp_add,
    exp_log (partition_pos f (C n) n)]

end RulerInterval.Critical
#print axioms RulerInterval.Critical.relative_ratio
