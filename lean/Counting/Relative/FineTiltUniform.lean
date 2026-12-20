import Counting.Relative.FineTiltRange

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open LMScale (base base_large base_pow)
open Layers Marks MarkTilt
variable {K n H m S R : ℕ} {c d ε v : ℝ} {E : Set ℝ}

theorem tilt_uniform (hc : IsCompact E) (hp : ∀ d ∈ E, 0 < d) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r, depthAt n r ∈ E → ∀ S < n, r+1 ≤ S →
      ∀ H : ℕ, let K := layer 1 n
      ε*scale K ≤ H → (short H (r+1) S:ℝ)-LMTransfer.N (r+1) S ≤
        exp (mainTerm 1 K + (π^2/6-rateFn (depthAt n r)+ε)*loss K - H*(log K/6)) := by
  apply compact_sizes hc
  intro d hd r hr
  obtain ⟨c,hc',heq⟩ := tilt_opt (hp d hd)
  have hh := layer_limit one_pos
  have ht := ((((Critical.rate_limit hc' 0).comp hh).add (hr.const_mul (c-1))).add
    ((log_limit.inv_tendsto_atTop.const_mul 2).comp hh)).add
      ((show Continuous rateFn by unfold rateFn; fun_prop).continuousAt.tendsto.comp hr)
  rw [mul_zero,zero_div,add_zero,mul_zero,add_zero,heq,sub_add_cancel] at ht
  filter_upwards [hh.eventually (tilt_ready hc' he),hh.eventually control,
    ht.eventually (gt_mem_nhds (show π^2/6 < π^2/6+ε by linarith))] with n hm hctl hu
  intro S hs hm' H K hH
  obtain ⟨R,h,hR,h4,hpass⟩ := hm
  have hn := (layer_bracket one_pos n).2
  rw [one_mul] at hn
  apply (tilt_span h hR hctl h4 hn (hpass H hH) hs.le (hm'.trans_lt hs)).trans
  apply exp_le_exp.mpr
  rw [sub_le_sub_iff_right,add_le_add_iff_left]
  apply mul_le_mul_of_nonneg_right
  · change Critical.rate c 0 K + (c-1)*depthAt n (r n) + 2*(log K)⁻¹ +
      rateFn (depthAt n (r n)) < π^2/6+ε at hu
    change Critical.rate c 0 K + (c-1)*depthAt n (r n) + 2*(log K)⁻¹ ≤ _
    linarith
  exact div_nonneg (sq_nonneg _) (by have : 12000000 ≤ log K := h.hl; linarith)

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.tilt_uniform
