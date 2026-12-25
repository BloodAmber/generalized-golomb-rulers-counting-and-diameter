import Counting.Relative.FineGrid

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open LMScale (base base_large base_pow)
open Layers Marks MarkTilt
variable {K n H m S R : ℕ} {c d ε v : ℝ} {E : Set ℝ}

theorem tilt_uniform (hc : IsCompact E) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r, depthAt n r ∈ E → ∀ S < n, r+1 ≤ S →
      ∀ H : ℕ, let K := layer 1 n
      ε*scale K ≤ H → (short H (r+1) S:ℝ)-LMTransfer.N (r+1) S ≤
        exp (mainTerm 1 K + (π^2/6-rateFn (depthAt n r)+ε)*loss K - H*(log K/6)) := by
  filter_upwards [grid_good hc he he,(layer_limit one_pos).eventually control] with n hg hctl
  intro r hr S hs hm H K hH
  obtain ⟨q,⟨_,_,R,hR,h,h4,hpass⟩,hu⟩ := hg r hr H hH
  have hn := (layer_bracket one_pos n).2
  rw [one_mul] at hn
  apply (tilt_span h hR hctl h4 hn hpass hs.le (hm.trans_lt hs)).trans
  apply exp_le_exp.mpr
  rw [sub_le_sub_iff_right,add_le_add_iff_left]
  apply mul_le_mul_of_nonneg_right
  · change coeff K q (depthAt n r) ≤ _
    linarith only [hu]
  exact div_nonneg (sq_nonneg _) (by have : 12000000 ≤ log K := h.hl; linarith)

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.tilt_uniform
