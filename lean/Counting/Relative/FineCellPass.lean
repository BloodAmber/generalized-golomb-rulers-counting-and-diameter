import Counting.Relative.EdgeCompact
import Counting.Relative.FineCellTest

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open LMScale (base base_large base_pow)
open Layers Marks MarkTilt
variable {K n H m S R : ℕ} {c d ε v : ℝ} {E : Set ℝ}

variable {r : ℕ}

variable {f : Reading}

theorem cell_pass (hc : IsCompact E)
    (hf : precise f) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r, depthAt n r ∈ E → ∀ S, nearEnd n S → LMTransfer.firstSpan (r+1) ≤ S →
      ∀ H : ℕ, ε*scale (layer 1 n) ≤ H → certified f n r S H := by
  have hh := layer_limit one_pos
  have ha : 0 < ε/24 := by positivity
  filter_upwards [hf,grid_good hc he ha,uniform_feasible hc ha,
    hh.eventually Layers.Scale.positive,(large_scale.comp hh).eventually (eventually_ge_atTop 2),
    (log_limit.comp hh).eventually (eventually_ge_atTop (36/ε))] with n hu hg hj hK hw hl
  intro r hr S hs hfeas H hH
  let K := layer 1 n
  have hB : 0 < loss K := div_pos (sq_pos_of_pos hK.1) hK.2
  have hlog : 0 < log K := hK.2
  obtain ⟨q,hq,hc'⟩ := hg r hr H hH
  obtain ⟨hx,hx',_⟩ := hj r hr S hs hfeas false
  have hN : 0 < (LMTransfer.N (r+1) S:ℝ) := Nat.cast_pos.mpr hx
  have hT : 0 < short H (r+1) S := lt_of_lt_of_le hx (exact_le H _ _)
  refine ⟨hT,q,hq,?_⟩
  have hm : 2 ≤ cellMargin n r S H q := by
    have h1 := log_le_log hN (Nat.cast_le.mpr (exact_le H (r+1) S))
    change |(log (LMTransfer.N (r+1) S)-mainTerm 1 K)/loss K -
      (π^2/6-rateFn (depthAt n r))| < ε/24 at hx'
    have h2 := (lt_div_iff₀ hB).mp (lt_sub_iff_add_lt.mp (abs_lt.mp hx').1)
    have h3 := mul_lt_mul_of_pos_right hc' hB
    change ε*scale K ≤ H at hH
    have h4 := mul_le_mul_of_nonneg_right hH hlog.le
    rw [mul_assoc,scale,div_mul_cancel₀ _ hlog.ne'] at h4
    change 2 ≤ scale K at hw
    change 36/ε ≤ log K at hl
    have h5 := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hl) (by linarith : 0 ≤ scale K)
    rw [mul_comm (log K),mul_assoc,scale, mul_div_cancel₀ _ hlog.ne'] at h5
    change 2 ≤ log (short H (r+1) S) -
      (mainTerm 1 K + coeff K q (depthAt n r)*loss K - H*(log K/6)+2*scale K)
    unfold K scale at *
    linarith only [h1,h2,h3,h4,h5,hw]
  linarith [(abs_le.mp (hu r S H q hq hT)).1]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.cell_pass
