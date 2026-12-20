import Counting.Relative.FineSingleExcess
import Counting.Relative.FineSpanOpen

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S L D : ℕ}
open Layers Marks
open scoped Classical
open MarkTilt
variable {r : ℕ → ℕ} {d ε v w : ℝ}
variable {E : Set ℝ}

theorem size_excess (hc : IsCompact E) (hp : ∀ d ∈ E, 0 < d) (hv : 0 < v) (he : 0 < ε) :
    ∀ᶠ n in atTop, let K := layer 1 n
    ∀ r, depthAt n r ∈ E → ∀ S, nearEnd n S → ∀ H : ℕ,
      6*(rateFn (depthAt n r)+v+ε)*scale K ≤ H →
      0 < LMTransfer.N (r+1) S ∧
      (short H (r+1) S:ℝ)-LMTransfer.N (r+1) S ≤ LMTransfer.N (r+1) S*exp (-v*loss K) := by
  filter_upwards [single_bound (half_pos he),uniform_joint hc hp (half_pos he),
    (layer_limit one_pos).eventually Layers.Scale.positive] with n h hj hK
  intro K r hr S hs H hH
  obtain ⟨hx,ha,_⟩ := hj r hr S hs false
  have hm := in_support hx
  have hN : 0 < (LMTransfer.N (r+1) S:ℝ) := Nat.cast_pos.mpr hx
  have hB : 0 < loss K := div_pos (sq_pos_of_pos hK.1) hK.2
  have hl : 0 < log K := hK.2
  have hw : 0 < scale K := div_pos hB hl
  have hi : 0 ≤ rateFn (depthAt n r) := sq_nonneg _
  have hmin : ε/2*scale K ≤ H :=
    (mul_le_mul_of_nonneg_right (by linarith : ε/2 ≤ 6*(rateFn (depthAt n r)+v+ε)) hw.le).trans hH
  refine ⟨hx,(h H hmin S hs.1 _ hm).trans ?_⟩
  rw [← exp_log hN,← exp_add,exp_le_exp]
  change |(log (LMTransfer.N (r+1) S)-mainTerm 1 K)/loss K -
    (π^2/6-rateFn (depthAt n r))| < ε/2 at ha
  have hu := (lt_div_iff₀ hB).mp (lt_sub_iff_add_lt.mp (abs_lt.mp ha).1)
  have ht := mul_le_mul_of_nonneg_right hH hl.le
  rw [mul_assoc,scale,div_mul_cancel₀ _ hl.ne'] at ht
  linarith only [hu,ht]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.size_excess
