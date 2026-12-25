import Counting.Relative.FineCellRatio
import Counting.Relative.FineTables

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open LMScale (base base_large base_pow)
open Layers Marks MarkTilt
variable {K n H m S R : ℕ} {c d ε v : ℝ} {E : Set ℝ}

variable {r : ℕ}

variable {f : Reading}

theorem cell_tables (hc : IsCompact E)
    (hf : precise f) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r, depthAt n r ∈ E → ∀ S, nearEnd n S → LMTransfer.firstSpan (r+1) ≤ S →
      (tables n (cellStop f n r S):ℝ) ≤ exp (ε*loss (layer 1 n)) := by
  filter_upwards [cell_stop hc hf one_pos,cell_stop hc hf (show 0 < ε/2/3 by positivity),
    small_tables he] with n h1 h2 ht
  intro r hr S hs hfeas
  exact ht _ (h1 r hr S hs hfeas).2 (h2 r hr S hs hfeas).2

theorem adaptive_cells (hc : IsCompact E) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ r, depthAt n r ∈ E → ∀ S, nearEnd n S → LMTransfer.firstSpan (r+1) ≤ S →
      let K := layer 1 n
      let H := cellStop cellMargin n r S
      let m := r+1
      (H:ℝ)+1 ≤ ε*scale K ∧
      (tables n H:ℝ) ≤ exp (ε*loss K) ∧
      1 ≤ (short H m S:ℝ)/LMTransfer.N m S ∧
      (short H m S:ℝ)/LMTransfer.N m S ≤ 1+exp (-scale K) ∧
      |(short H m S:ℝ)/(2*(classesAt m S).card)-1| ≤ exp (-scale K) := by
  intro ε he
  filter_upwards [cell_stop hc exact_reading he,cell_tables hc exact_reading he,
    cell_ratio hc exact_reading] with n h1 h2 h3
  intro r hr S hs hfeas
  exact ⟨(h1 r hr S hs hfeas).2,h2 r hr S hs hfeas,h3 r hr S hs hfeas⟩

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.cell_tables
#print axioms RulerInterval.Relative.Fine.adaptive_cells
