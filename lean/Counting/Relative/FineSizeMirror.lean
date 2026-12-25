import Counting.Relative.EdgeCompact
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

theorem feasible_mirror (hc : IsCompact E) (hv : 0 < v) :
    ∀ᶠ n in atTop, ∀ r, depthAt n r ∈ E → ∀ S, nearEnd n S → LMTransfer.firstSpan (r+1) ≤ S →
      (LMTransfer.fixed (r+1) S:ℝ) ≤ LMTransfer.N (r+1) S * exp (-v*loss (layer 1 n)) := by
  obtain ⟨u,hu⟩ := (hc.image (show Continuous rateFn by unfold rateFn; fun_prop)).bddAbove
  let t := |u|+v+1
  have ht : 0 < t := by unfold t; positivity
  filter_upwards [pal_speed ht,uniform_feasible hc one_pos,
    comparison,(layer_limit one_pos).eventually Layers.Scale.positive] with n h hj hcomp hK
  intro r hr S hs hfeas
  have hI : rateFn (depthAt n r) ≤ u := hu (Set.mem_image_of_mem rateFn hr)
  obtain ⟨hx,_,ha⟩ := hj r hr S hs hfeas false
  let m := r+1
  have hm := in_support hx
  have he : (LMTransfer.fixed m S:ℝ) ≤ symmetric S := by
    apply Nat.cast_le.mpr
    exact single_le_sum (f:=fun i => LMTransfer.fixed i S) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_of_le hm))
  apply (he.trans (h S hs)).trans
  have hN : 0 < (LMTransfer.N m S:ℝ) := Nat.cast_pos.mpr hx
  have hD : 0 < (directed S:ℝ) := Nat.cast_pos.mpr (directed_pos (hcomp S hs).1)
  have hB : 0 < loss (layer 1 n) := div_pos (sq_pos_of_pos hK.1) hK.2
  change |log ((LMTransfer.N m S:ℝ)/directed S)/loss (layer 1 n)+rateFn (depthAt n r)| < 1 at ha
  rw [log_div hN.ne' hD.ne'] at ha
  have hl := (lt_div_iff₀ hB).mp (sub_lt_iff_lt_add.mpr (abs_lt.mp ha).1)
  change (directed S:ℝ)*exp _ ≤ (LMTransfer.N m S:ℝ)*exp _
  rw [← exp_log hN,← exp_log hD,← exp_add,← exp_add,exp_le_exp]
  unfold t
  linarith only [hl,mul_le_mul_of_nonneg_right (hI.trans (le_abs_self u)) hB.le]

theorem size_mirror (hc : IsCompact E) (hp : ∀ d ∈ E, 0 < d) (hv : 0 < v) :
    ∀ᶠ n in atTop, ∀ r, depthAt n r ∈ E → ∀ S, nearEnd n S →
      (LMTransfer.fixed (r+1) S:ℝ) ≤ LMTransfer.N (r+1) S * exp (-v*loss (layer 1 n)) := by
  filter_upwards [feasible_mirror hc hv,uniform_joint hc hp one_pos] with n h hj
  intro r hr S hs
  apply h r hr S hs
  by_contra! hlt
  have hx : 0 < LMTransfer.N (r+1) S := (hj r hr S hs false).1
  exact (ne_of_gt hx) ((LMTransfer.firstSpan_spec (r+1)).2 S hlt)

#print axioms feasible_mirror
end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.size_mirror
