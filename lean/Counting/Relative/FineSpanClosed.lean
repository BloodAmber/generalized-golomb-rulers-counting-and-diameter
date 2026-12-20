import Counting.Relative.FineSpanLaw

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

theorem span_closed (hE : IsClosed E) (hv : 0 ≤ v) (hw : v < w)
    (he : ∀ x ∈ E, 0 ≤ x → w ≤ rateFn x) :
    ∀ᶠ n in atTop, ∀ S, nearEnd n S → ∀ b, chance b n S E ≤ exp (-v*loss (layer 1 n)) := by
  obtain ⟨u,hu,hu'⟩ := exists_between hw
  have hh := layer_limit one_pos
  filter_upwards [(Critical.large_deviations linear_profile).1 E hE u w (hv.trans hu.le) hu' he,
    comparison,log_band,hh.eventually Layers.Scale.positive,
    (log_limit.comp hh).inv_tendsto_atTop.eventually
      (gt_mem_nhds (sub_pos.mpr hu))] with n h hc hl hk hi
  intro S hs b
  let K := layer 1 n
  have hp := pop_pos b (hc S hs).1
  have ht := Deletion.positive_count n lmCap
  have hm := (abs_le.mp (hl S hs (pop b S) (by cases b <;> simp [pop]))).1
  have hb : 0 < loss K := div_pos (sq_pos_of_pos hk.1) hk.2
  have hW : scale K ≤ (u-v)*loss K := by
    rw [scale,div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right (le_of_lt hi) hb.le
  rw [chance,div_le_iff₀ hp]
  apply (Nat.cast_le.mpr (event_le hs.1 b E)).trans
  have hn := (div_le_iff₀ ht).mp h
  apply hn.trans
  rw [← exp_log ht,← exp_log hp,← exp_add,← exp_add,exp_le_exp]
  change -u*loss K + log (intervals n) ≤ -v*loss K + log (pop b S)
  change -scale K ≤ log (pop b S) - log (intervals n) at hm
  linarith only [hm,hW]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.span_closed
