import Counting.Relative.FineSpanLog

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S L D : ℕ}

theorem uniform_third {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S, nearEnd n S →
    ∀ x : ℝ, x = directed S ∨ x = (atSpan S).ncard →
    |(log x-mainTerm 1 (layer 1 n))/loss (layer 1 n)-π^2/6| < ε := by
  have hh := layer_limit one_pos
  filter_upwards [log_band,hh.eventually Layers.Scale.positive,
    (log_limit.comp hh).inv_tendsto_atTop.eventually (gt_mem_nhds (half_pos he)),
    (Metric.tendsto_nhds.mp third_limit) (ε/2) (half_pos he)] with n hb hp hi ht
  intro S hs x hx
  let K := layer 1 n
  have hw := hb S hs x hx
  have hl : 0 < loss K := div_pos (sq_pos_of_pos hp.1) hp.2
  have hu : |(log x-log (intervals n))/loss K| < ε/2 := by
    rw [abs_div,abs_of_pos hl]
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right hw hl.le)
    change loss K/log K/loss K < ε/2
    rw [div_right_comm,div_self hl.ne',one_div]
    exact hi
  rw [Real.dist_eq] at ht
  change |(log (intervals n)-mainTerm 1 K)/loss K-π^2/6| < ε/2 at ht
  change |(log x-mainTerm 1 K)/loss K-π^2/6| < ε
  rw [show (log x-mainTerm 1 K)/loss K-π^2/6 =
      (log x-log (intervals n))/loss K+((log (intervals n)-mainTerm 1 K)/loss K-π^2/6) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith only [hu,ht])

theorem span_third (f : ℕ → ℝ)
    (hf : ∀ S, f S = directed S ∨ f S = (atSpan S).ncard) :
    Tendsto (fun S => let K := layer 1 (S+1)
      (log (f S)-mainTerm 1 K)/loss K) atTop (𝓝 (π^2/6)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht : Tendsto (fun S : ℕ => S+1) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  filter_upwards [ht.eventually (uniform_third he),final_span] with S h hs
  rw [Real.dist_eq]
  exact h S hs _ (hf S)

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.uniform_third
#print axioms RulerInterval.Relative.Fine.span_third
