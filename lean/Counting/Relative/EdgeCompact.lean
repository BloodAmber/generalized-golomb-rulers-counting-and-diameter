import Counting.Relative.EdgeJoint
import Counting.LowerBounds.CriticalMaximum

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open Layers Marks MarkTilt
variable {r : ℕ → ℕ} {ε : ℝ}

lemma feasible_depth {n r : ℕ} (h : LMTransfer.firstSpan (r+1) < n)
    (hk : 0 < (layer 1 n:ℝ) ∧ 0 < log (layer 1 n)) :
    gapDeficit (layer 1 n) (Critical.maximum lmCap n) ≤ depthAt n r := by
  obtain ⟨A,ha⟩ := card_pos.mp ((LMTransfer.firstSpan_spec (r+1)).1.trans_le
    (fixed_upper h (r+1)))
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  have hu : r+2 ≤ Critical.maximum lmCap n := he ▸ le_sup (f:=Finset.card) ha
  obtain ⟨h1,h2⟩ := hk
  exact div_le_div_of_nonneg_right (sub_le_sub_left (Nat.cast_le.mpr hu) _)
    (by unfold unit; positivity)

theorem uniform_feasible {E : Set ℝ} (hc : IsCompact E) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r, depthAt n r ∈ E → ∀ S, nearEnd n S →
      LMTransfer.firstSpan (r+1) ≤ S → ∀ b : Bool,
      let x := cell b (r+1) S
      let I := rateFn (depthAt n r)
      0 < x ∧ |score n x - (π^2/6-I)| < ε ∧
        |log ((x:ℝ)/pop b S)/loss (layer 1 n) + I| < ε := by
  apply compact_sizes hc
  intro d _ r hr
  have ht := (show Continuous rateFn by unfold rateFn; fun_prop).continuousAt.tendsto.comp hr
  rcases lt_trichotomy d 0 with hd|rfl|hd
  · have hu := Critical.maximum_limit linear_profile
    rw [neg_zero,zero_div] at hu
    filter_upwards [hr.eventually (gt_mem_nhds (show d < d/2 by linarith)),
      hu.eventually (lt_mem_nhds (show d/2 < 0 by linarith)),
      (layer_limit one_pos).eventually Layers.Scale.positive] with n h1 h2 hk
    intro S hs hfeas
    exact False.elim ((not_lt_of_ge (feasible_depth (hfeas.trans_lt hs.1) hk)) (h1.trans h2))
  · filter_upwards [edge_joint hr (half_pos he),
      Metric.tendsto_nhds.mp ht (ε/2) (half_pos he)] with n hj h
    intro S hs hfeas b
    dsimp only
    obtain ⟨hp,h1,h2⟩ := hj S hs hfeas b
    have h0 : rateFn 0 = π^2/6 := by
      unfold rateFn
      rw [Real.sqrt_zero,zero_sub,neg_sq,Real.sq_sqrt (by positivity)]
    rw [Real.dist_eq,Function.comp_apply,h0,abs_lt] at h
    rw [abs_lt] at h1 h2
    refine ⟨hp,abs_lt.mpr ?_,abs_lt.mpr ?_⟩
    · constructor <;> linarith only [h,h1]
    constructor <;> linarith only [h,h2]
  have hm := depth_limit r hr
  have hrate : π^2/6-rateFn d = 2*√(π^2/6)*√d-d := by
    unfold rateFn
    linarith [Real.sq_sqrt hd.le,Real.sq_sqrt (by positivity : 0 ≤ π^2/6)]
  filter_upwards [joint hd hm (half_pos he),point hd hm (half_pos he),
    Metric.tendsto_nhds.mp ht (ε/2) (half_pos he)] with n hj hpt h
  intro S hs _ b
  dsimp only
  obtain ⟨hpos,h1⟩ := hj S hs _ (cell_size b _ _)
  have h2 := (hpt S hs b).2
  rw [Real.dist_eq,Function.comp_apply,abs_lt] at h
  rw [← hrate,abs_lt] at h1
  rw [abs_lt] at h2
  refine ⟨hpos,abs_lt.mpr ?_,abs_lt.mpr ?_⟩
  · constructor <;> linarith only [h,h1]
  constructor <;> linarith only [h,h2]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.feasible_depth
#print axioms RulerInterval.Relative.Fine.uniform_feasible
