import Counting.Relative.FineSizeCompact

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

theorem uniform_joint (hc : IsCompact E) (hp : ∀ d ∈ E, 0 < d) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r, depthAt n r ∈ E → ∀ S, nearEnd n S → ∀ b : Bool,
      let x := cell b (r+1) S
      let I := rateFn (depthAt n r)
      0 < x ∧ |score n x - (π^2/6-I)| < ε ∧
        |log ((x:ℝ)/pop b S)/loss (layer 1 n) + I| < ε := by
  apply compact_sizes hc
  intro d hd r hr
  have hm := depth_limit r hr
  have hd' := hp d hd
  have ht := (show Continuous rateFn by unfold rateFn; fun_prop).continuousAt.tendsto.comp hr
  have hrate : π^2/6-rateFn d = 2*√(π^2/6)*√d-d := by
    unfold rateFn
    linarith [Real.sq_sqrt hd'.le,Real.sq_sqrt (by positivity : 0 ≤ π^2/6)]
  filter_upwards [joint hd' hm (half_pos he),point hd' hm (half_pos he),
    Metric.tendsto_nhds.mp ht (ε/2) (half_pos he)] with n hj hpt h
  intro S hs b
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
#print axioms RulerInterval.Relative.Fine.uniform_joint
