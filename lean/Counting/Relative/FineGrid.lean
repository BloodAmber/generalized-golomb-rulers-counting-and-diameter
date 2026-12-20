import Counting.Relative.FineTiltRatio

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open LMScale (base base_large base_pow)
open Layers Marks MarkTilt
variable {K n H m S R : ℕ} {c d ε v : ℝ} {E : Set ℝ}

variable {r : ℕ}

lemma grid_approx (hd : 0 < d) (he : 0 < ε) :
    ∃ q : ℚ, 0 < (q:ℝ) ∧ π^2/6/q + ((q:ℝ)-1)*d + rateFn d < π^2/6+ε := by
  obtain ⟨c,hc,heq⟩ := tilt_opt hd
  have hf : ContinuousAt (fun x : ℝ => π^2/6/x+(x-1)*d+rateFn d) c := by
    fun_prop (disch := exact hc.ne')
  have h := hf.eventually (gt_mem_nhds (show π^2/6/c+(c-1)*d+rateFn d < π^2/6+ε by linarith))
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨q,h1,h2⟩ := exists_rat_btwn (show c < c+δ by linarith)
  exact ⟨q,hc.trans h1,hball (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr h1)]; linarith)⟩

def grid (K H : ℕ) (q : ℚ) :=
  q.num.natAbs ≤ K ∧ q.den ≤ K ∧ ∃ R < K, TiltRange K R q ∧
    4 ≤ (q:ℝ)*log K ∧ 2*(R*K) ≤ H

def coeff (K : ℕ) (q : ℚ) (d : ℝ) :=
  Critical.rate q 0 K + ((q:ℝ)-1)*d + 2*(log K)⁻¹

lemma grid_good (hc : IsCompact E) (hp : ∀ d ∈ E, 0 < d)
    (he : 0 < ε) (hv : 0 < v) :
    ∀ᶠ n in atTop, ∀ r, depthAt n r ∈ E →
      let K := layer 1 n
      ∀ H : ℕ, ε*scale K ≤ H → ∃ q : ℚ, grid K H q ∧
        coeff K q (depthAt n r) + rateFn (depthAt n r) < π^2/6+v := by
  apply compact_sizes hc
  intro d hd r hr
  obtain ⟨q,hq,hnear⟩ := grid_approx (hp d hd) hv
  have hh := layer_limit one_pos
  have ht := ((((Critical.rate_limit hq 0).comp hh).add (hr.const_mul ((q:ℝ)-1))).add
    ((log_limit.inv_tendsto_atTop.const_mul 2).comp hh)).add
      ((show Continuous rateFn by unfold rateFn; fun_prop).continuousAt.tendsto.comp hr)
  rw [mul_zero,zero_div,add_zero,mul_zero,add_zero] at ht
  filter_upwards [hh.eventually (tilt_ready hq he),hh.eventually (eventually_ge_atTop q.den),
    hh.eventually (eventually_ge_atTop q.num.natAbs),ht.eventually (gt_mem_nhds hnear)]
    with n ht' h1 h2 h3
  intro K H hH
  obtain ⟨R,h,hR,h4,hpass⟩ := ht'
  exact ⟨q,⟨h2,h1,R,hR,h,h4,hpass H hH⟩,h3⟩

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.grid_good
