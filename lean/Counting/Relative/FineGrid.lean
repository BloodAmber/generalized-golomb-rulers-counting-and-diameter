import Counting.Relative.FineTiltRange

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open LMScale (base base_large base_pow)
open Layers Marks MarkTilt
variable {K n H m S R : ℕ} {c d ε v : ℝ} {E : Set ℝ}

variable {r : ℕ}

lemma grid_approx (he : 0 < ε) :
    ∃ q : ℚ, 0 < (q:ℝ) ∧ π^2/6/q + ((q:ℝ)-1)*d + rateFn d < π^2/6+ε := by
  by_cases hd : 0 < d
  · obtain ⟨c,hc,heq⟩ := tilt_opt hd
    have hf : ContinuousAt (fun x : ℝ => π^2/6/x+(x-1)*d+rateFn d) c := by
      fun_prop (disch := exact hc.ne')
    have h := hf.eventually (gt_mem_nhds (show π^2/6/c+(c-1)*d+rateFn d < π^2/6+ε by linarith))
    obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp h
    obtain ⟨q,h1,h2⟩ := exists_rat_btwn (show c < c+δ by linarith)
    exact ⟨q,hc.trans h1,hball (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr h1)]; linarith)⟩
  · push_neg at hd
    have hrate : rateFn d = π^2/6 := by
      unfold rateFn
      rw [Real.sqrt_eq_zero_of_nonpos hd,zero_sub,neg_sq,Real.sq_sqrt (by positivity)]
    obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (π^2/6/ε))
    have h1 : (1:ℝ) < N := (le_max_left _ _).trans_lt hN
    have h2 : π^2/6/ε < N := (le_max_right _ _).trans_lt hN
    have hpos : (0:ℝ) < N := by linarith
    refine ⟨(N:ℚ),by exact_mod_cast hpos,?_⟩
    have hq : ((N:ℚ):ℝ) = (N:ℝ) := by norm_cast
    rw [hq,hrate]
    have hdiv : π^2/6/(N:ℝ) < ε :=
      (div_lt_iff₀ hpos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ he).mp h2)
    have hmul : ((N:ℝ)-1)*d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hd
    linarith

def grid (K H : ℕ) (q : ℚ) :=
  q.num.natAbs ≤ K ∧ q.den ≤ K ∧ ∃ R < K, TiltRange K R q ∧
    4 ≤ (q:ℝ)*log K ∧ 2*(R*K) ≤ H

def coeff (K : ℕ) (q : ℚ) (d : ℝ) :=
  Critical.rate q 0 K + ((q:ℝ)-1)*d + 2*(log K)⁻¹

lemma grid_good (hc : IsCompact E)
    (he : 0 < ε) (hv : 0 < v) :
    ∀ᶠ n in atTop, ∀ r, depthAt n r ∈ E →
      let K := layer 1 n
      ∀ H : ℕ, ε*scale K ≤ H → ∃ q : ℚ, grid K H q ∧
        coeff K q (depthAt n r) + rateFn (depthAt n r) < π^2/6+v := by
  apply compact_sizes hc
  intro d _ r hr
  obtain ⟨q,hq,hnear⟩ := grid_approx (d:=d) hv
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
