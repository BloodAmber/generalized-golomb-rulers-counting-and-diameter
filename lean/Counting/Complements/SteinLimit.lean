import Counting.Complements.SteinRelative
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace ComplementPairs.Stage.Threshold
open Polynomial Adjacency Finset Greedy Real RulerInterval.Pairs
noncomputable section


open Filter Topology

lemma err_limit : Tendsto (fun K : ℕ => err K / √(K:ℝ)) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop
  have g := tendsto_const_nhds.div_atTop (a:=(10:ℝ))
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def,err,add_div,mul_div_assoc,Real.sqrt_eq_rpow,
    mul_zero,add_zero] using g.add (h.const_mul 8)

theorem first_limit (t : ℕ → ℕ) (ht : ∀ᶠ K in atTop, t K ≤ K) :
    Tendsto (fun K => fraction K (t K) / approx K (t K)) atTop (𝓝 1) := by
  have h := (err_limit.const_mul (8*amp)).eventually (gt_mem_nhds (show 8*amp*0 < 1 by simp))
  have g := err_limit.const_mul (16*amp^2/radius)
  rw [mul_zero] at g
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop 2,ht,h,g.eventually (gt_mem_nhds hε)] with K hk hu hd ge
  rw [Real.dist_eq]
  have hc : 8*amp*err K ≤ √(K:ℝ) := by
    rw [← div_le_one (by positivity : 0 < √(K:ℝ)),mul_div_assoc]
    exact le_of_lt hd
  apply (first_relative hk hu hc).2.trans_lt
  rwa [← div_mul_div_comm]

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.first_limit
