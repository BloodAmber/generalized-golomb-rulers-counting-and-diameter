import Counting.Complements.BandTransform

namespace ComplementPairs.Stage.Threshold
open Adjacency Greedy Finset Real
noncomputable section

open LocalChain

namespace BandData
variable (s : BandData)

def short (n : ℕ) : ℕ := ⌈4*log ((n:ℝ)+1)⌉₊

def smallCost := ∀ i, biased s.T s.ws s.z
    (fun w => ∑ j ∈ s.group i, s.cost (row s.T w) j) ≤ 1/10

lemma good_of_cost (h : s.smallCost) : s.chain.Good (4/5) (1/10) := by
  refine ⟨?_,by norm_num,by norm_num,by norm_num,by norm_num⟩
  intro i
  refine le_trans ?_ (h i)
  apply bias_mono s.hz.le
  intro w
  change 1 - exp (-(∑ j ∈ s.group i, s.cost (row s.T w) j)) ≤ _
  linarith [add_one_le_exp (-(∑ j ∈ s.group i, s.cost (row s.T w) j))]

lemma schedule_bound (n : ℕ) :
    (n:ℝ) * ((2*(1/10:ℝ)/(4/5)^4)^short n/(4/5)) ≤ 5/(4*((n:ℝ)+1)) := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  have he : 2*(1/10:ℝ)/(4/5)^4 ≤ exp (-(1/2)) := by
    linarith [add_one_le_exp (-(1/2))]
  have hl : 4*log ((n:ℝ)+1) ≤ (short n:ℝ) := Nat.le_ceil _
  have hh : (2*(1/10:ℝ)/(4/5)^4)^short n ≤ 1/((n:ℝ)+1)^2 := by
    refine (pow_le_pow_left₀ (by norm_num) he _).trans ?_
    rw [← exp_nat_mul,one_div (((n:ℝ)+1)^2),← exp_log (pow_pos hp 2),← exp_neg,exp_le_exp,log_pow]
    push_cast
    linarith
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 4/5)) (Nat.cast_nonneg n))
  rw [← mul_div_assoc,← mul_div_assoc,div_div_eq_mul_div,div_mul_eq_mul_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

/-- The entire distance band, including cells crossing group boundaries.
The input bounds are local expected costs under the tilt. -/
theorem short_bound (h : s.smallCost) :
    |log (s.transform / s.chain.window s.size (short s.size))| ≤
      5/(4*((s.size:ℝ)+1)) :=
  (s.transform_bound (s.good_of_cost h) _).trans (schedule_bound _)

open Filter Topology

theorem short_limit (S : ℕ → BandData) (hs : ∀ᶠ n in atTop, (S n).smallCost)
    (hn : Tendsto (fun n => (S n).size) atTop atTop) :
    Tendsto (fun n => (S n).transform /
      (S n).chain.window (S n).size (short (S n).size)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => ((S n).size:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hu : Tendsto (fun n => 5/(4*(((S n).size:ℝ)+1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n => by linarith [Nat.cast_nonneg (α:=ℝ) (S n).size]) ht)
  have hl : Tendsto (fun n => log ((S n).transform /
      (S n).chain.window (S n).size (short (S n).size))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hs,hu.eventually (gt_mem_nhds hδ)] with n h he
    rw [Real.dist_eq,sub_zero]
    exact ((S n).short_bound h).trans_lt he
  have g := hl.rexp
  rw [exp_zero] at g
  apply g.congr'
  filter_upwards [hs] with n h
  apply exp_log
  rw [(S n).whole le_rfl]
  exact div_pos (Chain.Z_pos ((S n).good_of_cost h) _ _) (exp_pos _)

end BandData

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.BandData.good_of_cost
#print axioms ComplementPairs.Stage.Threshold.BandData.short_bound
#print axioms ComplementPairs.Stage.Threshold.BandData.short_limit
