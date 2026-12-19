import Counting.LowerBounds.LayerOptimal
import Counting.Interval.SoftBasel

noncomputable section
namespace RulerInterval.Layers
open Finset Shannon
variable {T R N L : ℕ} {q : ℕ → ℝ}

open Real Filter
open scoped Topology
variable {a : ℝ}

def part (a : ℝ) (i j : ℕ) :=
  let z := exp (-(a*((j:ℝ)+1)))^(i+1)
  (z-z^2)/((j:ℝ)+1)

lemma partial_curve (ha : 0 < a) (i m : ℕ) :
    ∑ j ∈ range m, part a i j ≤ log (1+exp (-midpoint a i)) := by
  have hx : 0 < a*((i:ℝ)+1) := by positivity
  have he : HasSum (part a i) (log (1+exp (-(a*((i:ℝ)+1))))) := by
    convert Soft.expansion (exp_pos _) (exp_lt_one_iff.mpr (neg_neg_of_pos hx)) using 1
    funext j
    have hpow : exp (-(a*((j:ℝ)+1)))^(i+1) = exp (-(a*((i:ℝ)+1)))^(j+1) := by
      rw [← exp_nat_mul,← exp_nat_mul]
      push_cast
      congr 1
      ring
    simp only [part,hpow]
  refine le_trans ((he.summable.sum_le_tsum (range m) ?_).trans he.tsum_eq.le) ?_
  · intro j _
    unfold part
    dsimp
    apply div_nonneg _ (by positivity)
    apply sub_nonneg.mpr
    rw [pow_two]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  · apply Real.log_le_log (by positivity)
    apply add_le_add_left
    apply exp_le_exp.mpr
    unfold midpoint
    linarith

end RulerInterval.Layers
#print axioms RulerInterval.Layers.partial_curve
