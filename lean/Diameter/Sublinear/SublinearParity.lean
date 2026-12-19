import Probability.Concentration.Concentration

noncomputable section
namespace Sublinear
open Finset Real

theorem parity_tail {Ω : Type} [Fintype Ω] (μ F G : Ω → ℝ)
    (hμ : ∀ w, 0 ≤ μ w)
    (hf : ∑ w, μ w * exp (F w) ≤ 1) (hg : ∑ w, μ w * exp (G w) ≤ 1)
    (A : Finset Ω) (t : ℝ) (ht : ∀ w ∈ A, 2*t ≤ F w + G w) :
    ∑ w ∈ A, μ w ≤ exp (-t) := by
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _),sum_mul]
  calc
    _ ≤ ∑ w ∈ A, μ w * (exp (F w)/2 + exp (G w)/2) := by
      refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (hμ w)
      have h := convexOn_exp.2 (Set.mem_univ (F w)) (Set.mem_univ (G w))
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      simp only [smul_eq_mul] at h
      exact (exp_le_exp.mpr (by linarith [ht w hw] :
        t ≤ 1/2*F w + 1/2*G w)).trans (by linarith)
    _ ≤ ∑ w, μ w * (exp (F w)/2 + exp (G w)/2) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ =>
        mul_nonneg (hμ w) (by positivity)
    _ ≤ _ := by
      simp only [mul_add,← mul_div_assoc,sum_add_distrib,← sum_div]
      linarith

end Sublinear
#print axioms Sublinear.parity_tail
