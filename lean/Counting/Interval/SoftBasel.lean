import Counting.Interval.SoftSeries
import Mathlib.NumberTheory.ZetaValues

noncomputable section
namespace RulerInterval.Soft
open Finset Real
variable {a : ℝ} {n x y : ℕ}

def curve (a : ℝ) (i : ℕ) := log (1+exp (-(a*i)))
def halfBasel := π^2/12

theorem curve_sum (ha : 0 < a) (n : ℕ) :
    (∑ i ∈ Icc 1 n, curve a i) ≤ halfBasel/a := by
  let f (i j : ℕ) := (exp (-(a*i))^(j+1) - (exp (-(a*i))^(j+1))^2)/((j:ℝ)+1)
  have hf (i : ℕ) (hi : i ∈ Icc 1 n) : HasSum (f i) (curve a i) := by
    have hp : 0 < i := (mem_Icc.mp hi).1
    exact expansion (exp_pos _) (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  have hz : HasSum (fun j : ℕ => (1:ℝ)/((j:ℝ)+1)^2) (π^2/6) := by
    have ht := (hasSum_nat_add_iff (f:=fun j : ℕ => (1:ℝ)/(j:ℝ)^2)
      (g:=π^2/6) 1).mpr (by simpa using hasSum_zeta_two)
    simpa using ht
  rw [show halfBasel/a = π^2/6 * (1/(2*a)) by unfold halfBasel; ring]
  refine hasSum_le ?_ (hasSum_sum hf) (hz.mul_right (1/(2*a)))
  intro j
  have he (i : ℕ) : exp (-(a*i))^(j+1) = exp (-(a*(j+1)))^i := by
    rw [← exp_nat_mul,← exp_nat_mul]
    push_cast
    congr 1
    ring
  unfold f
  simp_rw [he]
  rw [← sum_div]
  apply (div_le_div_of_nonneg_right (pair_sum (by positivity : 0 < a*(j+1)) n)
    (by positivity : (0:ℝ) ≤ j+1)).trans
  exact le_of_eq (by field_simp; ring)

end RulerInterval.Soft
#print axioms RulerInterval.Soft.curve_sum
