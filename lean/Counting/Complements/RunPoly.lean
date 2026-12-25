import Counting.Complements.StageLaw
import Mathlib.Algebra.Polynomial.Derivative

namespace ComplementPairs.Stage
open Polynomial
noncomputable section

def slotPoly (u v : ℝ) (a b c d : ℕ) : Polynomial ℝ :=
  (1 + X) ^ a * (1 + C u * X) ^ b * (1 + C v * X) ^ c * (1 + C (u * v) * X) ^ d

def slotCoeff (u v : ℝ) (a b c d n : ℕ) :=
  (slotPoly u v a b c d).coeff n

lemma slot_zero (u v : ℝ) (a b c d : ℕ) :
    slotCoeff u v a b c d 0 = 1 := by
  simp [slotCoeff, slotPoly, coeff_zero_eq_eval_zero]

private lemma deriv_one_add_X_pow (k : ℕ) :
    derivative ((1 + X : Polynomial ℝ) ^ k) = C (k : ℝ) * (1 + X) ^ (k - 1) := by
  rw [derivative_pow]
  simp [derivative_add, derivative_X]

private lemma deriv_one_add_CX_pow (t : ℝ) (k : ℕ) :
    derivative ((1 + C t * X) ^ k) = C ((k : ℝ) * t) * (1 + C t * X) ^ (k - 1) := by
  rw [derivative_pow]
  simp [derivative_add, derivative_mul, derivative_C, derivative_X, map_mul]
  ring

theorem slot_step (u v : ℝ) (a b c d n : ℕ) :
    (n + 1 : ℝ) * slotCoeff u v a b c d (n + 1) =
      a * slotCoeff u v (a - 1) b c d n +
      b * u * slotCoeff u v a (b - 1) c d n +
      c * v * slotCoeff u v a b (c - 1) d n +
      d * (u * v) * slotCoeff u v a b c (d - 1) n := by
  have hderiv :
      derivative (slotPoly u v a b c d) =
        C (a : ℝ) * slotPoly u v (a - 1) b c d +
        C ((b : ℝ) * u) * slotPoly u v a (b - 1) c d +
        C ((c : ℝ) * v) * slotPoly u v a b (c - 1) d +
        C ((d : ℝ) * (u * v)) * slotPoly u v a b c (d - 1) := by
    simp only [slotPoly, derivative_mul, deriv_one_add_X_pow, deriv_one_add_CX_pow]
    ring
  have hcoeff := congrArg (fun p => p.coeff n) hderiv
  dsimp only at hcoeff
  rw [coeff_derivative] at hcoeff
  simp only [coeff_add, coeff_C_mul] at hcoeff
  simpa only [slotCoeff, mul_comm (n + 1 : ℝ)] using hcoeff

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.slot_zero
#print axioms ComplementPairs.Stage.slot_step
