import Counting.Complements.SignedCover
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace SignedCover
open Equiv Equiv.Perm Finset
variable {α R : Type} [Fintype α] [DecidableEq α] [CommRing R]

/- The input contains only loopless covers. Edge weights may depend on the
whole cover but are independent of which cycles receive the second color. -/
open scoped Classical in
theorem weighted (root : α) (covers : Finset (Perm α))
    (free : ∀ p ∈ covers, ∀ i, p i ≠ i) (w : Perm α → R) :
    (∑ p ∈ covers, w p * ((∑ S ∈ (p.cycleFactorsFinset.erase (p.cycleOf root)).powerset,
      ∏ q ∈ S, weight q : ℤ) : R)) =
      ∑ p ∈ covers.filter IsCycle, w p := by
  classical
  rw [sum_filter]
  refine sum_congr rfl fun p hp => ?_
  rw [cancellation p root (free p hp root)]
  split <;> simp

/-- Each remaining signed matching is a determinant term. Coincident
outgoing or incoming continuation weights annihilate the entire sum. -/
theorem repeated (M : Matrix α α R) {i j : α} (h : i ≠ j)
    (same : (∀ k, M i k = M j k) ∨ (∀ k, M k i = M k j)) :
    (∑ σ : Perm α, σ.sign • ∏ k, M (σ k) k) = 0 := by
  rw [← Matrix.det_apply]
  rcases same with a|b
  · exact Matrix.det_zero_of_row_eq h (funext a)
  · exact Matrix.det_zero_of_column_eq h b

end SignedCover
#print axioms SignedCover.weighted
#print axioms SignedCover.repeated
