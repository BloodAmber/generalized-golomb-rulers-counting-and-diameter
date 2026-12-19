import Diameter.Grid.CellPrecision
noncomputable section
namespace RulerGrid
open Finset Real Classical

theorem finite_rows {W : ℕ} {p : ℝ} {w : Finset ℕ → ℝ} :
    feasible W p 1 w ↔ (∀ P ∈ patterns W, 0 ≤ w P) ∧
      ∀ k ∈ Ico 1 W, total W w (fun P => (pairs P k:ℝ)) ≤ (k:ℝ)^p := by
  constructor
  · intro h
    exact ⟨h.1,fun k hk => by simpa using h.2 k (mem_Ico.mp hk).1⟩
  rintro ⟨hn,h⟩
  refine ⟨hn,fun k hk => ?_⟩
  rw [one_mul]
  by_cases he : k < W
  · exact h k (mem_Ico.mpr ⟨hk,he⟩)
  have hz : total W w (fun P => (pairs P k:ℝ)) = 0 := by
    apply sum_eq_zero
    intro P hP
    change w P * (pairs P k:ℝ) = 0
    have hsub : P ⊆ range W := mem_powerset.mp (mem_filter.mp hP).1
    rw [beyond hsub (le_of_not_gt he),Nat.cast_zero,mul_zero]
  rw [hz]
  positivity

theorem finite_values (W : ℕ) (p M : ℝ) :
    values W p M = {x | ∃ w, (∀ P ∈ patterns W, 0 ≤ w P) ∧
      (∀ k ∈ Ico 1 W, total W w (fun P => (pairs P k:ℝ)) ≤ (k:ℝ)^p) ∧
      mass W w = M ∧ cost W w = x} := by
  simp only [values,finite_rows,and_assoc]

end RulerGrid
#print axioms RulerGrid.finite_values
