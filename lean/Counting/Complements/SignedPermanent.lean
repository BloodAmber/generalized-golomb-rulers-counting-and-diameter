import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.GroupTheory.Perm.Fin

namespace SignedCover

open Equiv Equiv.Perm Finset Matrix

variable {R : Type*} [CommSemiring R]

/-- Expansion of the permanent of an `n+1 × n+1` matrix along column `0`. -/
private theorem permanent_column_zero {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) R) :
    A.permanent = ∑ i : Fin n.succ, A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product, Matrix.submatrix]
  refine Finset.sum_congr rfl fun i _ => Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.prod_univ_succ, Matrix.permanent, Finset.mul_sum,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.swap_self, Fin.succAbove_zero, Equiv.coe_refl, id_eq, Matrix.of_apply]
  · rw [← Matrix.permanent_permute_cols i.cycleRange, Matrix.permanent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Fin.prod_univ_succ, Fin.succAbove_cycleRange,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Matrix.submatrix_apply, Matrix.of_apply, id_eq]

/-- Expansion of the permanent of an `n+1 × n+1` matrix along row `0`. -/
private theorem permanent_row_zero {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) R) :
    A.permanent = ∑ j : Fin n.succ, A 0 j * (A.submatrix Fin.succ j.succAbove).permanent := by
  rw [← Matrix.permanent_transpose A, permanent_column_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.permanent_transpose]
  simp only [Matrix.transpose_apply, Matrix.transpose_submatrix, Matrix.transpose_transpose]

/-- Cofactor expansion of the permanent of an `n+1 × n+1` matrix along row `i`. -/
theorem permanent_row {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) R) (i : Fin n.succ) :
    A.permanent = ∑ j : Fin n.succ, A i j * (A.submatrix i.succAbove j.succAbove).permanent := by
  rw [← Matrix.permanent_permute_cols i.cycleRange⁻¹, permanent_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.submatrix_apply, Matrix.submatrix_submatrix, Function.id_comp]
  congr 1
  · simp [Equiv.Perm.inv_def, Fin.cycleRange_symm_zero]
  · congr 1
    ext i' j'
    simp [Equiv.Perm.inv_def, Matrix.submatrix_apply, Fin.cycleRange_symm_succ]

/-- Cofactor expansion of the permanent of an `n+1 × n+1` matrix along column `j`. -/
theorem permanent_column {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) R) (j : Fin n.succ) :
    A.permanent = ∑ i : Fin n.succ, A i j * (A.submatrix i.succAbove j.succAbove).permanent := by
  rw [← Matrix.permanent_transpose, permanent_row _ j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.permanent_transpose, Matrix.transpose_apply, Matrix.transpose_submatrix,
    Matrix.transpose_transpose]

end SignedCover

#print axioms SignedCover.permanent_row
#print axioms SignedCover.permanent_column
