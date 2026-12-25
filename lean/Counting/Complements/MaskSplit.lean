import Probability.Circuits.MatrixTrees

namespace Orientation
open Matrix Finset
noncomputable section

def mask {V : Type} (s t : V → Bool) (M : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => if s i = t j then M i j else 0

theorem det_split {V : Type} [Fintype V] [DecidableEq V]
    (s : V → Bool) (M : Matrix V V ℝ) :
    M.det = ∑ t : V → Bool, (mask s t M).det := by
  let F := (Matrix.detRowAlternating : (V → ℝ) [⋀^V]→ₗ[ℝ] ℝ).toMultilinearMap
  let f : V → Bool → V → ℝ := fun j b i => if s i = b then M i j else 0
  have hM : Mᵀ = fun j => ∑ b : Bool, f j b := by
    ext j i
    simp [f, Matrix.transpose_apply]
  have hmask (t : V → Bool) : (fun j => f j (t j)) = (mask s t M)ᵀ := by
    ext j i
    simp [f, mask, Matrix.transpose_apply]
  rw [← Matrix.det_transpose M]
  change F Mᵀ = _
  rw [hM, F.map_sum f]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hmask t]
  exact Matrix.det_transpose (mask s t M)

#print axioms det_split

end
end Orientation
