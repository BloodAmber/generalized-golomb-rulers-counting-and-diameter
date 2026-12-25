import Counting.Complements.MaskSplit
import Mathlib.LinearAlgebra.Matrix.Block

namespace Orientation
open Matrix Finset
noncomputable section
variable {V X Y : Type} [Fintype V] [DecidableEq V]

def splice (s : V → Bool) (A B : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => if s i then A i j else B i j

lemma cut_product (s t : V → Bool) (A B N : Matrix V V ℝ) :
    (mask s t (splice s A B)).det * (mask s t N).det =
      (toSquareBlockProp (mask s t A * (mask s t N)ᵀ) (fun i => s i = true)).det *
      (toSquareBlockProp (mask s t B * (mask s t N)ᵀ) (fun i => ¬ s i = true)).det := by
  rw [← det_transpose (mask s t N),← det_mul,
    twoBlockTriangular_det _ (fun i => s i = true)]
  · congr 1
    · apply congrArg Matrix.det
      ext i j
      change ((_ : Matrix V V ℝ) * (mask s t N)ᵀ) i.val j.val = ((_ : Matrix V V ℝ) * (mask s t N)ᵀ) i.val j.val
      simp [Matrix.mul_apply,mask,splice,i.property]
    · apply congrArg Matrix.det
      ext i j
      change ((_ : Matrix V V ℝ) * (mask s t N)ᵀ) i.val j.val = ((_ : Matrix V V ℝ) * (mask s t N)ᵀ) i.val j.val
      simp [Matrix.mul_apply,mask,splice,i.property]
  · intro i hi j hj
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro k _
    cases e : t k <;> simp [mask,hj,e,hi]

theorem one_cut (s t : V → Bool) (A : X → Matrix V V ℝ) (B : Y → Matrix V V ℝ) :
    ∃ f : X → ℝ, ∃ g : Y → ℝ, ∀ x y,
      (mask s t (splice s (A x) (B y))).det = f x * g y := by
  by_cases h : ∃ N : Matrix V V ℝ, (mask s t N).det ≠ 0
  · obtain ⟨N,hN⟩ := h
    refine ⟨fun x => (toSquareBlockProp (mask s t (A x) * (mask s t N)ᵀ)
        (fun i => s i = true)).det,
      fun y => (toSquareBlockProp (mask s t (B y) * (mask s t N)ᵀ)
        (fun i => ¬ s i = true)).det / (mask s t N).det, ?_⟩
    intro x y
    rw [← mul_div_assoc,eq_div_iff hN,cut_product]
  · push_neg at h
    exact ⟨fun _ => 0, fun _ => 0, fun x y => by simp [h]⟩

end
end Orientation
#print axioms Orientation.one_cut
