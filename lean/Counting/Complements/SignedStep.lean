import Counting.Complements.SignedMatching

namespace SignedCover
open Equiv Matrix Finset
variable {R : Type} [CommRing R] {n : ℕ}
local notation "I" => Fin (n+1)

/-- Forbid a new outgoing port to match any old incoming port. -/
def defer (A : Matrix I I R) (i : I) (old : Finset I) : Matrix I I R :=
  of fun a b => if a = i ∧ b ∈ old then 0 else A a b

theorem row_step (A : Matrix I I R) (i : I) (old : Finset I) :
    A.det = (defer A i old).det +
      ∑ j ∈ old, (-1 : R) ^ (i.val+j.val) * A i j *
        (A.submatrix i.succAbove j.succAbove).det := by
  have hm (j : I) : (defer A i old).submatrix i.succAbove j.succAbove =
      A.submatrix i.succAbove j.succAbove := by
    ext a b
    simp [defer, Fin.succAbove_ne]
  rw [det_succ_row A i, det_succ_row (defer A i old) i,
    show old = univ.filter (fun j => j ∈ old) from by ext; simp, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [show univ.filter (fun j => j ∈ old) = old from by ext; simp, hm]
  by_cases hj : j ∈ old <;> simp [defer,hj]

theorem column_step (A : Matrix I I R) (j : I) (old : Finset I) :
    A.det = (defer A.transpose j old).det +
      ∑ i ∈ old, (-1 : R) ^ (j.val+i.val) * A i j *
        (A.submatrix i.succAbove j.succAbove).det := by
  have h := row_step A.transpose j old
  simp only [det_transpose, transpose_apply, ← transpose_submatrix] at h
  exact h

theorem reorder {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α R) (p q : Perm α) :
    (A.submatrix p q).det = p.sign * (q.sign * A.det) := by
  rw [← det_permute', ← det_permute]
  rfl

end SignedCover
#print axioms SignedCover.row_step
#print axioms SignedCover.column_step
#print axioms SignedCover.reorder
