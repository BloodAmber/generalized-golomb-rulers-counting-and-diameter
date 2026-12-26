import Counting.Complements.MatchBoard

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open ComplementPairs.Stage.Threshold

namespace Board
variable (B : Board)

lemma identity (f : ℕ → ℝ) :
    (𝔼 σ, op B.mean f (score B.A σ)) =
    ∑ x, 𝔼 y, (B.A x y:ℝ) *
      𝔼 σ : Shuffle B.n, (f (score B.A σ+1)-f (score B.A (force σ x y))) := by
  have he : (𝔼 σ, (score B.A σ : ℝ) * f (score B.A σ)) =
      ∑ x, 𝔼 y, 𝔼 σ, (B.A x y:ℝ)*f (score B.A (force σ x y)) := by
    have h (σ : Shuffle B.n) : (score B.A σ:ℝ)*f (score B.A σ) =
        ∑ x, (B.A x (σ x):ℝ)*f (score B.A σ) := by
      rw [← sum_mul,← Nat.cast_sum]; rfl
    simp only [h,expect_sum_comm]
    exact sum_congr rfl fun x _ => force_mean x (fun y σ => (B.A x y:ℝ)*f (score B.A σ))
  unfold op
  rw [expect_sub_distrib,he,← mul_expect,mean,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [expect_mul,← expect_sub_distrib]
  apply expect_congr rfl
  intro y _
  rw [expect_sub_distrib,mul_sub,← mul_expect]

lemma board_bound {f : ℕ → ℝ} {L : ℝ} (hl : 0 ≤ L) (hf : ∀ k, |f (k+1)-f k| ≤ L) :
    |𝔼 σ, op B.mean f (score B.A σ)| ≤ B.loss * L := by
  rw [B.identity]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold loss overlap mean
  rw [sum_mul,← sum_add_distrib,sum_mul]
  apply sum_le_sum
  intro x _
  refine (abs_expect_le _ _).trans ?_
  rw [expect_mul,← expect_add_distrib,expect_mul]
  apply expect_le_expect
  intro y _
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ B.A x y),← mul_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (B.force_test hl hf x y) (Nat.cast_nonneg _)

end Board

end
end SlotMatch
#print axioms SlotMatch.Board.board_bound
