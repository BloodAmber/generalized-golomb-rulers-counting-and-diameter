import Counting.Complements.MatchExplicit

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open ComplementPairs.Stage.Threshold RulerInterval.Pairs Real
variable {α : Type} [DecidableEq α]

namespace Board
variable (B : Board) (Z : Shuffle B.n → α)

def touch (x y : Fin B.n) :=
  𝔼 σ, if Z σ = Z (force σ x y) then (0:ℝ) else 1

def influence : ℝ := ∑ x, 𝔼 y, (B.A x y:ℝ) * B.touch Z x y

omit [DecidableEq α] in
lemma observed_identity (f : α → ℕ → ℝ) :
    (𝔼 σ, op B.mean (f (Z σ)) (score B.A σ)) =
    ∑ x, 𝔼 y, (B.A x y:ℝ) * 𝔼 σ : Shuffle B.n,
      (f (Z σ) (score B.A σ+1)-f (Z (force σ x y)) (score B.A (force σ x y))) := by
  have he : (𝔼 σ, (score B.A σ : ℝ) * f (Z σ) (score B.A σ)) =
      ∑ x, 𝔼 y, 𝔼 σ : Shuffle B.n, (B.A x y:ℝ)*f (Z (force σ x y)) (score B.A (force σ x y)) := by
    have h (σ : Shuffle B.n) : (score B.A σ:ℝ)*f (Z σ) (score B.A σ) =
        ∑ x, (B.A x (σ x):ℝ)*f (Z σ) (score B.A σ) := by
      rw [← sum_mul,← Nat.cast_sum]; rfl
    simp only [h,expect_sum_comm]
    exact sum_congr rfl fun x _ => force_mean x (fun y σ => (B.A x y:ℝ)*f (Z σ) (score B.A σ))
  unfold op
  rw [expect_sub_distrib,he,← mul_expect,mean,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [expect_mul,← expect_sub_distrib]
  apply expect_congr rfl
  intro y _
  rw [expect_sub_distrib,mul_sub,← mul_expect]

lemma observed_force {f : α → ℕ → ℝ} {L M : ℝ} (hl : 0 ≤ L)
    (hd : ∀ z k, |f z (k+1)-f z k| ≤ L) (hs : ∀ z k, |f z k| ≤ M)
    (x y : Fin B.n) :
    |𝔼 σ, (f (Z σ) (score B.A σ+1)-f (Z (force σ x y)) (score B.A (force σ x y)))| ≤
      (|(B.A x y:ℝ)-1| + B.crowd)*L + B.touch Z x y * (2*M) := by
  apply (abs_expect_le _ _).trans
  have he : (𝔼 σ : Shuffle B.n, (|(B.A x y:ℝ)-1| +
      ((B.r (σ.symm y):ℝ) + B.c (σ x)))*L) = (|(B.A x y:ℝ)-1| + B.crowd)*L := by
    rw [← expect_mul,expect_add_distrib,expect_add_distrib,Fintype.expect_const,
      inverse_mean y (fun i => (B.r i:ℝ)),entry_mean x (fun i => (B.c i:ℝ))]
    rfl
  rw [← he,touch,expect_mul (f:=fun σ => if Z σ = Z (force σ x y) then (0:ℝ) else 1),
    ← expect_add_distrib]
  apply expect_le_expect
  intro σ _
  refine (abs_sub_le _ (f (Z σ) (score B.A (force σ x y))) _).trans (add_le_add ?_ ?_)
  · refine (path_bound (hd _) _ _).trans ?_
    rw [Nat.cast_succ]
    exact mul_le_mul_of_nonneg_right (B.discrepancy σ x y) hl
  · split
    next h => simp [h]
    next _ =>
      rw [one_mul,two_mul]
      exact (abs_sub _ _).trans (add_le_add (hs _ _) (hs _ _))

theorem observed_bound {f : α → ℕ → ℝ} {L M : ℝ} (hl : 0 ≤ L)
    (hd : ∀ z k, |f z (k+1)-f z k| ≤ L) (hs : ∀ z k, |f z k| ≤ M) :
    |𝔼 σ, op B.mean (f (Z σ)) (score B.A σ)| ≤
      B.loss * L + B.influence Z * (2*M) := by
  rw [B.observed_identity]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold loss overlap mean influence
  rw [sum_mul,← sum_add_distrib,sum_mul,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  refine (abs_expect_le _ _).trans ?_
  rw [expect_mul,← expect_add_distrib,expect_mul,expect_mul,← expect_add_distrib]
  apply expect_le_expect
  intro y _
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ B.A x y)]
  refine (mul_le_mul_of_nonneg_left (B.observed_force Z hl hd hs x y) (Nat.cast_nonneg _)).trans ?_
  exact le_of_eq (by ring)

end Board
end
end SlotMatch
#print axioms SlotMatch.Board.observed_bound
