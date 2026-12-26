import Counting.Complements.MatchSwap

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

structure Board where
  n : ℕ
  A : Fin n → Fin n → ℕ
  r : Fin n → ℕ
  c : Fin n → ℕ
  hr : ∀ x y, A x y ≤ r x
  hc : ∀ x y, A x y ≤ c y

namespace Board
variable (B : Board)

def mean : ℝ := ∑ x, 𝔼 y, (B.A x y : ℝ)
def crowd : ℝ := (𝔼 x, (B.r x:ℝ)) + (𝔼 y, (B.c y:ℝ))
def overlap : ℝ := ∑ x, 𝔼 y, (B.A x y:ℝ) * |(B.A x y:ℝ)-1|
def loss : ℝ := B.overlap + B.mean * B.crowd

lemma score_mean : (𝔼 σ, (score B.A σ : ℝ)) = B.mean := by
  simp only [score,Nat.cast_sum,expect_sum_comm,mean]
  exact sum_congr rfl fun i _ => entry_mean i (fun j => (B.A i j:ℝ))

lemma discrepancy (σ : Shuffle B.n) (x y : Fin B.n) :
    |(score B.A σ : ℝ)+1-score B.A (force σ x y)| ≤
      |(B.A x y:ℝ)-1| + ((B.r (σ.symm y):ℝ) + B.c (σ x)) := by
  have ht : (score B.A (force σ x y):ℝ) + B.A x (σ x) + B.A (σ.symm y) y =
      (score B.A σ:ℝ) + B.A x y + B.A (σ.symm y) (σ x) := by
    exact_mod_cast exchange B.A σ x y
  have h1 : (B.A x (σ x):ℝ) ≤ B.c (σ x) := by exact_mod_cast B.hc _ _
  have h2 : (B.A (σ.symm y) y:ℝ) ≤ B.r (σ.symm y) := by exact_mod_cast B.hr _ _
  have h3 : (B.A (σ.symm y) (σ x):ℝ) ≤ B.c (σ x) := by exact_mod_cast B.hc _ _
  have hu := abs_le.mp (le_refl |(B.A x y:ℝ)-1|)
  apply abs_le.mpr
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (B.A x (σ x)),
    Nat.cast_nonneg (α:=ℝ) (B.A (σ.symm y) y),Nat.cast_nonneg (α:=ℝ) (B.r (σ.symm y)),
    Nat.cast_nonneg (α:=ℝ) (B.A (σ.symm y) (σ x))]

lemma path_bound {f : ℕ → ℝ} {L : ℝ} (hf : ∀ k, |f (k+1)-f k| ≤ L) (a b : ℕ) :
    |f a-f b| ≤ |(a:ℝ)-b| * L := by
  suffices h : ∀ i j : ℕ, i ≤ j → |f j-f i| ≤ ((j:ℝ)-i)*L by
    rcases le_total a b with h'|h'
    · rw [abs_sub_comm,abs_sub_comm (a:ℝ),abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h') : 0 ≤ (b:ℝ)-a)]
      exact h a b h'
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h') : 0 ≤ (a:ℝ)-b)]
      exact h b a h'
  intro i j h
  induction j,h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    refine (abs_sub_le _ (f j) _).trans ?_
    rw [Nat.cast_succ]
    linarith [hf j]

lemma force_test {f : ℕ → ℝ} {L : ℝ} (hl : 0 ≤ L) (hf : ∀ k, |f (k+1)-f k| ≤ L)
    (x y : Fin B.n) :
    |𝔼 σ : Shuffle B.n, (f (score B.A σ+1) - f (score B.A (force σ x y)))| ≤
      (|(B.A x y:ℝ)-1| + B.crowd)*L := by
  apply (abs_expect_le _ _).trans
  have he : (𝔼 σ : Shuffle B.n, (|(B.A x y:ℝ)-1| +
      ((B.r (σ.symm y):ℝ) + B.c (σ x)))*L) = (|(B.A x y:ℝ)-1| + B.crowd)*L := by
    rw [← expect_mul,expect_add_distrib,expect_add_distrib,Fintype.expect_const,
      inverse_mean y (fun i => (B.r i:ℝ)),entry_mean x (fun i => (B.c i:ℝ))]
    rfl
  rw [← he]
  refine expect_le_expect fun σ _ => (path_bound hf _ _).trans ?_
  rw [Nat.cast_succ]
  exact mul_le_mul_of_nonneg_right (B.discrepancy σ x y) hl

end Board

end
end SlotMatch
#print axioms SlotMatch.Board.force_test
#print axioms SlotMatch.Board.score_mean
