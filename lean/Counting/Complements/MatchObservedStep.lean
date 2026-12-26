import Counting.Complements.MatchInterference
import Counting.Complements.MatchObserve

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open ComplementPairs.Stage.Threshold RulerInterval.Pairs Real
variable {α : Type} [DecidableEq α]

lemma Board.influence_score (B : Board) (C : Fin B.n → Fin B.n → ℕ) (r c : Fin B.n → ℕ)
    (hr : ∀ x y, C x y ≤ r x) (hc : ∀ x y, C x y ≤ c y)
    (Z : Shuffle B.n → α) (hz : ∀ σ τ, score C σ = score C τ → Z σ = Z τ) :
    B.influence Z ≤ (∑ x, 𝔼 y, (B.A x y:ℝ) * C x y) +
      B.mean * ((𝔼 z, (r z:ℝ)) + 𝔼 z, (c z:ℝ)) := by
  unfold Board.influence Board.mean
  rw [sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [expect_mul,← expect_add_distrib]
  apply expect_le_expect
  intro y _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans ?_ (disturb_score B C r c hr hc x y)
  apply expect_le_expect
  intro σ _
  split_ifs with h1 h2 h3 <;> norm_num
  exact h1 (hz _ _ h3)

variable {Ω : Type} [Fintype Ω]

def observes (W X : Ω → ℕ) (Z : Ω → α) (B : Ω → Board)
    (R : ∀ w, Shuffle (B w).n → α) :=
  ∀ H : α → ℕ → ℕ → ℝ, (𝔼 w, H (Z w) (X w) (W w)) =
    𝔼 w, 𝔼 σ, H (R w σ) (score (B w).A σ) (W w - X w + score (B w).A σ)

lemma observed_step {W X : Ω → ℕ} {Z : Ω → α} {B : Ω → Board}
    {R : ∀ w, Shuffle (B w).n → α} (he : observes W X Z B R)
    (u : ℝ) {m : ℝ} (hm : 1 ≤ m) (f : α → ℕ → ℝ)
    (hd : ∀ z k, |f z (k+1)-f z k| ≤ 2/m) (hf : ∀ z k, |f z k| ≤ 7/√m) :
    |𝔼 w, (u * f (Z w) (W w+1) - X w * f (Z w) (W w))| ≤
      𝔼 w, (localError (B w) u m + (B w).influence (R w) * (2*(7/√m))) := by
  rw [he (fun z x y => u * f z (y+1) - x * f z y)]
  refine (abs_expect_le _ _).trans (expect_le_expect fun w _ => ?_)
  let g := fun z k => f z (W w-X w+k)
  have hg (z) (k) : |g z (k+1) - g z k| ≤ 2/m := by
    unfold g
    rw [← Nat.add_assoc]
    exact hd _ _
  have eq (σ : Shuffle (B w).n) :
      u*f (R w σ) (W w-X w+score (B w).A σ+1) -
        score (B w).A σ * f (R w σ) (W w-X w+score (B w).A σ) =
      op (B w).mean (g (R w σ)) (score (B w).A σ) +
        (u-(B w).mean)*g (R w σ) (score (B w).A σ+1) := by
    simp only [op,g,Nat.add_assoc]
    ring
  simp only [eq,expect_add_distrib]
  have hp : 0 < m := by linarith
  rw [localError,add_right_comm]
  refine (abs_add_le _ _).trans (add_le_add
    ((B w).observed_bound (R w) (by positivity) hg (fun z k => hf z _)) ?_)
  apply (abs_expect_le _ _).trans
  apply expect_le univ_nonempty
  intro σ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf _ _) (abs_nonneg _)
end
end SlotMatch
#print axioms SlotMatch.Board.influence_score
#print axioms SlotMatch.observed_step
