import Counting.Complements.MatchMixture

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section
open ComplementPairs.Stage.Threshold RulerInterval.Pairs

open Real

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- A fresh permutation replaces a single contribution, leaving the rest of the sum fixed.
Only the joint law of this contribution and the total is specified. -/
def resamples (W X : Ω → ℕ) (B : Ω → Board) :=
  ∀ H : ℕ → ℕ → ℝ, (𝔼 w, H (X w) (W w)) =
    𝔼 w, 𝔼 σ, H (score (B w).A σ) (W w - X w + score (B w).A σ)

def localError (B : Board) (u m : ℝ) :=
  B.loss * (2/m) + |u-B.mean| * (7/√m)

omit [Nonempty Ω] in
lemma resample_bound {W X : Ω → ℕ} {B : Ω → Board} (he : resamples W X B)
    (u : ℝ) {m : ℝ} (hm : 1 ≤ m) (f : ℕ → ℝ)
    (hd : ∀ k, |f (k+1)-f k| ≤ 2/m) (hf : ∀ k, |f k| ≤ 7/√m) :
    |𝔼 w, (u * f (W w+1) - X w * f (W w))| ≤ 𝔼 w, localError (B w) u m := by
  rw [he (fun x y => u * f (y+1) - x * f y)]
  refine (abs_expect_le _ _).trans (expect_le_expect fun w _ => ?_)
  let g := fun k => f (W w-X w+k)
  have hg (k) : |g (k+1) - g k| ≤ 2/m := by
    unfold g
    rw [← Nat.add_assoc]
    exact hd _
  have eq (σ : Shuffle (B w).n) :
      u*f (W w-X w+score (B w).A σ+1) - score (B w).A σ * f (W w-X w+score (B w).A σ) =
      op (B w).mean g (score (B w).A σ) + (u-(B w).mean)*g (score (B w).A σ+1) := by
    simp only [op,g,Nat.add_assoc]
    ring
  simp only [eq,expect_add_distrib]
  have hp : 0 < m := by linarith
  refine (abs_add_le _ _).trans (add_le_add ((B w).board_bound (by positivity) hg) ?_)
  apply (abs_expect_le _ _).trans
  apply expect_le univ_nonempty
  intro σ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)

variable {ι : Type}

theorem local_compare (S : Finset ι) (X : ι → Ω → ℕ) (W shift : Ω → ℕ)
    (B : ι → Ω → Board) (u : ι → ℝ)
    (hW : ∀ w, W w = shift w + ∑ i ∈ S, X i w)
    (he : ∀ i ∈ S, resamples W (X i) (B i))
    {m : ℝ} (hm : 1 ≤ m) (hu : ∑ i ∈ S, u i = m)
    {h : ℕ → ℝ} {a : ℝ} (hh : ∀ j, 0 ≤ h j ∧ h j ≤ 1)
    (ha : HasSum (fun k => h k * poisson m k) a) :
    |(𝔼 w, h (W w)) - a| ≤
      (∑ i ∈ S, 𝔼 w, localError (B i w) (u i) m) + (𝔼 w, (shift w:ℝ)) * (7/√m) := by
  have hp : 0 < m := by linarith
  have hl : 0 ≤ a := ha.nonneg (fun i => mul_nonneg (hh i).1 (pois_pos hp i).le)
  have hv : a ≤ 1 := hasSum_le (fun i => mul_le_of_le_one_left (pois_pos hp i).le (hh i).2)
    ha (poisson_sum _)
  let g := fun i => h i - a
  have hg (i) : |g i| ≤ 1 := abs_le.mpr ⟨by unfold g; linarith [(hh i).1],
    by unfold g; linarith [(hh i).2]⟩
  have hs : HasSum (fun k => g k * poisson m k) 0 := by
    simpa [g,sub_mul] using ha.sub ((poisson_sum m).mul_left a)
  let f := solution m g
  have hf : ∀ k, |f k| ≤ 7/√m := sup_solution hm hg hs
  have eq (w : Ω) : h (W w) - a =
      (∑ i ∈ S, (u i * f (W w+1) - X i w * f (W w))) - shift w * f (W w) := by
    change g (W w) = _
    rw [← stein_eq hp g,sum_sub_distrib,← sum_mul,← sum_mul,hu,← Nat.cast_sum]
    have hx : (W w:ℝ) = shift w + ((∑ i ∈ S, X i w):ℝ) := by exact_mod_cast hW w
    unfold f
    rw [hx,Nat.cast_sum]
    ring
  have h1 : (𝔼 w, h (W w)) - a = 𝔼 w, (h (W w)-a) := by simp [expect_sub_distrib]
  rw [h1]
  simp only [eq,expect_sub_distrib,expect_sum_comm]
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    rw [← expect_sub_distrib]
    exact resample_bound (he i hi) _ hm _ (solution_diff hp hg hs) hf
  · rw [expect_mul]
    apply (abs_expect_le _ _).trans
    apply expect_le_expect
    intro w _
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (shift w) : (0:ℝ) ≤ _)]
    exact mul_le_mul_of_nonneg_left (hf _) (by positivity)

end
end SlotMatch
#print axioms SlotMatch.local_compare
