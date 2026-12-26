import Counting.Complements.MatchObservedStep

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open ComplementPairs.Stage.Threshold RulerInterval.Pairs Real
variable {α : Type} [DecidableEq α]

variable {Ω ι : Type} [Fintype Ω]

omit [DecidableEq α] in
theorem compare_steps (S : Finset ι) (X : ι → Ω → ℕ) (W shift : Ω → ℕ)
    (cost : ι → ℝ) (u : ι → ℝ) (Z : Ω → α)
    (hW : ∀ w, W w = shift w + ∑ i ∈ S, X i w)
    {m : ℝ} (hm : 1 ≤ m) (hu : ∑ i ∈ S, u i = m)
    (step : ∀ i ∈ S, ∀ f : α → ℕ → ℝ, (∀ z k, |f z (k+1)-f z k| ≤ 2/m) →
      (∀ z k, |f z k| ≤ 7/√m) →
      |𝔼 w, (u i * f (Z w) (W w+1) - X i w * f (Z w) (W w))| ≤ cost i)
    {h : α → ℕ → ℝ} {a : α → ℝ} (hh : ∀ z j, 0 ≤ h z j ∧ h z j ≤ 1)
    (ha : ∀ z, HasSum (fun k => h z k * poisson m k) (a z)) :
    |(𝔼 w, h (Z w) (W w)) - 𝔼 w, a (Z w)| ≤
      (∑ i ∈ S, cost i) + (𝔼 w, (shift w:ℝ)) * (7/√m) := by
  have hp : 0 < m := by linarith
  have hl (z) : 0 ≤ a z := (ha z).nonneg (fun i => mul_nonneg (hh z i).1 (pois_pos hp i).le)
  have hv (z) : a z ≤ 1 := hasSum_le (fun i => mul_le_of_le_one_left (pois_pos hp i).le
    (hh z i).2) (ha z) (poisson_sum _)
  let g := fun z i => h z i - a z
  have hg (z i) : |g z i| ≤ 1 := abs_le.mpr ⟨by unfold g; linarith [(hh z i).1,hv z],
    by unfold g; linarith [(hh z i).2,hl z]⟩
  have hs (z) : HasSum (fun k => g z k * poisson m k) 0 := by
    simpa [g,sub_mul] using (ha z).sub ((poisson_sum m).mul_left (a z))
  let f := fun z => solution m (g z)
  have hf : ∀ z k, |f z k| ≤ 7/√m := fun z => sup_solution hm (hg z) (hs z)
  have eq (w : Ω) : h (Z w) (W w) - a (Z w) =
      (∑ i ∈ S, (u i * f (Z w) (W w+1) - X i w * f (Z w) (W w))) -
        shift w * f (Z w) (W w) := by
    change g (Z w) (W w) = _
    rw [← stein_eq hp (g (Z w)),sum_sub_distrib,← sum_mul,← sum_mul,hu,← Nat.cast_sum]
    have hx : (W w:ℝ) = shift w + ((∑ i ∈ S, X i w):ℝ) := by exact_mod_cast hW w
    unfold f
    rw [hx,Nat.cast_sum]
    ring
  rw [← expect_sub_distrib]
  simp only [eq,expect_sub_distrib,expect_sum_comm]
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    rw [← expect_sub_distrib]
    exact step i hi _ (fun z => solution_diff hp (hg z) (hs z)) hf
  · rw [expect_mul]
    apply (abs_expect_le _ _).trans
    apply expect_le_expect
    intro w _
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (shift w) : (0:ℝ) ≤ _)]
    exact mul_le_mul_of_nonneg_left (hf _ _) (by positivity)

theorem observed_compare (S : Finset ι) (X : ι → Ω → ℕ) (W shift : Ω → ℕ)
    (B : ι → Ω → Board) (u : ι → ℝ) (Z : Ω → α)
    (R : ∀ i w, Shuffle (B i w).n → α)
    (hW : ∀ w, W w = shift w + ∑ i ∈ S, X i w)
    (he : ∀ i ∈ S, observes W (X i) Z (B i) (R i))
    {m : ℝ} (hm : 1 ≤ m) (hu : ∑ i ∈ S, u i = m)
    {h : α → ℕ → ℝ} {a : α → ℝ} (hh : ∀ z j, 0 ≤ h z j ∧ h z j ≤ 1)
    (ha : ∀ z, HasSum (fun k => h z k * poisson m k) (a z)) :
    |(𝔼 w, h (Z w) (W w)) - 𝔼 w, a (Z w)| ≤
      (∑ i ∈ S, 𝔼 w, (localError (B i w) (u i) m +
        (B i w).influence (R i w) * (2*(7/√m)))) + (𝔼 w, (shift w:ℝ)) * (7/√m) := by
  exact compare_steps S X W shift (fun i => 𝔼 w, (localError (B i w) (u i) m +
    (B i w).influence (R i w) * (2*(7/√m)))) u Z hW hm hu
    (fun i hi => observed_step (he i hi) _ hm) hh ha
end
end SlotMatch
#print axioms SlotMatch.compare_steps
#print axioms SlotMatch.observed_compare
