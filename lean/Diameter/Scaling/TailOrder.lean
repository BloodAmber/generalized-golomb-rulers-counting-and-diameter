import Diameter.Scaling.Scaling

open Finset
namespace RulerScaling
noncomputable section

structure Regular (T : ℕ) (b : ℕ → ℝ) : Prop where
  size : 2 ≤ T
  nn : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 ≤ b i
  pos : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i
  strict : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i

variable {T : ℕ} {b : ℕ → ℝ}
local notation "I" => Icc 1 (T-1)
local notation "P" => transitionKernel T b
local notation "A" => scaleFactor T b
local notation "a" => letterMass T b

theorem Regular.lower_tail (r : Regular T b) {y : ℕ} (hy : y ∈ I) (u : ℕ) :
    A * (∑ x ∈ I, if x ≤ u then P y x else 0) ≤
      ∑ x ∈ I, if x ≤ u then a x else 0 := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hy
  have hn := letterMass_nonneg r.size r.nn r.pos r.strict
  have hs := scaleFactor_eq_sum r.size r.pos r.strict
  by_cases h : T ≤ y + u
  · have ht : tailMass T b y ≤ A := by
      rw [tailMass_eq_threshold_sum r.size r.pos r.strict hl hr, hs]
      exact sum_le_sum fun x _ => by split <;> simp [hn]
    have H := tailMass_pos r.size r.pos r.strict hl hr
    have hrow := transitionKernel_row_sum r.size r.pos r.strict hl hr
    have hdiff : A - (∑ x ∈ I, if x ≤ u then a x else 0) ≤
        A * (1 - (∑ x ∈ I, if x ≤ u then P y x else 0)) := by
      conv_lhs => rw [hs, ← sum_sub_distrib]
      rw [← hrow, ← sum_sub_distrib, mul_sum]
      apply sum_le_sum
      intro x _
      by_cases hx : x ≤ u
      · simp [hx]
      · simp only [if_neg hx, sub_zero, transitionKernel, if_pos (show T ≤ y+x by omega)]
        rw [← mul_div_assoc, le_div_iff₀ H, mul_comm]
        exact mul_le_mul_of_nonneg_right ht (hn x)
    linarith
  · have hz : (∑ x ∈ I, if x ≤ u then P y x else 0) = 0 := by
      apply sum_eq_zero
      intro x _
      by_cases hx : x ≤ u
      · simp [hx, transitionKernel, show ¬ T ≤ y+x by omega]
      · simp [hx]
    rw [hz, mul_zero]
    exact sum_nonneg fun x _ => by split <;> simp [hn]

end
end RulerScaling
#print axioms RulerScaling.Regular.lower_tail
