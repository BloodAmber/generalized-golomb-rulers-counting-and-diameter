import Diameter.Scaling.ShortHits

open Finset
namespace RulerScaling
noncomputable section
variable {T : ℕ} {b : ℕ → ℝ}
local notation "I" => Icc 1 (T-1)
local notation "P" => transitionKernel T b
local notation "A" => scaleFactor T b
local notation "a" => letterMass T b

theorem Regular.triple (r : Regular T b) (u : ℕ) {C : ℝ}
    (hc : 0 ≤ C) (peak : ∀ z ∈ I, a z ≤ C) :
    (∑ x ∈ I, ∑ y ∈ I, b x * P x y * hit T b x y (T+u)) ≤
      (∑ x ∈ I, if x ≤ u then a x else 0) * C := by
  let B := ∑ x ∈ I, if x ≤ u then a x else 0
  have hA := scaleFactor_pos r.size r.pos r.strict
  have hn := letterMass_nonneg r.size r.nn r.pos r.strict
  rw [sum_comm]
  calc
    _ ≤ ∑ y ∈ I, a y * C * (B / A) := by
      apply sum_le_sum
      intro y hy
      have hy' := mem_Icc.mp hy
      have hB : (∑ x ∈ I, if x ≤ u then P y x else 0) ≤ B / A := by
        rw [le_div_iff₀ hA, mul_comm]
        exact r.lower_tail hy u
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hB (mul_nonneg (hn y) hc))
      rw [mul_sum]
      apply sum_le_sum
      intro x hx
      have hx' := mem_Icc.mp hx
      split
      · rw [transitionKernel_detailed_balance r.size r.pos r.strict hx'.1 hx'.2 hy'.1 hy'.2,
          mul_right_comm]
        exact mul_le_mul_of_nonneg_right (r.hit_le hy x _ hc fun z hz _ => peak z hz)
          (transitionKernel_nonneg r.size r.nn r.pos r.strict hy'.1 hy'.2 x)
      next h => simp [hit_zero (lt_of_not_ge h)]
    _ = B * C := by
      rw [← sum_mul, ← sum_mul, ← scaleFactor_eq_sum r.size r.pos r.strict]
      field_simp
      ring
end
end RulerScaling
#print axioms RulerScaling.Regular.triple
