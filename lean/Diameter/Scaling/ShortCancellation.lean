import Diameter.Scaling.ShortTriple

open Finset
namespace RulerScaling
noncomputable section
variable {T : ℕ} {b : ℕ → ℝ}
local notation "I" => Icc 1 (T-1)
local notation "P" => transitionKernel T b
local notation "A" => scaleFactor T b
local notation "a" => letterMass T b

/-- The same budget covers both window lengths. A pointwise saving on
the second letter survives the entire three-letter contribution. -/
theorem Regular.cancel_short (r : Regular T b) (u : ℕ) {C : ℝ}
    (hc : 0 ≤ C) (peak : ∀ z ∈ I, a z ≤ C)
    (s : ℕ → ℝ) (hs : ∀ x ∈ I, s x ≤ C)
    (hz : ∀ x ∈ I, x ≤ u → s x = 0)
    (save : ∀ x ∈ I, ∀ z ∈ I, x+z = T+u → a z ≤ C - s x) :
    (∑ x ∈ I, b x * hit T b 0 x (T+u)) +
      (∑ x ∈ I, ∑ y ∈ I, b x * P x y * hit T b x y (T+u)) +
      (∑ x ∈ I, a x * s x) ≤ A * C := by
  apply le_trans (add_le_add_right (add_le_add_left (r.triple u hc peak) _) _)
  rw [scaleFactor_eq_sum r.size r.pos r.strict, sum_mul, sum_mul, ← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  by_cases h : x ≤ u
  · have he : hit T b 0 x (T+u) = 0 := by
      apply sum_eq_zero
      intro z hm
      have ht := r.size
      have := (mem_Icc.mp hm).2
      exact if_neg (by omega)
    simp [he,h,hz x hx h]
  · rw [if_neg h]
    have hh := r.hit_le hx 0 (T+u) (sub_nonneg.mpr (hs x hx))
      (fun z hm he => save x hx z hm (by omega))
    linarith
end
end RulerScaling
#print axioms RulerScaling.Regular.cancel_short
