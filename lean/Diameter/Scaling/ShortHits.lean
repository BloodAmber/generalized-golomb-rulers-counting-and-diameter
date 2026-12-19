import Diameter.Scaling.TailOrder

open Finset
namespace RulerScaling
noncomputable section
variable {T : ℕ} {b : ℕ → ℝ}
local notation "I" => Icc 1 (T-1)
local notation "P" => transitionKernel T b
local notation "A" => scaleFactor T b
local notation "a" => letterMass T b

def hit (T : ℕ) (b : ℕ → ℝ) (x y d : ℕ) : ℝ :=
  ∑ z ∈ Icc 1 (T-1), if x+y+z = d then transitionKernel T b y z else 0

lemma Regular.hit_le (r : Regular T b) {y : ℕ} (hy : y ∈ I) (x d : ℕ)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ z ∈ I, x+y+z = d → a z ≤ C) :
    b y * hit T b x y d ≤ a y * C := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hy
  have hn := letterMass_nonneg r.size r.nn r.pos r.strict
  have hz := mul_nonneg (hn y) hc
  unfold hit
  rw [sum_eq_single (d-(x+y))]
  · split
    next he =>
      unfold transitionKernel
      split
      next ht =>
        rw [← letterMass_mul_tailMass r.size r.pos r.strict hl hr, mul_assoc,
          mul_div_cancel₀ _ (tailMass_pos r.size r.pos r.strict hl hr).ne']
        apply mul_le_mul_of_nonneg_left _ (hn y)
        by_cases hm : d-(x+y) ∈ I
        · exact h _ hm he
        · rw [letterMass, if_neg (show ¬ (1 ≤ d-(x+y) ∧ d-(x+y) ≤ T-1) from
            fun hh => hm (mem_Icc.mpr hh))]
          exact hc
      · simpa using hz
    · simpa using hz
  · intro z _ hz'
    exact if_neg (by omega)
  · intro hm
    by_cases he : x+y+(d-(x+y)) = d
    · simp only [if_pos he, transitionKernel, letterMass,if_neg (show ¬ (1 ≤ d-(x+y) ∧ d-(x+y) ≤ T-1) from
        fun hh => hm (mem_Icc.mpr hh)), zero_div, ite_self]
    · exact if_neg he

lemma hit_zero {x y u : ℕ} (hx : u < x) : hit T b x y (T+u) = 0 := by
  apply sum_eq_zero
  intro z _
  split
  · simp [transitionKernel,show ¬ T ≤ y+z by omega]
  · rfl

end
end RulerScaling
#print axioms RulerScaling.Regular.hit_le
