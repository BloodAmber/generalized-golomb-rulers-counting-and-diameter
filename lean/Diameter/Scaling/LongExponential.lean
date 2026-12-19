import Diameter.Scaling.LongBudget
import Probability.Concentration.Concentration

open Classical Finset Real Greedy Adjacency Saturation RulerConcentration
namespace RulerScaling
noncomputable section

theorem increment_eq (g : List ℕ) (hp : ∀ x ∈ g, 0 < x) (d x : ℕ) :
    increment g d x =
    if (∃ i ≤ g.length, mark g i + d = mark g g.length + x) then 1 else 0 := by
  rw [increment,count_append_one g x d hp,Nat.add_sub_cancel_left]
  split <;> simp

theorem increment_add (g : List ℕ) (hp : ∀ x ∈ g, 0 < x) (d x : ℕ) :
    ((segSums (g++[x])).count d:ℝ) = ((segSums g).count d:ℝ) + increment g d x := by
  rw [increment_eq g hp,count_append_one g x d hp]
  split <;> simp

variable {T : ℕ} {b : ℕ → ℝ}
local notation "I" => Icc 1 (T-1)
local notation "P" => transitionKernel T b
local notation "H" => tailMass T b
local notation "a" => letterMass T b

theorem Regular.long_exponential (r : Regular T b) {y : ℕ} (hy : y ∈ I)
    {C : ℝ} (hc : 0 ≤ C) (peak : ∀ z ∈ I, a z ≤ C)
    {g : List ℕ} (hg : AdjOk T g) (hp : ∀ x ∈ g, 0 < x) (d : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ x ∈ I, P y x * exp (t * increment g d x - (exp t-1)*(2*C/H y))) ≤ 1 := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hy
  have h := r.long_step hy hc peak hg hp d
  have he : 0 ≤ exp t-1 := sub_nonneg.mpr (one_le_exp ht)
  simp only [exp_sub,← mul_div_assoc,← sum_div]
  rw [div_le_iff₀ (exp_pos _),one_mul]
  calc
    _ ≤ ∑ x ∈ I, (P y x + (exp t-1) * (P y x * increment g d x)) := by
      apply sum_le_sum
      intro x _
      have hi : increment g d x ∈ Set.Icc (0:ℝ) 1 := by
        rw [increment_eq g hp]
        split <;> simp
      have hi' := mul_le_mul_of_nonneg_left (exp_mul_le_linear_unit hi.1 hi.2 t)
        (transitionKernel_nonneg r.size r.nn r.pos r.strict hl hr x)
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,transitionKernel_row_sum r.size r.pos r.strict hl hr]
      rw [mul_div_assoc (exp t-1)]
      linarith [mul_le_mul_of_nonneg_left h he,add_one_le_exp ((exp t-1)*(2*C/H y))]

end
end RulerScaling
#print axioms RulerScaling.Regular.long_exponential
