import Diameter.Superlinear.ShortWindows
import Diameter.Scaling.ShortSaving
import Probability.Concentration.WordMass

open Finset Superlinear
namespace RulerScaling
noncomputable section

variable {T : ℕ} {b : ℕ → ℝ}
local notation "I" => Icc 1 (T-1)
local notation "P" => transitionKernel T b

theorem Regular.score_sum (r : Regular T b) (u : ℕ) :
    (∑ x ∈ I, ∑ y ∈ I, ∑ z ∈ I,
      b x * P x y * P y z * (score (T+u) [x,y,z] : ℝ)) = shortCost T b u := by
  unfold shortCost
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  unfold hit
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  obtain ⟨hl,hr⟩ := mem_Icc.mp hy
  have row := transitionKernel_row_sum r.size r.pos r.strict hl hr
  simp only [score,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    mul_add,sum_add_distrib,zero_add]
  congr 1
  · rw [← sum_mul,← mul_sum,row]
    split <;> simp
  · rw [mul_sum]
    apply sum_congr rfl
    intro z _
    split <;> simp

theorem stationary_score {k : ℕ} {m : ℕ → ℕ}
    (r : Regular (k+1) (fun i => (m i:ℝ))) (u : ℕ) :
    (∑ x ∈ Icc 1 k, ∑ y ∈ Icc 1 k, ∑ z ∈ Icc 1 k,
      WordMass.stationaryMass k m [x,y,z] * (score (k+1+u) [x,y,z] : ℝ)) =
      shortCost (k+1) (fun i => (m i:ℝ)) u / totalMass (k+1) (fun i => (m i:ℝ)) := by
  rw [← r.score_sum u]
  simp only [Nat.add_sub_cancel, sum_div, WordMass.stationaryMass, WordMass.transProd]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  ring

end
end RulerScaling
#print axioms RulerScaling.stationary_score
