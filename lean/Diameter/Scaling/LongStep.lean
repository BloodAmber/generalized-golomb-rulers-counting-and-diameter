import Diameter.Superlinear.TwoEndings
import Diameter.Scaling.TailOrder

open Greedy Adjacency Finset
namespace RulerScaling
noncomputable section
variable {T : ℕ} {b : ℕ → ℝ}
local notation "I" => Icc 1 (T-1)
local notation "P" => transitionKernel T b
local notation "H" => tailMass T b
local notation "a" => letterMass T b

def increment (g : List ℕ) (d x : ℕ) : ℝ :=
  ((segSums (g++[x])).count d - (segSums g).count d : ℕ)

theorem Regular.one_target (r : Regular T b) {y : ℕ} (hy : y ∈ I)
    {C : ℝ} (hc : 0 ≤ C) (peak : ∀ z ∈ I, a z ≤ C) (i : ℕ) :
    (∑ x ∈ I, P y x * (if x=i then 1 else 0)) ≤ C / H y := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hy
  have hh := tailMass_pos r.size r.pos r.strict hl hr
  have hz := div_nonneg hc hh.le
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',transitionKernel]
  split
  next hi =>
    split
    · exact div_le_div_of_nonneg_right (peak i hi) hh.le
    · exact hz
  · exact hz

theorem Regular.long_step (r : Regular T b) {y : ℕ} (hy : y ∈ I)
    {C : ℝ} (hc : 0 ≤ C) (peak : ∀ z ∈ I, a z ≤ C)
    {g : List ℕ} (hg : AdjOk T g) (hp : ∀ x ∈ g, 0 < x) (d : ℕ) :
    (∑ x ∈ I, P y x * increment g d x) ≤ 2*C / H y := by
  obtain ⟨i,j,h⟩ := Superlinear.two_increments (d:=d) hg hp
  have hi := add_le_add (r.one_target hy hc peak i) (r.one_target hy hc peak j)
  rw [← sum_add_distrib, ← add_div, ← two_mul] at hi
  apply le_trans _ hi
  apply sum_le_sum
  intro x hx
  obtain ⟨hl,hr⟩ := mem_Icc.mp hy
  obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (transitionKernel_nonneg r.size r.nn r.pos r.strict hl hr x)
  have ht := r.size
  unfold increment
  have h' := h x hx1 (by omega)
  split <;> split <;> simp_all only [if_true,if_false] <;> exact_mod_cast h'

end
end RulerScaling
#print axioms RulerScaling.Regular.long_step
