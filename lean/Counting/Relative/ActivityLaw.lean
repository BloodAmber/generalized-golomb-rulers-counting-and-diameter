import Counting.Relative.ActivityTransfer

noncomputable section
namespace RulerInterval.Activity
open Greedy Finset Real Relative Filter
open scoped Classical
variable {K n j : ℕ}

lemma rotate (K : ℕ) (s : ℂ) (S : Finset (Finset ℕ)) :
    series K s S = Complex.exp (-(s * center K)) * polynomial S (Complex.exp s) := by
  rw [series,polynomial,mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [term,← Complex.exp_nat_mul,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem sector : ∀ᶠ n : ℕ in atTop,
    let K := layer 1 n
    ∀ s : ℂ, region K s →
      polynomial (family n) (Complex.exp s) ≠ 0 ∧
      ‖trimmed K n (Complex.exp s) / polynomial (family n) (Complex.exp s) - 1‖ ≤
        exp (-(80*loss K)) := by
  filter_upwards [ready] with n h
  intro K s hs
  obtain ⟨hn,he⟩ := estimate h hs
  rw [rotate] at hn
  have hp := right_ne_zero_of_mul hn
  rw [rotate,rotate,transfer,← mul_sub,norm_mul,norm_mul,mul_left_comm] at he
  have ht := le_of_mul_le_mul_left he (norm_pos_iff.mpr (Complex.exp_ne_zero _))
  refine ⟨hp,?_⟩
  rw [div_sub_one hp,norm_div,div_le_iff₀ (norm_pos_iff.mpr hp)]
  exact ht

theorem positive_axis : ∀ᶠ n : ℕ in atTop,
    let K := layer 1 n
    ∀ x : ℝ, 0 < x → |log x| ≤ log K/32 →
      ‖trimmed K n x / polynomial (family n) x - 1‖ ≤ exp (-(80*loss K)) := by
  filter_upwards [sector] with n h
  intro K x hx ht
  have hr : region K (log x) := ⟨ht,by simp; linarith [pi_pos]⟩
  simpa only [← Complex.ofReal_exp,exp_log hx] using (h (log x) hr).2

end RulerInterval.Activity
#check RulerInterval.Activity.sector
#print axioms RulerInterval.Activity.sector
#print axioms RulerInterval.Activity.positive_axis
