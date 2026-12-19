import Counting.LowerBounds.LayerSymmetric

noncomputable section
namespace RulerInterval.Layers
open Finset Shannon
variable {T R N L : ℕ} {q : ℕ → ℝ}

open Real

def midpoint (a : ℝ) (i : ℕ) := a*((i:ℝ)+1/2)
def tilt (x : ℝ) := 1/(1+exp x)
def gridTail (N : ℕ) (a : ℝ) (i : ℕ) :=
  if i < N then tilt (midpoint a i) else 0

theorem grid_tail {a : ℝ} (ha : 0 ≤ a) : Tail N (gridTail N a) := by
  constructor
  · simp only [gridTail,tilt,midpoint,Nat.cast_zero]
    split
    · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith [Real.one_le_exp_iff.mpr (show 0 ≤ a*(0+1/2) by positivity)]
    · simp
  · intro i hi
    simp only [gridTail,if_pos hi,tilt]
    split
    · apply one_div_le_one_div_of_le (by positivity)
      apply add_le_add_left
      apply exp_le_exp.mpr
      unfold midpoint
      exact mul_le_mul_of_nonneg_left (by push_cast; linarith) ha
    · positivity
  · simp [gridTail]
  · intro i hi
    rw [gridTail,if_pos hi,tilt]
    positivity

lemma tilt_eq (x : ℝ) : binary (tilt x) - x * tilt x = log (1+exp (-x)) := by
  have hp : 0 < 1+exp x := by positivity
  have he : 1-tilt x = exp x/(1+exp x) := by
    unfold tilt
    field_simp
  have hu : 1+exp (-x) = (1+exp x)/exp x := by
    rw [exp_neg]
    field_simp
    ring
  rw [binary,he,hu,tilt,info,info,log_div one_ne_zero hp.ne',
    log_div (exp_pos x).ne' hp.ne',log_div hp.ne' (exp_pos x).ne',log_exp,log_one]
  field_simp
  ring

def score (N : ℕ) (a : ℝ) (q : ℕ → ℝ) :=
  2*a*(∑ i ∈ range N, binary (q i)) - a^2*spread N q

theorem grid_score (a : ℝ) : score N a (gridTail N a) =
    2*a*∑ i ∈ range N, log (1+exp (-midpoint a i)) := by
  unfold score spread
  rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [gridTail,if_pos (mem_range.mp hi),← tilt_eq]
  unfold midpoint
  ring

end RulerInterval.Layers
#print axioms RulerInterval.Layers.grid_tail
#print axioms RulerInterval.Layers.grid_score
