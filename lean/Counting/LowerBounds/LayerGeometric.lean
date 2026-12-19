import Counting.LowerBounds.LayerTruncate

noncomputable section
namespace RulerInterval.Layers
open Finset Shannon
variable {T R N L : ℕ} {q : ℕ → ℝ}

open Real Filter
open scoped Topology
variable {a : ℝ}

def lowerTerm (a : ℝ) (N j : ℕ) :=
  let z := exp (-(a*((j:ℝ)+1)))
  (z-2*z^(N+1))/((j:ℝ)+1)^2

lemma lower_term (ha : 0 < a) (N j : ℕ) :
    lowerTerm a N j ≤ 2*a*∑ i ∈ range N, part a i j := by
  let t := (j:ℝ)+1
  let z := exp (-(a*t))
  have ht : 0 < t := by unfold t; positivity
  have hz : 0 < z := exp_pos _
  have hu : z ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have he (n : ℕ) : (1-z^2)*(∑ i ∈ range n, (z^(i+1)-(z^(i+1))^2)) =
      z-z^(n+1)*(1+z-z^(n+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add,ih,pow_succ z (n+1)]
      ring
  have hp : 0 ≤ ∑ i ∈ range N, (z^(i+1)-(z^(i+1))^2) := by
    apply sum_nonneg
    intro i _
    rw [pow_two]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hz.le hu))
  have hb : 1-z^2 ≤ 2*a*t := by
    unfold z
    rw [pow_two,← exp_add]
    linarith [add_one_le_exp (-(a*t) + -(a*t))]
  change (z-2*z^(N+1))/t^2 ≤ 2*a*∑ i ∈ range N, (z^(i+1)-(z^(i+1))^2)/t
  rw [← sum_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) ht]
  have hs := mul_le_mul_of_nonneg_right hb hp
  rw [he] at hs
  have hh := mul_le_mul_of_nonneg_left (show 1+z-z^(N+1) ≤ 2 by
    linarith [show 0 ≤ z^(N+1) by positivity]) (show 0 ≤ z^(N+1) by positivity)
  linarith [mul_le_mul_of_nonneg_right hs ht.le,mul_le_mul_of_nonneg_right hh ht.le]

theorem lower_sum (ha : 0 < a) (N m : ℕ) :
    ∑ j ∈ range m, lowerTerm a N j ≤ score N a (gridTail N a) := by
  refine (sum_le_sum (fun j _ => lower_term ha N j)).trans ?_
  rw [← mul_sum,sum_comm,grid_score]
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => partial_curve ha i m)) (by positivity)

end RulerInterval.Layers
#print axioms RulerInterval.Layers.lower_sum
