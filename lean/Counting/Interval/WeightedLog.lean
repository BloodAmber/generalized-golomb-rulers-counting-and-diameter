import Counting.Interval.IntervalPrices

open Finset Real
namespace RulerInterval

theorem linear_sum (K : ℕ) : (∑ i ∈ Icc 1 K, (i:ℝ)) = (K:ℝ)*(K+1)/2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ K + 1), ih]
    push_cast
    ring

theorem square_sum (K : ℕ) : (∑ i ∈ Icc 1 K, (i:ℝ)^2) = (K:ℝ)*(K+1)*(2*K+1)/6 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ K + 1), ih]
    push_cast
    ring

theorem weighted_log (K : ℕ) :
    (∑ i ∈ Icc 1 K, (i:ℝ)*log i) ≤ (K:ℝ)*(K+1)/2*log K - (K:ℝ)*(K-1)/4 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rcases K with _ | K
    · simp
    · rw [sum_Icc_succ_top (by omega : 1 ≤ K + 1 + 1)]
      have hk : (0 : ℝ) < (K + 1 : ℕ) := by positivity
      have hk1 : (0 : ℝ) < (K + 1 + 1 : ℕ) := by positivity
      have hlog : 1 / ((K + 1 + 1 : ℕ) : ℝ) ≤ log ((K + 1 + 1 : ℕ) : ℝ) - log ((K + 1 : ℕ) : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk hk1)
        rw [Real.log_div hk.ne' hk1.ne'] at h1
        have h2 : ((K + 1 : ℕ) : ℝ) / ((K + 1 + 1 : ℕ) : ℝ) - 1 = -(1 / ((K + 1 + 1 : ℕ) : ℝ)) := by
          field_simp
        linarith
      have hmul : ((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1) / 2 * (1 / ((K + 1 + 1 : ℕ) : ℝ)) ≤
          ((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1) / 2 * (log ((K + 1 + 1 : ℕ) : ℝ) - log ((K + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have hsimp : ((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1) / 2 * (1 / ((K + 1 + 1 : ℕ) : ℝ)) =
          ((K + 1 : ℕ) : ℝ) / 2 := by
        have heq : (((K + 1 : ℕ) : ℝ) + 1) = ((K + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [heq]
        field_simp
        ring
      rw [hsimp] at hmul
      push_cast at ih hmul ⊢
      linarith

end RulerInterval
#print axioms RulerInterval.linear_sum
#print axioms RulerInterval.square_sum
#print axioms RulerInterval.weighted_log
