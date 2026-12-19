import Counting.LowerBounds.PathGood
import Counting.Interval.WeightedLog

namespace RulerInterval
open Finset RulerScaling WordMass Real
noncomputable section
variable {K L : ℕ}
local notation "D" => Icc L K
local notation "P" => transitionKernel (K+1) (stockR K L)
local notation "M" => stationaryMass K (inventory K L)
local notation "d" => degree K L

theorem log_loss (k : ℕ) :
    (∑ i ∈ Icc 1 k, (i:ℝ)*(log k-log i)) ≤ (k:ℝ)*(k+1)/4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k+1)]
    by_cases hk : k = 0
    · subst k; norm_num
    have hp : 0 < (k:ℝ) := by positivity
    have ht := log_le_sub_one_of_pos (div_pos (show 0 < ((k:ℝ)+1) by positivity) hp)
    rw [log_div (by positivity) hp.ne',show ((k:ℝ)+1)/k-1=1/k by field_simp] at ht
    have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ (k:ℝ)*(k+1)/2 by positivity)
    rw [show (k:ℝ)*(k+1)/2*(1/k)=(k+1)/2 by field_simp; ring] at h
    simp only [mul_sub,sum_sub_distrib,← sum_mul,linear_sum,Nat.cast_succ] at ih ⊢
    linarith

theorem degree_loss (hl : 1 ≤ L) (hu : L ≤ K) :
    (∑ i ∈ D, (d i:ℝ)*(log K-log (d i))) ≤ (K:ℝ)*(K+1)/4+K*L := by
  have hn (i) (hi : i ∈ Icc 1 K) : 0 ≤ (i:ℝ)*(log K-log i) := by
    have hp : 0 < (i:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hi).1
    exact mul_nonneg hp.le (sub_nonneg.mpr (log_le_log hp (Nat.cast_le.mpr (mem_Icc.mp hi).2)))
  calc
    _ ≤ ∑ i ∈ D, ((i:ℝ)*(log K-log i)+L) := by
      refine sum_le_sum fun i hi => ?_
      have hp := positive_degree hl hu hi
      have hle : (d i:ℝ) ≤ i := Nat.cast_le.mpr (min_le_left _ _)
      have hlow : (i:ℝ) ≤ d i + (L:ℝ) := by
        have := (mem_Icc.mp hi).2
        exact_mod_cast (show i ≤ d i + L by unfold degree; omega)
      have hi' := hp.trans_le hle
      have ht := log_le_sub_one_of_pos (div_pos hi' hp)
      rw [log_div hi'.ne' hp.ne'] at ht
      have h := mul_le_mul_of_nonneg_right ht hp.le
      rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at h
      linarith [mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr
        (log_le_log hi' (Nat.cast_le.mpr (mem_Icc.mp hi).2)))]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc]
      apply add_le_add _ (mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg L))
      · exact (sum_le_sum_of_subset_of_nonneg (fun _ hi => alphabet hl hi)
          (fun i hi _ => hn i hi)).trans (log_loss K)
      · exact_mod_cast (show K+1-L ≤ K by omega)

end
end RulerInterval
#print axioms RulerInterval.degree_loss
