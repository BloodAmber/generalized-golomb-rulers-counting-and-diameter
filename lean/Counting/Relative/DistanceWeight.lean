import Counting.Relative.DistanceCharge

noncomputable section
namespace RulerInterval.Relative
open Finset Real RulerGrid
variable {n d : ℕ} {A : Finset ℕ} {K : ℝ}

def weight (K : ℝ) (n d : ℕ) (A : Finset ℕ) : ℝ :=
  exp (((pairs A d:ℝ)-A.card)*log K - charge n d A)

lemma branches (ha : A ⊆ range n) (hd : 0 < d) (hk : 0 < K) :
    weight K (n+1) d A + weight K (n+1) d (insert n A) ≤
      weight K n d A * exp (1/K) := by
  have hn : n ∉ A := fun h => lt_irrefl n (mem_range.mp (ha h))
  unfold weight
  rw [charge_step,insert_pairs ha hd,insert_charge hn hd,card_insert_of_not_mem hn,
    Nat.cast_add,Nat.cast_one]
  let z := ((pairs A d:ℝ)-A.card)*log K - charge n d A
  have hz : 0 < exp z := exp_pos _
  rcases hit_cases n d A with h|h
  · rw [h,add_zero,add_zero]
    rw [show ((pairs A d:ℝ) - (A.card+1))*log K - charge n d A =
          z + (-log K) by unfold z; ring,exp_add,exp_neg,exp_log hk]
    change exp z + exp z * K⁻¹ ≤ exp z * exp (1/K)
    simpa [mul_add,one_div,add_comm] using
      mul_le_mul_of_nonneg_left (add_one_le_exp (1/K)) hz.le
  · rw [h]
    have he : exp (z-1)+exp (z-1) ≤ exp z := by
      rw [exp_sub,← add_div,div_le_iff₀ (exp_pos _)]
      nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp 1) hz.le]
    apply le_trans _ (le_mul_of_one_le_right hz.le (one_le_exp_iff.mpr (by positivity)))
    convert he using 2 <;> unfold z <;> congr 1 <;> ring

theorem weight_sum (hd : 0 < d) (hk : 0 < K) (n : ℕ) :
    (∑ A ∈ (range n).powerset, weight K n d A) ≤ exp (n/K) := by
  induction n with
  | zero => simp [weight,charge,pairs,Marks.sorted,Marks.differences]
  | succ n ih =>
    rw [range_add_one,sum_powerset_insert (not_mem_range_self),← sum_add_distrib]
    refine (sum_le_sum (fun A h => branches (mem_powerset.mp h) hd hk)).trans ?_
    rw [← sum_mul,Nat.cast_succ,add_div,exp_add]
    exact mul_le_mul_of_nonneg_right ih (exp_pos _).le

end RulerInterval.Relative
#print axioms RulerInterval.Relative.weight_sum
