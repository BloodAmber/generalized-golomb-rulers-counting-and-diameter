import Counting.Relative.FineDepth
import Counting.Relative.FineCost
import Counting.Relative.IntervalTotal

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real LMTransfer
open LMScale (base base_large base_pow)
variable {K n H m S : ℕ}

theorem total_bound (hk : 30 ≤ K) (hl : 12000000 ≤ log K)
    (hn : (n:ℝ) ≤ ((K:ℝ)+1)^3/3) (hh : 2*(6*K) ≤ H)
    (hc : Critical.Control lmCap 0 K) :
    (total H n:ℝ) - (sets n lmCap).card ≤ exp (mainTerm 1 K+
      (Critical.rate 1 0 K + 2/log K)*loss K - H*(log K/6)) := by
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < (K:ℝ) := by linarith
  have hl' : 0 < log K := by linarith
  have hn' : (n:ℝ) ≤ (K:ℝ)^4 := by
    apply le_trans _ (width_le hk)
    unfold width
    nlinarith
  rw [LMTransfer.interval_count,total]
  push_cast
  rw [add_sub_add_left_eq_sub]
  let E := (K:ℝ)^6 * exp (bill K n + toll K*(2*(K:ℝ)^2) - H*(log K/6))
  apply le_trans (b:=∑ _a ∈ range n, ∑ _m ∈ range n, ∑ _S ∈ range n, E)
  · rw [← sum_sub_distrib]
    refine sum_le_sum fun a _ => ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun m hm => ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun S hs => ?_
    split
    · exact span_bound hk hl hn hh (mem_range.mp hs).le (mem_range.mp hm)
    · simpa using (show 0 ≤ E by unfold E; positivity)
  simp only [sum_const,card_range,nsmul_eq_mul,E,← mul_assoc]
  apply le_trans (b:=(K:ℝ)^18 * exp (bill K n + toll K*(2*(K:ℝ)^2) - H*(log K/6)))
  · rw [mul_assoc (toll K)]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    rw [show (K:ℝ)^18 = (K:ℝ)^4*K^4*K^4*K^6 by ring]
    gcongr
  rw [← exp_log (by positivity : 0 < (K:ℝ)^18),← exp_add,exp_le_exp,log_pow]
  push_cast
  have ht : toll K*(2*(K:ℝ)^2) = 2/log K*loss K := by unfold toll loss; field_simp; ring
  rw [ht]
  have hx := cost_limit hc hk (by linarith) hn
  change bill K n + 18*log K ≤ mainTerm 1 K + Critical.rate 1 0 K*loss K at hx
  linarith

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.total_bound
