import Counting.Complements.MatchLeadSum
import Counting.Complements.MatchLeadOverlap
import Counting.Complements.MatchLeftover

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs


def marginalRate (K : ℕ) := (14048+200*exp 2)*(err K/√(K:ℝ))

theorem marginal_rate (hk : 6 ≤ K) (ht : t ≤ K) : marginalError K t ≤ marginalRate K := by
  have hk' : 2 ≤ K := by omega
  obtain ⟨hm,_,hu⟩ := ref_bounds hk'
  have hp : 0 < reference K := by linarith
  have hl := log_nonneg (show (1:ℝ) ≤ K by exact_mod_cast (show 1 ≤ K by omega))
  have hs : 1 ≤ √(reference K) := by simpa using sqrt_le_sqrt hm
  have hc : √(K:ℝ) ≤ 2*√(reference K) := by
    nlinarith [sq_sqrt hp.le,sq_sqrt (Nat.cast_nonneg K),Real.sqrt_nonneg (reference K)]
  have ha : 2/reference K ≤ 2/√(reference K) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith [sq_sqrt hp.le]
  have h1 := add_le_add (lead_overlap_sum hk' ht) (lead_crowd_sum hk' ht)
  have h2 := lead_gap_sum hk' ht
  have h3 := other_log hk' ht
  have h4 := leftover_bound hk ht
  unfold otherTax at h3
  unfold marginalError
  simp only [localError,Board.loss,← expect_mul,expect_add_distrib,sum_add_distrib,← sum_mul]
  refine (add_le_add (add_le_add (add_le_add
    ((mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2/reference K)).trans
      (mul_le_mul_of_nonneg_left ha (by positivity)))
    (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 7/√(reference K))))
    (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2*(7/√(reference K)))))
    (mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 7/√(reference K)))).trans ?_
  calc
    _ ≤ (7024+100*exp 2)*(1+log K)/√(reference K) := by
      field_simp
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [exp_pos (2:ℝ)]
    _ ≤ (7024+100*exp 2)*err K/√(reference K) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by unfold err; linarith) (by positivity)
    _ ≤ marginalRate K := by
      unfold marginalRate
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      convert mul_le_mul_of_nonneg_left hc
        (show 0 ≤ (7024+100*exp 2)*err K by unfold err; positivity) using 1
      ring

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.marginal_rate
