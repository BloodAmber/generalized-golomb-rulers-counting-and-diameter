import Counting.Complements.MatchTwo

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs

theorem two_error (hk : 2 ≤ K) (ht : t ≤ K)
    (hc : 8*amp*err K ≤ √(K:ℝ)) :
    0 < estimateTwo K t ∧
    |(surviving K t:ℝ)/estimateTwo K t - 1| ≤
      2*(16*amp^2*err K/(radius*√(K:ℝ))) + 2*penalty K := by
  obtain ⟨hp,ha⟩ := first_relative hk ht hc
  constructor
  · have hn := proposals_pos K t
    rw [estimateTwo,← unlabelled_count_eq_adjProduct_div _ (sorted K t)]
    positivity
  letI := inhabited_screen (by omega : 0 < K) (by omega : t ≤ K+1)
  have h : |secondPass K t| ≤ 1 := by
    unfold secondPass
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun w _ => ?_)
    split <;> norm_num
  rw [ratio_product hk ht,show fraction K t / approx K t * (2 * secondPass K t) - 1 =
    2 * secondPass K t * (fraction K t / approx K t - 1) + 2 * (secondPass K t - 1/2) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (by linarith) ha (abs_nonneg _) (by norm_num)
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (second_bound hk ht) (by norm_num)
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.two_error
