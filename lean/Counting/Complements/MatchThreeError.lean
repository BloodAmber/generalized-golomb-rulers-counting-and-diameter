import Counting.Complements.MatchThree

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs


def bothError (K : ℕ) := thirdError K + (marginalRate K + 81/√(reference K))*(1/2)

theorem pass_both_rate (hk : 6 ≤ K) (ht : t ≤ K) :
    |passBoth K t - 1/4| ≤ bothError K := by
  have h : |passBoth K t - thirdPass K t * (1/2)| ≤ thirdError K :=
    (third_pass (by omega) ht).trans (third_rate (by omega) ht)
  refine (abs_sub_le _ _ _).trans (add_le_add h ?_)
  rw [show (1:ℝ)/4 = 1/2*(1/2) by norm_num,← sub_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  exact mul_le_mul_of_nonneg_right (third_pass_rate hk ht) (by norm_num)

theorem three_error (hk : 6 ≤ K) (ht : t ≤ K)
    (hc : 8*amp*err K ≤ √(K:ℝ)) :
    0 < estimateThree K t ∧
    |(survivingThree K t:ℝ)/estimateThree K t - 1| ≤
      4*(16*amp^2*err K/(radius*√(K:ℝ))) + 4*bothError K := by
  obtain ⟨hp,ha⟩ := first_relative (by omega : 2 ≤ K) ht hc
  constructor
  · have hn := proposals_pos K t
    rw [estimateThree,← unlabelled_count_eq_adjProduct_div _ (sorted K t)]
    positivity
  letI := inhabited_screen (by omega : 0 < K) (by omega : t ≤ K+1)
  have h : |passBoth K t| ≤ 1 := by
    unfold passBoth
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun w _ => ?_)
    unfold jump
    split_ifs <;> norm_num
  rw [three_ratio (by omega) ht,show fraction K t / approx K t * (4 * passBoth K t) - 1 =
    4 * passBoth K t * (fraction K t / approx K t - 1) + 4 * (passBoth K t - 1/4) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact mul_le_mul (by linarith) ha (abs_nonneg _) (by norm_num)
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact mul_le_mul_of_nonneg_left (pass_both_rate hk ht) (by norm_num)

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.pass_both_rate
#print axioms SlotMatch.Cut.three_error
