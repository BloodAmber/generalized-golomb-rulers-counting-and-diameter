import Counting.Complements.MatchHalf
import Counting.Complements.MatchPoint

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs

def secondPass (K t : ℕ) : ℝ :=
  𝔼 w : Population K t, if statistic K w.val ≤ K+2 then (1:ℝ) else 0

def penalty (K : ℕ) : ℝ :=
  ((4*exp 2+8)*(1+log K)) * (2/reference K) +
    (14*(1+log K)+2*exp 2) * (7/√(reference K)) + 27/√(reference K)

lemma ref_bounds (hk : 2 ≤ K) :
    1 ≤ reference K ∧ reference K ≤ K ∧ (K:ℝ) ≤ reference K + 1 := by
  unfold reference
  exact_mod_cast (show 1 ≤ 2*(K/2) ∧ 2*(K/2) ≤ K ∧ K ≤ 2*(K/2)+1 by omega)

lemma near_half (hk : 2 ≤ K) :
    |(∑ j ∈ range (K+3), poisson (reference K) j)-1/2| ≤ 27/√(reference K) := by
  obtain ⟨hm,hb,hu⟩ := ref_bounds hk
  have ha := tail_sum (reference K) 1 (K+2)
  have hz : ∀ j, angle 1 (K+2) j = jump (K+2) j := by simp [angle,jump]
  have ht : tail (reference K) 1 (K+2) =
      ∑ j ∈ range (K+3), poisson (reference K) j := by
    apply sum_congr rfl
    intro j hj
    rw [hz,jump,if_pos (by rw [mem_range] at hj; omega),one_mul]
  rw [ht] at ha
  simp only [hz] at ha
  exact reflected_half hm (by push_cast; linarith) (by push_cast; linarith) ha

theorem second_bound (hk : 2 ≤ K) (ht : t ≤ K) :
    |secondPass K t-1/2| ≤ penalty K := by
  have hm : 0 < reference K := lt_of_lt_of_le zero_lt_one (ref_bounds hk).1
  have h := second_screen hk (by omega : t ≤ K+1)
  simp only [localError,Board.loss,← expect_mul,expect_add_distrib,
    sum_add_distrib,← sum_mul] at h
  have h1 := add_le_add (overlap_sum hk (by omega : t ≤ K+1)) (crowd_sum hk ht)
  have h2 := discrepancy_sum hk ht
  have h3 := middle_mean hk (by omega : t ≤ K+1)
  have h4 := add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1
      (by positivity : 0 ≤ 2/reference K)) (mul_le_mul_of_nonneg_right h2
      (by positivity : 0 ≤ 7/√(reference K)))) (mul_le_mul_of_nonneg_right h3
      (by positivity : 0 ≤ 7/√(reference K)))
  refine (abs_sub_le _ (∑ j ∈ range (K+3), poisson (reference K) j) _).trans
    ((add_le_add (h.trans h4) (near_half hk)).trans (le_of_eq ?_))
  unfold penalty
  ring
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.second_bound
