import Counting.Complements.MatchMarginal

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs


theorem product_bound (hk : 2 ≤ K) (ht : t ≤ K)
    (f : History K × ℕ → ℕ → ℝ) (hf : ∀ z j, 0 ≤ f z j ∧ f z j ≤ 1) :
    |(𝔼 w : Population K t, f (history w, third w) (statistic K w.val)) -
      𝔼 w : Population K t, poissonTest (reference K)
        (fun h u => poissonTest (reference K) f (h,u)) (history w)| ≤
        thirdError K + marginalError K t := by
  have hp : 0 < reference K := lt_of_lt_of_le zero_lt_one (ref_bounds hk).1
  have hg (z : History K × ℕ) :
      0 ≤ poissonTest (reference K) f z ∧ poissonTest (reference K) f z ≤ 1 := by
    have h₁ (k) := mul_nonneg (hf z k).1 (pois_pos hp k).le
    have h₂ (k) := mul_le_of_le_one_left (pois_pos hp k).le (hf z k).2
    have ha := (Summable.of_nonneg_of_le h₁ h₂ (poisson_sum _).summable).hasSum
    exact ⟨ha.nonneg h₁,hasSum_le h₂ ha (poisson_sum _)⟩
  exact (abs_sub_le _ _ _).trans (add_le_add (third_joint_rate hk ht f hf)
    (marginal_bound hk (t:=t) (fun h u => poissonTest (reference K) f (h,u))
      (fun h u => hg (h,u))))

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.product_bound
