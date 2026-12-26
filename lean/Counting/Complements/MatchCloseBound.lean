import Counting.Complements.MatchCrossNumeric
import Counting.Complements.MatchCapRows
import Counting.Complements.MatchCapCols

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs


theorem mixed_bound (ht : t ≤ K) (hi : 2 ≤ i) (hu : 2*i ≤ K+2) :
    (𝔼 w : Population K t, (mixedCount i w:ℝ)) ≤ 64*((K:ℝ)/i) := by
  letI := inhabited_screen (by omega : 0 < K) (by omega : t ≤ K+1)
  refine (mixed_average hu).trans (expect_le univ_nonempty fun w _ => ?_)
  have hn : ((i:ℝ)-1)*K ≤ 2*((matrix i w).n:ℝ) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [Nat.cast_succ,add_sub_cancel_right]
    exact width_lower hu w
  exact mixed_numeric (by exact_mod_cast (show 2 ≤ K by omega))
    (by exact_mod_cast hi) hn (rowTotal_rowCap_le hi hu ht w)
    (colTotal_count_comp hi hu w) (by unfold colTotal; positivity)

theorem close_bound (ht : t ≤ K) (hi : 0 < i) (hu : 2*(i+1) ≤ K+2) :
    (𝔼 w : Population K t, rowTotal (i+1) w (closeRow (K+3-(i+1)))) ≤
      (exp 2+64)*((K:ℝ)/i) := by
  by_cases h : 2 ≤ i
  · refine (expect_le_expect (s:=univ) (fun w _ => close_split (i:=i) (K:=K) (t:=t) w)).trans ?_
    rw [expect_add_distrib,add_mul]
    exact add_le_add (row_overlap (by omega) hi hu) (mixed_bound ht h (by omega))
  · have hk : (2:ℝ) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
    letI := inhabited_screen (by omega : 0 < K) (by omega : t ≤ K+1)
    apply expect_le univ_nonempty
    intro w _
    have he : rowTotal (i+1) w (closeRow (K+3-(i+1))) ≤
        rowTotal (i+1) w (rowCap (K+3-(i+1))) := by
      apply sum_le_sum
      intro x _
      apply Nat.cast_le.mpr
      unfold closeRow rowCap
      split_ifs <;> omega
    refine (he.trans (rowTotal_rowCap_le (by omega) hu ht w)).trans ?_
    rw [show i = 1 by omega,Nat.cast_one,div_one]
    nlinarith [exp_pos (2:ℝ)]

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.mixed_bound
#print axioms SlotMatch.Cut.close_bound
