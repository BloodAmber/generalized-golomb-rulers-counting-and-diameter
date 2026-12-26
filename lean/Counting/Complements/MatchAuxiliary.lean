import Counting.Complements.MatchOther
import Counting.Complements.MatchLeadNumeric

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs


lemma boundary_mean (ht : t ≤ K) (hi : 2 ≤ i) (hu : 2*i ≤ K+2) :
    (𝔼 w : Population K t, (boundary (K+2) i w.val:ℝ)) ≤ 2 := by
  letI := inhabited_screen (by omega : 0 < K) (by omega : t ≤ K+1)
  have h := watch_law (history (K:=K) (t:=t)) hu (fun _ x _ => (x:ℝ))
  refine h.le.trans (expect_le univ_nonempty fun w _ => ?_)
  rw [Board.score_mean]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact mean_two (by omega) hu w

lemma lead_nonneg (w : Population K t) : 0 ≤ (lead i w).mean := by
  unfold Board.mean
  exact sum_nonneg fun x _ => expect_nonneg fun y _ => by positivity

def otherTax (i : ℕ) (w : Population K t) :=
  tax (lead i w) (rimMatrix (other K i) i w)

lemma other_point (ht : t ≤ K) (hi : 0 < i) (hu : 2*(i+1) ≤ K+2) (w : Population K t)
    (hm : (lead (i+1) w).mean ≤ 4) :
    otherTax (i+1) w ≤ 4/(K:ℝ)*rowTotal (i+1) w (closeRow (K+3-(i+1))) +
      96/i + 4*central K (i+1) := by
  refine (other_rectangle hu w).trans ?_
  have hn : (i:ℝ)*K ≤ 2*((matrix (i+1) w).n:ℝ) := width_lower hu w
  have h := tax_numeric (D:=rowTotal (i+1) w (closeRow (K+3-(i+1)))/2)
    (E:=colTotal (i+1) w (lowEnd (i+1))) (M:=(lead (i+1) w).mean/2)
    (z:=central K (i+1)) (S:=colTotal (i+1) w (colCap (K+2) (i+1)))
    (by exact_mod_cast (show 2 ≤ K by omega)) (by exact_mod_cast (show 1 ≤ i by omega))
    (by exact_mod_cast (show 2*i ≤ K by omega)) hn
    (by unfold rowTotal; positivity) (by simpa using colTotal_lowEnd (by omega) hu w)
    (rowTotal_rowCap_le (by omega) hu ht w) (by simpa [central,ite_mul] using colTotal_colCap (by omega) hu w)
    (div_nonneg (lead_nonneg w) (by norm_num)) (by linarith) (by unfold central; split <;> norm_num)
  convert mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2 by norm_num) using 1 <;> ring

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.boundary_mean
#print axioms SlotMatch.Cut.other_point
