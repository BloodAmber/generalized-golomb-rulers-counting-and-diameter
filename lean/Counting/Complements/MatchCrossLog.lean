import Counting.Complements.MatchCloseBound

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs


def seamTax (i : ℕ) (w : Population K t) :=
  tax (matrix i w) (rimMatrix (hit (K+4)) i w)

lemma seam_point (ht : t ≤ K) (hi : 0 < i) (hu : 2*(i+1) ≤ K+2) (w : Population K t) :
    seamTax (i+1) w ≤ 4/(K:ℝ)*rowTotal (i+1) w (closeRow (K+3-(i+1))) +
      48/i + 2*central K (i+1) := by
  refine (third_rectangle hu w).trans ?_
  have hn : (i:ℝ)*K ≤ 2*((matrix (i+1) w).n:ℝ) := width_lower hu w
  refine tax_numeric (by exact_mod_cast (show 2 ≤ K by omega))
    (by exact_mod_cast (show 1 ≤ i by omega))
    (by exact_mod_cast (show 2*i ≤ K by omega)) hn
    (by unfold rowTotal; positivity) ?_ (rowTotal_rowCap_le (by omega) hu ht w)
    ?_ ?_ (mean_two hi hu w) (by unfold central; split <;> norm_num)
  · simpa using colTotal_lowEnd (by omega) hu w
  · simpa [central,ite_mul] using colTotal_colCap (by omega) hu w
  · unfold Board.mean
    exact sum_nonneg fun x _ => expect_nonneg fun y _ => by positivity

theorem seam_mean (ht : t ≤ K) (hi : 0 < i) (hu : 2*(i+1) ≤ K+2) :
    (𝔼 w : Population K t, seamTax (i+1) w) - 2*central K (i+1) ≤
      (4*exp 2+304)/i := by
  have hk : 0 < K := by omega
  letI := inhabited_screen hk (by omega : t ≤ K+1)
  rw [sub_le_iff_le_add]
  refine (expect_le_expect (s:=univ) (fun w _ => seam_point ht hi hu w)).trans ?_
  rw [expect_add_distrib,expect_add_distrib,← mul_expect,Fintype.expect_const,Fintype.expect_const]
  refine add_le_add ?_ le_rfl
  refine (add_le_add (mul_le_mul_of_nonneg_left (close_bound ht hi hu)
    (by positivity : 0 ≤ 4/(K:ℝ))) le_rfl).trans ?_
  exact le_of_eq (by field_simp; ring)

theorem cross_log (hk : 2 ≤ K) (ht : t ≤ K) :
    crossCost (fun _ : Unit => hit (K+4)) K t ≤ (4*exp 2+304)*(1+log K)+2 := by
  have h := harmonic_cuts hk (f:=fun i => (𝔼 w : Population K t, seamTax i w) - 2*central K i)
    (c:=4*exp 2+304) (by positivity) (fun _ hi hu => seam_mean ht hi hu)
  rw [sum_sub_distrib,← mul_sum] at h
  have hc : ∑ i ∈ cuts K, central K i ≤ 1 := by
    rw [sum_eq_single ((K+2)/2)]
    · unfold central; split <;> norm_num
    · intro i _ hn
      exact if_neg (by omega)
    · intro hn
      rw [cuts,mem_Icc] at hn
      omega
  simp only [crossCost,Fintype.sum_unique]
  unfold seamTax at h
  linarith

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.seam_point
#print axioms SlotMatch.Cut.seam_mean
#print axioms SlotMatch.Cut.cross_log
