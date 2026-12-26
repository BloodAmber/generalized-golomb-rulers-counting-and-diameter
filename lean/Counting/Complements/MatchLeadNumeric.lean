import Counting.Complements.MatchProduct

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs


lemma lead_numeric {a b u v B j N : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hj : 1 ≤ j) (hB : j ≤ B)
    (ha : a ≤ B+1) (hb : b ≤ B+1) (hx : u ≤ j) (hy : v ≤ j)
    (hn : j*B ≤ N) :
    (a*u+b*v)/N ≤ 4 ∧ (a+b+u+v)/N ≤ 6/j := by
  have hp : 0 < B := by linarith
  have hj' : 0 < j := by linarith
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hn
  constructor
  · rw [div_le_iff₀ hN]
    nlinarith [mul_le_mul ha hx hu (by positivity),mul_le_mul hb hy hv (by positivity)]
  · rw [div_le_div_iff₀ hN hj']
    nlinarith [mul_le_mul_of_nonneg_right (show a+b+u+v ≤ 6*B by linarith) hj'.le]

lemma lead_gap {a b u v B j X Y N : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hj : 1 ≤ j) (hB : j ≤ B)
    (ha : a ≤ B+1) (hb : b ≤ B+1) (hx : u ≤ j) (hy : v ≤ j)
    (hr : 2*B ≤ a+b+2*X) (hc : 2*j ≤ u+v+2*Y)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hn : j*B ≤ N) (hw : N ≤ j*B+3*B) :
    |2-(a*u+b*v)/N| ≤ (8+2*X+4*Y)/j := by
  have hp : 0 < B := by linarith
  have hj' : 0 < j := by linarith
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hn
  have h1 : 2*N-(a*u+b*v) ≤ (8+2*X+4*Y)*B := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hx),
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hy),
      mul_le_mul_of_nonneg_left hr hj'.le,mul_le_mul_of_nonneg_left hc (show 0 ≤ B+1 by linarith),
      mul_le_mul_of_nonneg_right hB hX,mul_le_mul_of_nonneg_right (show 1 ≤ B by linarith) hY]
  have h2 : a*u+b*v-2*N ≤ (8+2*X+4*Y)*B := by
    nlinarith [mul_le_mul ha hx hu (by positivity),mul_le_mul hb hy hv (by positivity)]
  rw [show 2-(a*u+b*v)/N = (2*N-(a*u+b*v))/N by field_simp,
    abs_div,abs_of_pos hN,div_le_div_iff₀ hN hj']
  have h3 := abs_le.mpr (show -((8+2*X+4*Y)*B) ≤ 2*N-(a*u+b*v) ∧
      2*N-(a*u+b*v) ≤ (8+2*X+4*Y)*B from ⟨by linarith,h1⟩)
  refine (mul_le_mul_of_nonneg_right h3 hj'.le).trans ?_
  rw [mul_assoc,mul_comm B]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.lead_numeric
#print axioms SlotMatch.Cut.lead_gap
