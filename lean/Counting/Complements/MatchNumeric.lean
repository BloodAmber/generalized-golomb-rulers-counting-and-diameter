import Counting.Complements.MatchOverlap

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs

lemma numeric {a b u v B j X Y N : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hj : 0 < j) (hB : j ≤ B)
    (hr : a ≤ B ∧ b ≤ B ∧ 2*B ≤ a+b+2*X)
    (hc : u ≤ j ∧ v ≤ j ∧ 2*j ≤ u+v+2*Y)
    (hn : j*B ≤ N) (hw : N ≤ j*B+3*B) :
    ((a*u+b*v)/N)*((a+b+u+v)/N) ≤ 8/j ∧
    |2-(a*u+b*v)/N| ≤ (6+2*X+2*Y)/j := by
  obtain ⟨ha',hb',hx⟩ := hr
  obtain ⟨hu',hv',hy⟩ := hc
  have hp : 0 < B := hj.trans_le hB
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hn
  have hm : (a*u+b*v)/N ≤ 2 := by
    rw [div_le_iff₀ hN]
    nlinarith [mul_le_mul ha' hu' hu hp.le,mul_le_mul hb' hv' hv hp.le]
  constructor
  · refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (a+b+u+v)/N)).trans ?_
    rw [← mul_div_assoc,div_le_div_iff₀ hN hj]
    nlinarith [mul_le_mul_of_nonneg_right (show a+b+u+v ≤ 4*B by linarith) hj.le]
  · rw [abs_of_nonneg (sub_nonneg.mpr hm),show 2-(a*u+b*v)/N = (2*N-(a*u+b*v))/N by field_simp,div_le_div_iff₀ hN hj]
    have hx' : 0 ≤ X := by linarith
    have hy' : 0 ≤ Y := by linarith
    have h : 2*N-(a*u+b*v) ≤ (6+2*X+2*Y)*B := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hu'),
        mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hv'),
        mul_le_mul_of_nonneg_left hx hj.le,mul_le_mul_of_nonneg_left hy hp.le,
        mul_le_mul_of_nonneg_right hB hx']
    refine (mul_le_mul_of_nonneg_right h hj.le).trans ?_
    rw [mul_assoc,mul_comm B]
    exact mul_le_mul_of_nonneg_left hn (by positivity)

lemma harmonic_cuts (hk : 2 ≤ K) {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j : ℕ, 0 < j → 2*(j+1) ≤ K+2 → f (j+1) ≤ c/j) :
    (∑ i ∈ cuts K, f i) ≤ c * (1+log K) := by
  rw [sum_cuts]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (harmonic_le_one_add_log (show 1 ≤ K by omega)) hc)
  rw [harmonic,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (show K/2 ≤ K by omega))
    (by intros; positivity))
  apply sum_le_sum
  intro j hj
  rw [mem_range] at hj
  rw [← mul_div_assoc,mul_one]
  exact h (j+1) (by omega) (by omega)
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.numeric
#print axioms SlotMatch.Cut.harmonic_cuts
