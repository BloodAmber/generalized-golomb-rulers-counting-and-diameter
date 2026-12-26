import Counting.Complements.StableInventory
import Probability.Euler.ExitBudget

namespace ComplementPairs.Stage.Threshold
open Adjacency Finset Greedy LastExit.BalancedDigraph
noncomputable section

variable {K t j : ℕ}

lemma bounds (hk : 0 < K) (hj : 2*j ≤ K) (ht : t ≤ K) :
    0 ≤ portion K t j ∧ portion K t j ≤ 2 ∧
      (2*j < K → 2 - 8/((j:ℝ)+1) ≤ portion K t j) := by
  have h1 : (1:ℝ) ≤ K := by exact_mod_cast hk
  have h2 : 2*(j:ℝ) ≤ K := by exact_mod_cast hj
  have h3 : (t:ℝ) ≤ K := by exact_mod_cast ht
  have h4 : 0 ≤ (K:ℝ)-j := by linarith
  unfold portion
  split
  · next h =>
    have hp : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have hd : 0 < (j:ℝ)^2+2*j+t := by
      have : 0 < (j:ℝ) := by linarith
      positivity
    exact ⟨div_nonneg (mul_nonneg (by positivity) (by linarith)) hd.le,
      (div_le_iff₀ hd).mpr (by nlinarith),by omega⟩
  · have hd : 0 < 1+(t:ℝ)+K+j*(K-j:ℝ) := by positivity
    refine ⟨by positivity,(div_le_iff₀ hd).mpr (by nlinarith),fun _ => ?_⟩
    rw [le_div_iff₀ hd]
    field_simp
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ j by positivity),
      mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ j by positivity),
      mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ j by positivity)]

theorem estimate (hk : 2 ≤ K) (ht : t ≤ K)
    (hn : 0 < (validWords (K+2) (gaps K t)).length) :
    (K:ℝ)+t-2-8*(1+Real.log K) ≤ expected K t ∧ expected K t ≤ (K:ℝ)+t := by
  rw [greedy_mean (by omega) hn,sum_range_succ']
  have h0 : portion K t 0 = 0 := by simp [portion,show 0 ≠ K by omega]
  rw [h0,add_zero]
  constructor
  · let m := (K-1)/2
    have hsub : range m ⊆ range (K/2) := range_mono (by unfold m; omega)
    have hlow : ∑ i ∈ range m, (2-8/((i:ℝ)+1)) ≤ ∑ i ∈ range (K/2), portion K t (i+1) := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub ?_)
      · refine sum_le_sum fun i hi => ?_
        have hh : 2*(i+1)<K := by unfold m at hi; simp at hi; omega
        apply le_trans _ ((bounds (by omega) hh.le ht).2.2 hh)
        push_cast
        exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by linarith)) _
      · intro i hi _
        simp at hi
        exact (bounds (by omega) (by omega) ht).1
    have hh : harmonic m ≤ 1+Real.log K := by
      apply le_trans _ (harmonic_le_one_add_log (show 1 ≤ K by omega))
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by unfold m; omega))
      intros; positivity
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,show
        (∑ i ∈ range m, 8/((i:ℝ)+1)) = 8*harmonic m by simp [harmonic,mul_sum,div_eq_mul_inv]] at hlow
    have hkm : (K:ℝ) ≤ 2*m+2 := by exact_mod_cast (show K ≤ 2*m+2 by unfold m; omega)
    linarith
  · have hu : ∑ i ∈ range (K/2), portion K t (i+1) ≤ ∑ _i ∈ range (K/2), (2:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      simp at hi
      exact (bounds (by omega) (by omega) ht).2.1
    rw [sum_const,card_range,nsmul_eq_mul] at hu
    have h : ((K/2 : ℕ):ℝ)*2 ≤ K := by exact_mod_cast Nat.div_mul_le_self K 2
    linarith

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.estimate
