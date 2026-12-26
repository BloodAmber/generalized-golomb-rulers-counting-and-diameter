import Counting.Complements.MatchLeadPoint

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs


lemma lead_crowd_sum (hk : 2 ≤ K) (ht : t ≤ K) :
    (∑ i ∈ cuts K, 𝔼 w : Population K t, (lead i w).mean*(lead i w).crowd) ≤
      24*(1+log K) := by
  letI := inhabited_screen (by omega : 0 < K) (by omega : t ≤ K+1)
  apply harmonic_cuts hk (by norm_num)
  intro i hi hu
  apply expect_le univ_nonempty
  intro w _
  have h := lead_estimates ht hi hu w
  rw [show (24:ℝ)/i = 4*(6/(i:ℝ)) by ring]
  exact (mul_le_mul_of_nonneg_left h.2.1 (lead_nonneg w)).trans
    (mul_le_mul_of_nonneg_right h.1 (by positivity))

lemma lead_gap_sum (hk : 2 ≤ K) (ht : t ≤ K) :
    (∑ i ∈ cuts K, 𝔼 w : Population K t, |2-(lead i w).mean|) ≤ 24*(1+log K) := by
  letI := inhabited_screen (by omega : 0 < K) (by omega : t ≤ K+1)
  apply harmonic_cuts hk (by norm_num)
  intro i hi hu
  by_cases hh : 2 ≤ i
  · refine (expect_le_expect fun w _ => (lead_estimates ht hi hu w).2.2).trans ?_
    simp only [div_eq_mul_inv,← expect_mul,expect_add_distrib,Fintype.expect_const,← mul_expect]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [screened_hits hk ht (by omega : 0 < i-1) (by omega),
      screened_hits hk ht (by omega : 0 < i+1) hu,boundary_mean ht hh (by omega)]
  · apply expect_le univ_nonempty
    intro w _
    have h := (lead_estimates ht hi hu w).1
    have hp := lead_nonneg (i:=i+1) w
    rw [show (i:ℝ)=1 by exact_mod_cast (show i=1 by omega),div_one]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem other_mean (ht : t ≤ K) (hi : 0 < i) (hu : 2*(i+1) ≤ K+2) :
    (𝔼 w : Population K t, otherTax (i+1) w) - 4*central K (i+1) ≤
      (4*exp 2+352)/i := by
  have hk : 0 < K := by omega
  letI := inhabited_screen hk (by omega : t ≤ K+1)
  rw [sub_le_iff_le_add]
  refine (expect_le_expect (s:=univ) (fun w _ => other_point ht hi hu w (lead_estimates ht hi hu w).1)).trans ?_
  rw [expect_add_distrib,expect_add_distrib,← mul_expect,Fintype.expect_const,Fintype.expect_const]
  refine add_le_add ?_ le_rfl
  refine (add_le_add (mul_le_mul_of_nonneg_left (close_bound ht hi hu)
    (by positivity : 0 ≤ 4/(K:ℝ))) le_rfl).trans ?_
  exact le_of_eq (by field_simp; ring)

theorem other_log (hk : 2 ≤ K) (ht : t ≤ K) :
    (∑ i ∈ cuts K, 𝔼 w : Population K t, otherTax i w) ≤ (4*exp 2+352)*(1+log K)+4 := by
  have h := harmonic_cuts hk (f:=fun i => (𝔼 w : Population K t, otherTax i w) - 4*central K i)
    (c:=4*exp 2+352) (by positivity) (fun _ hi hu => other_mean ht hi hu)
  rw [sum_sub_distrib,← mul_sum] at h
  have hc : ∑ i ∈ cuts K, central K i ≤ 1 := by
    rw [sum_eq_single ((K+2)/2)]
    · unfold central; split <;> norm_num
    · intro i _ hn
      exact if_neg (by omega)
    · intro hn
      rw [cuts,mem_Icc] at hn
      omega
  linarith

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.lead_crowd_sum
#print axioms SlotMatch.Cut.lead_gap_sum
#print axioms SlotMatch.Cut.other_log
