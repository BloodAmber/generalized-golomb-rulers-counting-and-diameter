import Counting.Complements.MatchRate

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs

open Filter Topology

def surviving (K t : ℕ) := (passing (K+3) (K+2) (screened K t)).length

def estimateTwo (K t : ℕ) : ℝ :=
  ((adjProduct (K+2) (gaps K t) / multiplicityFact (gaps K t) : ℕ) : ℝ) *
    approx K t / 2

theorem pass_ratio (K t : ℕ) :
    secondPass K t = (surviving K t : ℝ) / (screened K t).length := by
  let f : WordTest := fun w => if statistic K w ≤ K+2 then 1 else 0
  have e (L : List (List ℕ)) : (L.map f).sum = ((passing (K+3) (K+2) L).length:ℝ) := by
    induction L with
    | nil => simp [passing]
    | cons w L ih =>
      unfold passing at *
      rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
      by_cases h : (segSums w).count (K+3) ≤ K+2 <;> simp [f,statistic,h,add_comm]
  unfold secondPass
  rw [population_avg f,avg,e]
  rfl

lemma ratio_product (hk : 2 ≤ K) (ht : t ≤ K) :
    (surviving K t : ℝ)/estimateTwo K t =
      (fraction K t / approx K t) * (2 * secondPass K t) := by
  obtain ⟨u⟩ := inhabited_screen (by omega : 0 < K) (by omega : t ≤ K+1)
  have hn : 0 < (screened K t).length := List.length_pos_of_mem (List.mem_toFinset.mp u.property)
  have h : (0:ℝ) < (screened K t).length := by positivity
  rw [estimateTwo,← unlabelled_count_eq_adjProduct_div _ (sorted K t),pass_ratio]
  change _ = (((screened K t).length:ℝ) / (validWords (K+2) (gaps K t)).length /
    approx K t) * _
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  have hc := mul_inv_cancel₀ h.ne'
  linear_combination -2 * (surviving K t:ℝ) *
    ((validWords (K+2) (gaps K t)).length:ℝ)⁻¹ * (approx K t)⁻¹ * hc

theorem two_relative (t : ℕ → ℕ) (ht : ∀ᶠ K in atTop, t K ≤ K) :
    Tendsto (fun K => (surviving K (t K):ℝ)/estimateTwo K (t K)) atTop (𝓝 1) := by
  have h := (first_limit t ht).mul ((second_limit t ht).const_mul 2)
  rw [show (1:ℝ)*(2*(1/2))=1 by norm_num] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2,ht] with K hk hu
  exact (ratio_product hk hu).symm
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.pass_ratio
#print axioms SlotMatch.Cut.two_relative
