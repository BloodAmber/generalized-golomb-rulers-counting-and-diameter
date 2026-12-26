import Counting.Complements.MatchMarginalRate

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs


lemma cutoff_sum (m : ℝ) (b : ℕ) :
    HasSum (fun k => jump b k * poisson m k) (∑ j ∈ range (b+1), poisson m j) := by
  have ha := tail_sum m 1 b
  have hz : ∀ j, angle 1 b j = jump b j := by simp [angle,jump]
  have ht : tail m 1 b = ∑ j ∈ range (b+1), poisson m j := by
    apply sum_congr rfl
    intro j hj
    rw [hz,jump,if_pos (by rw [mem_range] at hj; omega),one_mul]
  simpa only [ht,hz] using ha

lemma third_half (hk : 2 ≤ K) :
    |(∑ j ∈ range (K+4), poisson (reference K) j)-1/2| ≤ 81/√(reference K) := by
  obtain ⟨hm,hb,hu⟩ := ref_bounds hk
  have hp : 0 < reference K := by linarith
  have ha := reflected_half hm (b:=K+1) (by push_cast; linarith) (by push_cast; linarith)
    (cutoff_sum _ _)
  have hd := near_half hk
  have hs : poisson (reference K) (K+3) ≤ poisson (reference K) (K+2) := by
    apply le_of_mul_le_mul_left _ (show 0 < ((K+3:ℕ):ℝ) by positivity)
    rw [pois_step]
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (pois_pos hp _).le
  rw [sum_range_succ] at hd
  rw [sum_range_succ,sum_range_succ,show (81:ℝ)/√(reference K)=3*(27/√(reference K)) by ring]
  rw [abs_le] at ha hd ⊢
  constructor <;> linarith [pois_pos hp (K+3)]

def thirdPass (K t : ℕ) := 𝔼 w : Population K t, jump (K+3) (third w)

theorem third_pass_rate (hk : 6 ≤ K) (ht : t ≤ K) :
    |thirdPass K t - 1/2| ≤ marginalRate K + 81/√(reference K) := by
  letI := inhabited_screen (by omega : 0 < K) (by omega : t ≤ K+1)
  have h := marginal_bound (t:=t) (by omega : 2 ≤ K) (fun _ => jump (K+3))
    (by intro z k; simp only [jump]; split <;> norm_num)
  simp only [poissonTest,(cutoff_sum (reference K) (K+3)).tsum_eq,Fintype.expect_const] at h
  exact (abs_sub_le _ _ _).trans (add_le_add (h.trans (marginal_rate hk ht))
    (third_half (by omega)))

open Filter Topology

theorem third_limit (t : ℕ → ℕ) (ht : ∀ᶠ K in atTop, t K ≤ K) :
    Tendsto (fun K => thirdPass K (t K)) atTop (𝓝 (1/2)) := by
  have h := err_limit.const_mul (14048+200*exp 2+162)
  rw [mul_zero] at h
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop 6,ht,h.eventually (gt_mem_nhds hε)] with K hk hu he
  rw [Real.dist_eq]
  refine (third_pass_rate hk hu).trans_lt (lt_of_le_of_lt ?_ he)
  obtain ⟨hm,_,hv⟩ := ref_bounds (by omega : 2 ≤ K)
  have hp : 0 < reference K := by linarith
  have hl := log_nonneg (show (1:ℝ) ≤ K by exact_mod_cast (show 1 ≤ K by omega))
  have hc : √(K:ℝ) ≤ 2*√(reference K) := by
    nlinarith [sq_sqrt hp.le,sq_sqrt (Nat.cast_nonneg K),Real.sqrt_nonneg (reference K)]
  rw [add_mul (14048+200*exp 2)]
  refine add_le_add le_rfl ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold err
  nlinarith [Real.sqrt_nonneg (reference K)]

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.third_half
#print axioms SlotMatch.Cut.third_pass_rate
#print axioms SlotMatch.Cut.third_limit
