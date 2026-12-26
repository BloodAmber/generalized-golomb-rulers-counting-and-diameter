import Counting.Complements.SteinLimit
import Counting.Complements.MatchSecondBound

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs

open Filter Topology

lemma penalty_rate (hk : 2 ≤ K) :
    penalty K ≤ (282+44*exp 2) * (err K/√(K:ℝ)) := by
  obtain ⟨hm,_,hu⟩ := ref_bounds hk
  have hp : 0 < reference K := by linarith
  have hs : 1 ≤ √(reference K) := by simpa using sqrt_le_sqrt hm
  have hl := log_nonneg (show (1:ℝ) ≤ K by exact_mod_cast (show 1 ≤ K by omega))
  have hc : √(K:ℝ) ≤ 2*√(reference K) := by
    nlinarith [sq_sqrt hp.le,sq_sqrt (Nat.cast_nonneg K),Real.sqrt_nonneg (reference K)]
  have h1 : 2/reference K ≤ 2/√(reference K) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith [sq_sqrt hp.le]
  have h2 : 1/√(reference K) ≤ 2/√(K:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  unfold penalty
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1
    (by positivity : 0 ≤ (4*exp 2+8)*(1+log K))) le_rfl) le_rfl).trans ?_
  calc
    _ ≤ (141+22*exp 2) * (1+log K) * (1/√(reference K)) := by
      rw [show 2/√(reference K) = 2*(1/√(reference K)) by ring,
        show 7/√(reference K) = 7*(1/√(reference K)) by ring,
        show 27/√(reference K) = 27*(1/√(reference K)) by ring]
      have hh : 0 ≤ log K * (1/√(reference K)) := by positivity
      linarith [mul_nonneg (exp_pos 2).le hh]
    _ ≤ (141+22*exp 2) * err K * (2/√(K:ℝ)) := by
      apply mul_le_mul _ h2 (by positivity) (by unfold err; positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold err
      linarith
    _ = _ := by ring

theorem second_limit (t : ℕ → ℕ) (ht : ∀ᶠ K in atTop, t K ≤ K) :
    Tendsto (fun K => secondPass K (t K)) atTop (𝓝 (1/2)) := by
  have h := err_limit.const_mul (282+44*exp 2)
  rw [mul_zero] at h
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop 2,ht,h.eventually (gt_mem_nhds hε)] with K hk hu he
  rw [Real.dist_eq]
  exact ((second_bound hk hu).trans (penalty_rate hk)).trans_lt he
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.penalty_rate
#print axioms SlotMatch.Cut.second_limit
