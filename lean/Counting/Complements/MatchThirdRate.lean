import Counting.Complements.MatchCrossLog

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs


open Filter Topology

def thirdError (K : ℕ) := (8850+156*exp 2)*(err K/√(K:ℝ))

lemma third_rate (hk : 2 ≤ K) (ht : t ≤ K) :
    penalty K + crossCost (fun _ : Unit => hit (K+4)) K t *
      (2*(7/√(reference K))) ≤ thirdError K := by
  obtain ⟨hm,_,hu⟩ := ref_bounds hk
  have hp : 0 < reference K := by linarith
  have hl := log_nonneg (show (1:ℝ) ≤ K by exact_mod_cast (show 1 ≤ K by omega))
  have hc : √(K:ℝ) ≤ 2*√(reference K) := by
    nlinarith [sq_sqrt hp.le,sq_sqrt (Nat.cast_nonneg K),Real.sqrt_nonneg (reference K)]
  have hs : 2*(7/√(reference K)) ≤ 28/√(K:ℝ) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hb : crossCost (fun _ : Unit => hit (K+4)) K t ≤ (4*exp 2+306)*err K := by
    refine (cross_log hk ht).trans ?_
    unfold err
    nlinarith [exp_pos (2:ℝ)]
  refine (add_le_add (penalty_rate hk) (mul_le_mul hb hs (by positivity)
    (by unfold err; positivity))).trans ?_
  unfold thirdError
  exact le_of_eq (by ring)

theorem third_joint_rate (hk : 2 ≤ K) (ht : t ≤ K)
    (f : History K × ℕ → ℕ → ℝ) (hf : ∀ z j, 0 ≤ f z j ∧ f z j ≤ 1) :
    |(𝔼 w : Population K t, f (history w, third w) (statistic K w.val)) -
      𝔼 w : Population K t, poissonTest (reference K) f (history w, third w)| ≤
        thirdError K :=
  (third_joint hk ht f hf).trans ((add_le_add (sub_le_self _ (by positivity)) le_rfl).trans
    (third_rate hk ht))

theorem third_error_limit : Tendsto thirdError atTop (𝓝 0) := by
  simpa only [mul_zero] using err_limit.const_mul (8850+156*exp 2)

theorem third_joint_limit (t : ℕ → ℕ) (ht : ∀ᶠ K in atTop, t K ≤ K)
    (f : ∀ K, History K × ℕ → ℕ → ℝ) (hf : ∀ K z j, 0 ≤ f K z j ∧ f K z j ≤ 1) :
    Tendsto (fun K =>
      (𝔼 w : Population K (t K), f K (history w, third w) (statistic K w.val)) -
      𝔼 w : Population K (t K), poissonTest (reference K) (f K) (history w, third w))
        atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop 2,ht,third_error_limit.eventually (gt_mem_nhds hε)]
    with K hk hu he
  rw [Real.dist_eq,sub_zero]
  exact (third_joint_rate hk hu (f K) (hf K)).trans_lt he

theorem third_pass_limit (t : ℕ → ℕ) (ht : ∀ᶠ K in atTop, t K ≤ K) :
    Tendsto (fun K =>
      (𝔼 w : Population K (t K), jump (K+3) (third w) * jump (K+2) (statistic K w.val)) -
      (𝔼 w : Population K (t K), jump (K+3) (third w)) * (1/2)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop 2,ht,third_error_limit.eventually (gt_mem_nhds hε)]
    with K hk hu he
  rw [Real.dist_eq,sub_zero]
  exact (third_pass hk hu).trans_lt ((third_rate hk hu).trans_lt he)

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.third_joint_rate
#print axioms SlotMatch.Cut.third_error_limit
#print axioms SlotMatch.Cut.third_joint_limit
#print axioms SlotMatch.Cut.third_pass_limit
