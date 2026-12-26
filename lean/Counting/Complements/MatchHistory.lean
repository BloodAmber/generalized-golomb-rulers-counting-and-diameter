import Counting.Complements.MatchPreserve
import Counting.Complements.MatchWatch

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs

open Filter Topology

abbrev History (K : ℕ) := ↥(Icc 1 ((K+2)/2)) → ℕ × ℕ × ℕ

def history (w : Population K t) : History K := fun j =>
  (edges j.val (K+2-j.val) w.val, edges (K+2-j.val) j.val w.val, residual (K+2) j.val w.val)

lemma watch_history (i : ℕ) (w : Population K t) (σ : Shuffle (matrix i w).n) :
    watch history i w σ = history w := by
  unfold watch
  split
  next hi =>
    funext j
    obtain ⟨hj,hu⟩ := mem_Icc.mp j.property
    obtain ⟨h1,h2,h3⟩ := preserve_triple hi (by omega : 0 < j.val) (by omega) (extend σ) w
    exact Prod.ext h1 (Prod.ext h2 h3)
  rfl

lemma no_influence : sensitivity (history (K:=K) (t:=t)) = 0 := by
  simp [sensitivity,Board.influence,Board.touch,watch_history]

theorem history_bound (hk : 2 ≤ K) (ht : t ≤ K)
    (f : History K → ℕ → ℝ) (hf : ∀ z j, 0 ≤ f z j ∧ f z j ≤ 1) :
    |(𝔼 w : Population K t, f (history w) (statistic K w.val)) -
      𝔼 w : Population K t, poissonTest (reference K) f (history w)| ≤
        penalty K - 27/√(reference K) := by
  simpa only [no_influence,zero_mul,add_zero] using joint_bound hk ht history f hf

theorem history_limit (t : ℕ → ℕ) (ht : ∀ᶠ K in atTop, t K ≤ K)
    (f : ∀ K, History K → ℕ → ℝ) (hf : ∀ K z j, 0 ≤ f K z j ∧ f K z j ≤ 1) :
    Tendsto (fun K =>
      (𝔼 w : Population K (t K), f K (history w) (statistic K w.val)) -
      𝔼 w : Population K (t K), poissonTest (reference K) (f K) (history w))
        atTop (𝓝 0) := by
  have h := err_limit.const_mul (282+44*exp 2)
  rw [mul_zero] at h
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop 2,ht,h.eventually (gt_mem_nhds hε)] with K hk hu he
  rw [Real.dist_eq,sub_zero]
  exact (history_bound hk hu (f K) (hf K)).trans_lt
    ((sub_le_self _ (by positivity)).trans_lt ((penalty_rate hk).trans_lt he))
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.history_bound
#print axioms SlotMatch.Cut.history_limit
