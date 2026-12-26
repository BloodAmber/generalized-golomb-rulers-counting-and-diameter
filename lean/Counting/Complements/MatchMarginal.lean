import Counting.Complements.MatchLead

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs


def leftover (w : Population K t) := SlotMatch.middle (K+3) w.val +
  ∑ i ∈ cuts (K+1) \ cuts K, primary i w

lemma third_decomposition (hk : 2 ≤ K) (w : Population K t) :
    third w = leftover w + ∑ i ∈ cuts K, primary i w := by
  obtain ⟨hp,he⟩ := third_edges hk w
  have hs : cuts K ⊆ cuts (K+1) := by
    intro i hi
    rw [cuts,mem_Icc] at hi ⊢
    omega
  rw [he,
    leftover,add_assoc,sum_sdiff hs]
  exact edge_split (K+3) hp

def marginalError (K t : ℕ) :=
  (∑ i ∈ cuts K, 𝔼 w : Population K t, (localError (lead i w) 2 (reference K) +
    tax (lead i w) (rimMatrix (other K i) i w) * (2*(7/√(reference K))))) +
      (𝔼 w : Population K t, (leftover w:ℝ)) * (7/√(reference K))

theorem marginal_bound (hk : 2 ≤ K)
    (f : History K → ℕ → ℝ) (hf : ∀ z j, 0 ≤ f z j ∧ f z j ≤ 1) :
    |(𝔼 w : Population K t, f (history w) (third w)) -
      𝔼 w : Population K t, poissonTest (reference K) f (history w)| ≤
        marginalError K t := by
  have hm := (ref_bounds hk).1
  have hp : 0 < reference K := by linarith
  have hu : ∑ _i ∈ cuts K, (2:ℝ) = reference K := by
    have hc : (cuts K).card = K/2 := by rw [cuts,Nat.card_Icc]; omega
    rw [sum_const,hc,nsmul_eq_mul,reference,mul_comm]
  have ha (z : History K) : HasSum (fun k => f z k * poisson (reference K) k)
      (poissonTest (reference K) f z) :=
    (Summable.of_nonneg_of_le (fun k => mul_nonneg (hf z k).1 (pois_pos hp k).le)
      (fun k => mul_le_of_le_one_left (pois_pos hp k).le (hf z k).2)
      (poisson_sum _).summable).hasSum
  refine moving_compare (cuts K) primary third leftover lead (fun _ => 2)
    history movingRecord (fun i w => rimMatrix (other K i) i w)
    (third_decomposition hk) ?_ ?_ hm hu hf ha
  · intro i hi
    rw [cuts,mem_Icc] at hi
    exact third_moving (by omega) (by omega)
  · intro i _ w σ τ he
    unfold movingRecord
    rw [he]

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.third_decomposition
#print axioms SlotMatch.Cut.marginal_bound
