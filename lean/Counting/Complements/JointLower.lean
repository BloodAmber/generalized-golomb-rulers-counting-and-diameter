import Counting.Complements.PoolBounds
import Counting.Complements.DrawLower
import Diameter.Rejection.BinomialLower

namespace ComplementPairs
open Adjacency Finset Real

theorem joint_lower (K : ℕ) (b : ℕ → ℕ) {S : Finset ℕ}
    (hs : ∀ i ∈ S, 1 ≤ i ∧ 2*i<K+1)
    (hn : 0 < (validWords (K+1) (inventoryList b K)).length)
    {r : ℕ} {u q s : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ q) (hq' : q ≤ 1/2)
    (hs' : 0 < s)
    (hr : ∀ i ∈ S, r ≤ b i)
    (scale : ∀ i ∈ S, s*r ≤ u*b i)
    (hit : ∀ i ∈ S, (population K b i:ℝ)*u ≤ (b (K+1-i):ℝ) - r)
    (miss : ∀ i ∈ S, (b (K+1-i):ℝ) ≤ ((population K b i:ℝ) - b i)*q) :
    let W := validWords (K+1) (inventoryList b K)
    exp (∑ i ∈ S, ((r:ℝ)*log s - 2*q*b i)) ≤
      ((W.filter (outcome (K+1) S (fun _ => r))).length:ℝ) / W.length := by
  dsimp only
  rw [inventory_joint K b hs hn, Real.exp_sum]
  apply prod_le_prod (fun _ _ => exp_nonneg _)
  intro i hi
  obtain ⟨hN,hB⟩ := max_le_iff.mp
    (population_bounds K b (hs i hi).1 (hs i hi).2 hn)
  exact (Sharpness.weighted_lower hu hq hq' hs' (hr i hi) (scale i hi)).trans
    (draw_lower hB hN hu (by linarith) (by linarith) (hit i hi)
      (by rw [sub_sub_cancel]; exact miss i hi))

end ComplementPairs
#print axioms ComplementPairs.joint_lower
