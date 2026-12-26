import Counting.Complements.MatchMulti

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs


theorem multi_bound {ι : Type} [Fintype ι]
    (hk : 2 ≤ K) (ht : t ≤ K) (g : ι → Fee)
    (f : History K × (ι → ℕ) → ℕ → ℝ) (hf : ∀ z j, 0 ≤ f z j ∧ f z j ≤ 1) :
    |(𝔼 w : Population K t, f (observed g w) (statistic K w.val)) -
      𝔼 w : Population K t, poissonTest (reference K) f (observed g w)| ≤
        penalty K - 27/√(reference K) + crossCost g K t * (2*(7/√(reference K))) :=
  (joint_bound hk ht (observed g) f hf).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (cross_bound g) (by positivity)))

theorem third_joint (hk : 2 ≤ K) (ht : t ≤ K)
    (f : History K × ℕ → ℕ → ℝ) (hf : ∀ z j, 0 ≤ f z j ∧ f z j ≤ 1) :
    |(𝔼 w : Population K t, f (history w, third w) (statistic K w.val)) -
      𝔼 w : Population K t, poissonTest (reference K) f (history w, third w)| ≤
        penalty K - 27/√(reference K) +
          crossCost (fun _ : Unit => hit (K+4)) K t * (2*(7/√(reference K))) := by
  simpa only [observed, ← third_trail hk, poissonTest] using
    multi_bound hk ht (fun _ : Unit => hit (K+4))
      (fun z n => f (z.1,z.2 ()) n) (fun z n => hf _ n)

theorem third_pass (hk : 2 ≤ K) (ht : t ≤ K) :
    |(𝔼 w : Population K t, jump (K+3) (third w) * jump (K+2) (statistic K w.val)) -
      (𝔼 w : Population K t, jump (K+3) (third w)) * (1/2)| ≤
        penalty K + crossCost (fun _ : Unit => hit (K+4)) K t * (2*(7/√(reference K))) := by
  let f := fun z : History K × ℕ => fun n => jump (K+3) z.2 * jump (K+2) n
  have h := third_joint hk ht f (by
    intro z n
    unfold f jump
    split_ifs <;> norm_num)
  let p := ∑ j ∈ range (K+3), poisson (reference K) j
  have he (z : History K × ℕ) : poissonTest (reference K) f z = jump (K+3) z.2 * p := by
    unfold poissonTest f p
    rw [tsum_eq_sum (s:=range (K+3)),mul_sum]
    · apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      unfold jump
      rw [if_pos (show j ≤ K+2 by omega),mul_one]
    · intro j hj
      rw [mem_range] at hj
      unfold jump
      rw [if_neg (show ¬ j ≤ K+2 by omega),mul_zero,zero_mul]
  simp only [he,f,← expect_mul] at h
  let a := 𝔼 w : Population K t, jump (K+3) (third w)
  have hu : |a| ≤ 1 := by
    apply abs_le.mpr
    constructor
    · apply le_trans (by norm_num : (-1:ℝ) ≤ 0)
      exact expect_nonneg (fun w _ => by unfold jump; split <;> norm_num)
    · letI := inhabited_screen (K:=K) (t:=t) (by omega) (by omega)
      apply expect_le univ_nonempty
      intro w _
      unfold jump
      split <;> norm_num
  have hb : |a*p-a*(1/2)| ≤ 27/√(reference K) := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (near_half hk)
  refine (abs_sub_le _ (a*p) _).trans ((add_le_add h hb).trans ?_)
  exact le_of_eq (by ring)

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.multi_bound
#print axioms SlotMatch.Cut.third_joint
#print axioms SlotMatch.Cut.third_pass
