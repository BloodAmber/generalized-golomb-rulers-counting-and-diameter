import Counting.Complements.MatchDeviation
import Counting.Complements.MatchReflect

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs

open Filter Topology

theorem reflected_half {m a : ℝ} {b : ℕ} (hm : 1 ≤ m) (hb : m ≤ b)
    (hu : (b:ℝ) ≤ m+3) (ha : HasSum (fun k => jump b k * poisson m k) a) :
    |a-1/2| ≤ 27/√m := by
  have hp : 0 < m := by linarith
  have hh (k) : 0 ≤ jump b k ∧ jump b k ≤ 1 := by unfold jump; split <;> norm_num
  have hl : 0 ≤ a := ha.nonneg (fun i => mul_nonneg (hh i).1 (pois_pos hp i).le)
  have hv : a ≤ 1 := hasSum_le (fun i => mul_le_of_le_one_left (pois_pos hp i).le (hh i).2)
    ha (poisson_sum _)
  let g := fun i => jump b i - a
  have hg (i) : |g i| ≤ 1 := abs_le.mpr ⟨by unfold g; linarith [(hh i).1],
    by unfold g; linarith [(hh i).2]⟩
  have hs : HasSum (fun k => g k * poisson m k) 0 := by
    simpa [g,sub_mul] using ha.sub ((poisson_sum m).mul_left a)
  let f := solution m g
  have hz : f 0 = 0 := by simp [f,solution]
  have hc : HasSum (fun k => (1-jump b k-a) * poisson m k) (1-a-a) := by
    simpa [sub_mul] using ((poisson_sum m).sub ha).sub ((poisson_sum m).mul_left a)
  have h : |1-a-a| ≤ 53/√m := by
    apply le_of_tendsto hc.tendsto_sum_nat.abs
    filter_upwards [eventually_ge_atTop (2*b+2)] with N hN
    have he : (∑ k ∈ range N, (flux m b f (k+1)-flux m b f k)) = 0 := by
      rw [sum_range_sub,flux,flux,show 2*b+2-N=0 by omega,hz]
      simp
    rw [← add_zero (∑ k ∈ range N, (1-jump b k-a)*poisson m k),← he,← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun k _ => reflected_point hm hb hu hl hv
      f hz (stein_eq hp g) (solution_diff hp hg hs) (sup_solution hm hg hs) k)).trans ?_)
    have ht : ∑ k ∈ range N, poisson m k ≤ 1 :=
      sum_le_hasSum _ (fun i _ => (pois_pos hp i).le) (poisson_sum m)
    simp only [add_mul,sum_add_distrib]
    have hr : (∑ k ∈ range N, |m-k| * (2/m) * poisson m k) =
        (∑ k ∈ range N, |m-k| * poisson m k) * (2/m) := by
      rw [sum_mul]
      exact sum_congr rfl fun k _ => mul_right_comm _ _ _
    rw [hr,← mul_sum]
    refine (add_le_add (mul_le_mul_of_nonneg_right (pois_deviation hm N) (by positivity : 0 ≤ 2/m))
      (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 49/√m))).trans ?_
    apply le_of_eq
    field_simp
    linear_combination 4 * √m * (sq_sqrt hp.le)
  have hr : 0 ≤ 1/√m := by positivity
  rw [show 53/√m = 53*(1/√m) by ring] at h
  rw [show 27/√m = 27*(1/√m) by ring]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h).2],by linarith [(abs_le.mp h).1]⟩
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.reflected_half
