import Counting.Complements.MatchHigh
import Counting.Complements.MatchRows
import Counting.Complements.MatchGate

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real

lemma zero_floor (t : ℕ) (hk : 0 < K) (hi : 0 < i) (hu : 2*i ≤ K+2) :
    exp (-2) ≤ runPGF (K+2) i (gaps K t) 0 0 := by
  cases i with
  | zero => omega
  | succ j =>
    refine le_trans ?_ (zero_stage t hk (by omega) (proposals_pos K t))
    split
    · exact exp_le_one_iff.mpr (by norm_num)
    exact le_rfl

theorem residual_mean (ht : t ≤ K+1) (hi : 0 < i) (hu : 2*i < K+2) :
    (𝔼 u : Population K t, (residual (K+2) i u.val : ℝ)) ≤ exp 2 * (K/i:ℝ) := by
  have hk : 0 < K := by omega
  obtain ⟨u⟩ := inhabited_screen hk ht
  have hn : 0 < (screened K t).length :=
    List.length_pos_of_mem (List.mem_toFinset.mp u.property)
  rw [population_avg (fun w => (residual (K+2) i w : ℝ))]
  refine record_screen (sorted K t) (greedyList_pos _ _ _) (K+1) hn hi hu.le
    (fun _ _ z => (z:ℝ)) (by intros; positivity) (by positivity) ?_
  refine (high_value t hi hu).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (zero_floor t hk hi hu.le) (by positivity : 0 ≤ exp 2 * (K/i:ℝ))))
  rw [mul_comm (exp 2),mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one]

theorem middle_mean (hk : 2 ≤ K) (ht : t ≤ K+1) :
    (𝔼 u : Population K t, (SlotMatch.middle (K+2) u.val : ℝ)) ≤ 2 * exp 2 := by
  by_cases he : 2 ∣ K+2
  · simp [SlotMatch.middle,he]; positivity
  let j := (K+2)/2
  have hj : 0 < j := by unfold j; omega
  have hl : 2*j < K+2 := by unfold j; omega
  have e (u : Population K t) : SlotMatch.middle (K+2) u.val = residual (K+2) j u.val := by
    have h : early (K+2) (j+1) u.val = u.val := by
      apply List.filter_eq_self.mpr
      intro a _
      apply decide_eq_true
      unfold stage j
      omega
    rw [SlotMatch.middle,if_neg he,residual,h,show K+2-j=(K+2+1)/2 by unfold j; omega]
  simp only [e]
  apply (residual_mean ht hj hl).trans
  rw [mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (show K ≤ 2*j by unfold j; omega)

def labels (i : ℕ) (u : Population K t) :=
  flags (K+2) i (ports (K+2) i (K+4) (anchors i u)) (parts i u)
    (ports_length (spec i u))

theorem row_overlap (ht : t ≤ K+1) (hi : 0 < i) (hu : 2*(i+1) ≤ K+2) :
    (𝔼 u : Population K t, Flags.both (labels (i+1) u).a (labels (i+1) u).b) ≤
      exp 2 * (K/i:ℝ) := by
  have e (u : Population K t) :
      Flags.both (labels (i+1) u).a (labels (i+1) u).b =
        (residual (K+2) i u.val : ℝ) := both_rows hi hu u
  simp only [e]
  exact residual_mean ht hi (by omega)
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.middle_mean
#print axioms SlotMatch.Cut.row_overlap
