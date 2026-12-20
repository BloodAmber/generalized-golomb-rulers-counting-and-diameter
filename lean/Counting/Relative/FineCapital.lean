import Counting.Relative.FineRow

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real LMTransfer
open LMScale (base base_large base_pow)
variable {K n H m S : ℕ}

local notation "β" => 4*temp K
def stake (K : ℕ) (d : ℕ) (l : List ℕ) :=
  mass (4*temp K) (W K) (Y K) (2*(6*K)) l *
    exp (((segSums l.reverse).count d:ℝ)*(log K/6) - toll K*l.length)

lemma stake_nn (hk : 30 ≤ K) (d : ℕ) (l : List ℕ) : 0 ≤ stake K d l :=
  mul_nonneg (mass_nn (fun i => (zero_lt_one.trans_le (MarkTilt.height_one (positive hk) (6*K) i)).le) _ _ _ _) (exp_pos _).le

lemma stake_step (hk : 30 ≤ K) (hl : 12000000 ≤ log K)
    (hn : (n:ℝ) ≤ (K:ℝ)^4) {l : List ℕ} (hp : ∀ x ∈ l.reverse, 0 < x)
    (hv : legalTo K l.reverse) (d : ℕ) :
    ∑ x ∈ Icc 1 n, stake K d (l++[x]) ≤ stake K d l := by
  let y := l.reverse.head?.getD (2*(6*K))
  let a := -(β*l.sum + RulerInterval.charge (W K) l.reverse) +
    ((segSums l.reverse).count d:ℝ)*(log K/6) - toll K*l.length - toll K
  have hr := mul_le_mul_of_nonneg_right (interval_row hk hl hn hp hv y d) (exp_pos a).le
  rw [sum_mul] at hr
  apply le_trans _ (hr.trans (le_of_eq ?_))
  · apply sum_le_sum
    intro x hx
    have hc := RulerInterval.charge_step (MarkTilt.nn (positive hk) 0 (6*K)) (K:=2*(6*K)) (fun i hi => if_neg hi) (mem_Icc.mp hx).1 l.reverse
    simp only [stake,mass,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.sum_append,List.sum_singleton,Nat.cast_add,List.head?_cons,Option.getD_some,
      List.length_append,List.length_singleton,Nat.cast_one,segSums,List.count_append,entry,mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (zero_lt_one.trans_le (MarkTilt.height_one (positive hk) (6*K) x)).le
    apply exp_le_exp.mpr
    unfold a y W
    linarith
  · simp only [stake,mass,mul_assoc,← exp_add]
    unfold a y
    congr 2
    ring

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.stake_step
