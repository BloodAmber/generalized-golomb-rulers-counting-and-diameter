import Counting.Relative.DistanceWeight
import Diameter.Construction.CellStack

noncomputable section
namespace RulerInterval.Relative
open Finset Real RulerGrid
variable {n d : ℕ} {M K : ℝ}

def excess (n d : ℕ) (M : ℝ) :=
  (range n).powerset.filter fun A => (A.card:ℝ) ≤ M ∧ d ≤ pairs A d

theorem distance_tail (hd : 0 < d) (hk : 1 ≤ K) (n : ℕ) (M : ℝ) :
    ((excess n d M).card:ℝ) ≤ exp (n/K + M + (M-d)*log K) := by
  have hk0 : 0 < K := by linarith
  let b := ((d:ℝ)-M)*log K-M
  have hb : ((excess n d M).card:ℝ) * exp b ≤ exp (n/K) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (weight_sum hd hk0 n)
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun A _ _ => (exp_pos _).le))
    intro A ha
    obtain ⟨ha1,ha2⟩ := (mem_filter.mp ha).2
    apply exp_le_exp.mpr
    exact sub_le_sub (mul_le_mul_of_nonneg_right
      (sub_le_sub (Nat.cast_le.mpr ha2) ha1) (log_nonneg hk)) ((charge_le _ _ _).trans ha1)
  rw [show (n:ℝ)/K + M + (M-d)*log K = n/K - b by unfold b; ring,
    exp_sub,le_div_iff₀ (exp_pos _)]
  exact hb

def rejected (n D : ℕ) (M : ℝ) :=
  (Ioc D n).biUnion fun d => excess n d M

theorem rejected_bound (hk : 1 ≤ K) (n D : ℕ) (M : ℝ) :
    ((rejected n D M).card:ℝ) ≤ n * exp (n/K + M + (M-D)*log K) := by
  unfold rejected
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  let q := exp ((n:ℝ)/K + M + (M-D)*log K)
  apply le_trans (b:=∑ _d ∈ Ioc D n, q)
  · refine sum_le_sum fun d hd => ?_
    have h := (mem_Ioc.mp hd).1
    apply (distance_tail (Nat.zero_lt_of_lt h) hk n M).trans
    exact exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (Nat.cast_le.mpr h.le) M) (log_nonneg hk)) _)
  · rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (exp_pos _).le

end RulerInterval.Relative
#print axioms RulerInterval.Relative.rejected_bound
