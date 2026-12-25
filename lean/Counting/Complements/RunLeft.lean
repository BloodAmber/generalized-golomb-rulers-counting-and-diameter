import Counting.Complements.RunSwap
import Counting.Complements.RunBinom
import Counting.Complements.RunHigh

namespace ComplementPairs.Stage
open Polynomial Finset
noncomputable section

def marked (R m : ℕ) (u v : ℝ) : DoublePoly :=
  C (1 + C u * X) * (crossPoly 1 1 v ^ R * crossPoly u 1 (u*v) ^ m)

lemma marked_coeff (R m n : ℕ) (u v : ℝ) :
    ((marked R m u v).coeff (m+1)).coeff n =
    weighted R (m+1) (fun r => slotCoeff u v (R-r) r r (m+1-r) n) := by
  unfold marked crossPoly weighted
  rw [coeff_C_mul,coeff_mul ( _ ^ R : DoublePoly),Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mul_sum,finset_sum_coeff]
  apply sum_congr rfl
  intro r hr
  rw [mem_range] at hr
  rw [binom_linear,binom_linear]
  cases r with
  | zero => simp [runs,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
  | succ k =>
    have hk : k ≤ m := by omega
    rw [show m+1-(k+1) = m-k by omega,show m-(m-k)=k by omega,Nat.choose_symm hk]
    simp only [map_one,one_mul,runs,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,
      Nat.cast_mul,slotCoeff,slotPoly,show m+1-(k+1)=m-k by omega]
    rw [← coeff_C_mul]
    simp only [map_mul,map_natCast,pow_succ]
    congr 1
    ring

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.marked_coeff
