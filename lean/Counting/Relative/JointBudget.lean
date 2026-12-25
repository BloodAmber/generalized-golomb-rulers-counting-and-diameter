import Counting.Relative.JointTotal

namespace RulerInterval.Relative.Joint
open Finset Real
variable {K m : ℕ}

/-- Number of codes allowing K+1 remaining multiplicities, a zero-padded
window of length 2K, and one counter per tracked distance. -/
def codes (K m : ℕ) (D : Finset ℕ) :=
  (K+2)^(K+1) * (K+3)^(2*K) * (m+1)^(tracked K D).card

def budget (K m : ℕ) :=
  ∑ j ∈ range K, ∑ D ∈ (far K m).powersetCard j, codes K m D

theorem budget_bound (hm : m ≤ K^2) :
    budget K m ≤ ((K+3)^2)^(69*K+2) := by
  let A := (K+3)^2
  have ha : 1 ≤ A := by unfold A; exact one_le_pow₀ (by omega)
  have hb : K+3 ≤ A := by unfold A; nlinarith
  have hc : m+1 ≤ A := by unfold A; nlinarith
  have hF : (far K m).card ≤ A := by unfold far; rw [Nat.card_Icc]; omega
  unfold budget
  trans ∑ _j ∈ range K, A^K * A^(68*K+1)
  · refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    trans ∑ _D ∈ (far K m).powersetCard j, A^(68*K+1)
    · refine sum_le_sum fun D hd => ?_
      have hh := counters K D ((mem_powersetCard.mp hd).2.trans_lt hj')
      rw [show 68*K+1 = (K+1+2*K)+65*K by omega,pow_add,pow_add]
      unfold codes
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left hb _)) ((Nat.pow_le_pow_left hc _).trans
        (Nat.pow_le_pow_right ha hh))
    rw [sum_const,smul_eq_mul,card_powersetCard]
    exact Nat.mul_le_mul_right _ ((Nat.choose_le_pow _ _).trans
      ((Nat.pow_le_pow_left hF _).trans (Nat.pow_le_pow_right ha hj'.le)))
  rw [sum_const,card_range,smul_eq_mul,← pow_add]
  change _ ≤ A^_
  rw [show 69*K+2 = K+(68*K+1)+1 by omega,pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem budget_exp (hk : 1 ≤ K) (hm : m ≤ K^2) :
    (budget K m:ℝ) ≤ exp (142*K*log (K+3)) := by
  apply (Nat.cast_le (α:=ℝ) |>.mpr (budget_bound hm)).trans
  push_cast
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,log_pow,log_pow]
  push_cast
  have hl := log_nonneg (show 1 ≤ (K:ℝ)+3 by linarith [Nat.cast_nonneg (α:=ℝ) K])
  nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (K:ℝ) by exact_mod_cast hk) hl]

end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.budget_exp
