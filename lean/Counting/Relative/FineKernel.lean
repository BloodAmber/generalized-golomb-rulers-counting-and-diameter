import Counting.Relative.IntervalTail
import Counting.Interval.MarkTiltTree

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real LMTransfer
open LMScale (base base_large base_pow)
variable {K n H m S : ℕ}

def temp (K : ℕ) := log K/K/4
def Y (K : ℕ) := Soft.height (temp K) (6*K)
def W (K : ℕ) := MarkTilt.fee (temp K) 0 (6*K)
def entry (K y x : ℕ) := Y K x * exp (0-(4*temp K*x+W K x+W K (x+y)))

lemma positive (hk : 30 ≤ K) : 0 < temp K := by
  have h : 1 < (K:ℝ) := by exact_mod_cast (show 1 < K by omega)
  unfold temp
  have := log_pos h
  positivity

lemma small (hk : 30 ≤ K) (y : ℕ) {x : ℕ} (hx : x ∈ Icc 1 (6*K)) :
    entry K y x ≤ 1 := by
  unfold entry W Y
  rw [sub_add_eq_sub_sub,sub_eq_add_neg (0-_),exp_add,← mul_assoc,
    MarkTilt.first (positive hk) 0 hx]
  exact (mul_le_of_le_one_right (MarkTilt.bounds (positive hk) 0 x).1
    (exp_le_one_iff.mpr (neg_nonpos.mpr (MarkTilt.nn (positive hk) 0 _ _)))).trans
    (MarkTilt.bounds (positive hk) 0 x).2

lemma remote (hk : 30 ≤ K) (hn : (n:ℝ) ≤ (K:ℝ)^4) (y : ℕ) :
    ∑ x ∈ Icc (6*K+1) n, entry K y x ≤ 1 := by
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < (K:ℝ) := by linarith
  have ha := positive hk
  have he : 4*temp K*K = log K := by unfold temp; field_simp; ring
  apply le_trans (b:=∑ _x ∈ Icc (6*K+1) n, (7*K:ℝ)*exp (-(6*log K)))
  · apply sum_le_sum
    intro x hx
    have hx' := (mem_Icc.mp hx).1
    rw [entry,Y,Soft.height,if_neg (by simp only [mem_Icc]; omega)]
    apply mul_le_mul _ _ (exp_pos _).le (by positivity)
    · push_cast; linarith
    apply exp_le_exp.mpr
    unfold W
    linarith [mul_le_mul_of_nonneg_left (show 6*(K:ℝ) ≤ x by exact_mod_cast (show 6*K ≤ x by omega))
      ha.le,MarkTilt.nn ha 0 (6*K) x,MarkTilt.nn ha 0 (6*K) (x+y)]
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,exp_neg,show (6:ℝ) = ↑(6:ℕ) by norm_num,
    exp_nat_mul,exp_log hp,← mul_assoc,← div_eq_mul_inv,div_le_one (by positivity)]
  have hh : ((n+1-(6*K+1):ℕ):ℝ) ≤ (K:ℝ)^4 :=
    le_trans (Nat.cast_le.mpr (by omega : n+1-(6*K+1) ≤ n)) hn
  apply le_trans (mul_le_mul_of_nonneg_right hh (by positivity))
  nlinarith [mul_le_mul_of_nonneg_right hk' (pow_nonneg hp.le 5)]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.remote
