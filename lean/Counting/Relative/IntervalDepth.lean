import Counting.Relative.IntervalTail
import Counting.Relative.TiltScale
import Counting.Interval.ReadyRate

noncomputable section
namespace RulerInterval.Relative
open Greedy Finset Real
open LMScale (base base_pow base_large)
variable {K n : ℕ}

def loss (K : ℕ) := (K:ℝ)^2/log K
def horizon (K : ℕ) := ⌈2400*loss K/log K⌉₊

lemma log_square (hk : 30 ≤ K) (hl : 12000000 ≤ log K) :
    log K ^ 2 ≤ (K:ℝ) := by
  have hx : 1 ≤ base K := by nlinarith [base_large K hl]
  exact (base_large K hl).trans ((le_self_pow₀ hx (by decide : (120:ℕ) ≠ 0)).trans_eq
    (base_pow K (by omega)))

lemma loss_bounds (hk : 30 ≤ K) (hl : 12000000 ≤ log K) :
    (K:ℝ)*log K ≤ loss K ∧ log K ≤ loss K ∧ loss K ≤ (K:ℝ)^2 := by
  have h : 0 < log K := by linarith
  have h1 : (30:ℝ) ≤ K := by exact_mod_cast hk
  have h2 : (K:ℝ)*log K ≤ loss K := by
    rw [loss,le_div_iff₀ h]
    linarith [mul_le_mul_of_nonneg_left (log_square hk hl) (Nat.cast_nonneg (α:=ℝ) K)]
  exact ⟨h2,by nlinarith,by rw [loss,div_le_iff₀ h]; nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (K:ℝ))]⟩

theorem horizon_bounds (hk : 30 ≤ K) (hl : 12000000 ≤ log K) :
    K ≤ horizon K ∧ 2400*loss K ≤ horizon K*log K ∧
    ((horizon K:ℝ)+1)*log K ≤ 2402*loss K ∧ (horizon K:ℝ)+1 ≤ (K:ℝ)^2 := by
  obtain ⟨h1,h2,h3⟩ := loss_bounds hk hl
  have hp : 0 < log K := by linarith
  have h0 : 0 < loss K := by linarith
  have h4 : 2400*loss K ≤ horizon K*log K := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h5 : (horizon K:ℝ) < 2400*loss K/log K+1 := Nat.ceil_lt_add_one (by positivity)
  have ht := (lt_div_iff₀ hp).mp (show (horizon K:ℝ)-1 < 2400*loss K/log K by linarith)
  refine ⟨Nat.cast_le.mp (le_of_mul_le_mul_right (by linarith) hp),h4,by linarith,?_⟩
  nlinarith [Nat.cast_nonneg (α:=ℝ) (horizon K)]

theorem horizon_budget (hk : 30 ≤ K) (hl : 12000000 ≤ log K) :
    (budget (horizon K):ℝ) ≤ exp (7206*loss K) := by
  let H := horizon K
  obtain ⟨_,_,hb,hu⟩ := horizon_bounds hk hl
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have ht := log_le_log (by positivity : 0 < (H:ℝ)+1) hu
  rw [log_pow] at ht
  norm_num at ht
  change (↑(2^(H+1)*(H+1)^(H+1) : ℕ) : ℝ) ≤ _
  push_cast
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_exp]
  push_cast
  have h2 : log 2 ≤ log (K:ℝ) := log_le_log (by norm_num) (by linarith)
  change ((H:ℝ)+1)*log K ≤ 2402*loss K at hb
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h2 ht)
    (by positivity : 0 ≤ (H:ℝ)+1)]

end RulerInterval.Relative
#print axioms RulerInterval.Relative.horizon_bounds
#print axioms RulerInterval.Relative.horizon_budget
