import Counting.Relative.TiltPrice
import Counting.Relative.StateBudget

noncomputable section
namespace RulerInterval.Relative
open Real
open LMScale (base base_pow base_large)

def depth (K : ℕ) := ⌈120*base K^222/log K⌉₊

lemma depth_bounds {K : ℕ} (hk : 30 ≤ K) (hl : 12000000 ≤ log K) :
    K+1 ≤ depth K ∧ 120*base K^222 ≤ depth K*log K ∧
    ((depth K:ℝ)+1)*log K ≤ 122*base K^222 ∧ (depth K:ℝ)+1 ≤ (K:ℝ)^2 := by
  have hp : 0 < log K := by linarith
  have hx : 1 ≤ base K := by nlinarith [base_large K hl]
  have h1 : log K ≤ base K := by nlinarith [base_large K hl]
  have h2 : (K:ℝ)*log K ≤ base K^222 := by
    nth_rw 1 [← base_pow K (by omega)]
    exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      (by rw [← pow_succ]; exact pow_le_pow_right₀ hx (by decide))
  have h3 : log K ≤ base K^222 := h1.trans (le_self_pow₀ hx (by decide))
  have h4 : base K^222 ≤ (K:ℝ)^2 := by
    rw [← base_pow K (by omega),← pow_mul]
    exact pow_le_pow_right₀ hx (by decide)
  have h5 : 120*base K^222 ≤ depth K*log K := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h6 : (depth K:ℝ) < 120*base K^222/log K+1 := Nat.ceil_lt_add_one (by positivity)
  have h7 := (lt_div_iff₀ hp).mp (show (depth K:ℝ)-1 < 120*base K^222/log K by linarith)
  have h8 : ((depth K:ℝ)+1)*log K ≤ 122*base K^222 := by linarith
  refine ⟨?_,h5,h8,?_⟩
  · have h : (K:ℝ)+1 ≤ depth K := le_of_mul_le_mul_right (by linarith) hp
    exact_mod_cast h
  · nlinarith [Nat.cast_nonneg (α:=ℝ) (depth K)]

lemma overhead {K m : ℕ} (hk : 30 ≤ K) (hl : 12000000 ≤ log K) (hm : m ≤ K^2) :
    log ((m:ℝ)+1)+2+(K+3:ℝ)*(2*exp (log K/2)) ≤ 10*base K^222 := by
  have hx : 1 ≤ base K := by nlinarith [base_large K hl]
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have he : exp (log K/2) = base K^60 := by
    unfold base
    rw [← exp_nat_mul]
    congr 1
    norm_num
    ring
  have hb : ((K:ℝ)+3)*(2*exp (log K/2)) ≤ 4*base K^222 := by
    rw [he]
    apply le_trans (b:=2*(K:ℝ)*(2*base K^60))
    · gcongr; linarith
    rw [← base_pow K (by omega)]
    linarith [pow_le_pow_right₀ hx (by decide : 180 ≤ 222)]
  have h1 : (m:ℝ) ≤ (K:ℝ)^2 := by exact_mod_cast hm
  have h2 := log_le_log (show 0 < (m:ℝ)+1 by positivity)
    (show (m:ℝ)+1 ≤ (K:ℝ)^3 by nlinarith [mul_le_mul_of_nonneg_left hk' (sq_nonneg (K:ℝ))])
  rw [log_pow] at h2
  norm_num at h2
  nlinarith [base_large K hl,le_self_pow₀ hx (by decide : (222:ℕ) ≠ 0)]

theorem depth_budget {K : ℕ} (hk : 30 ≤ K) (hl : 12000000 ≤ log K) :
    (budget (depth K):ℝ) ≤ exp (366*base K^222) := by
  let H := depth K
  obtain ⟨_,_,hb,hu⟩ := depth_bounds hk hl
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
  change ((H:ℝ)+1)*log K ≤ 122*base K^222 at hb
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h2 ht)
    (by positivity : 0 ≤ (H:ℝ)+1)]

end RulerInterval.Relative
#print axioms RulerInterval.Relative.depth_bounds
#print axioms RulerInterval.Relative.overhead
#print axioms RulerInterval.Relative.depth_budget
