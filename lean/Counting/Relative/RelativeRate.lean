import Counting.Relative.DistanceCut

noncomputable section
namespace RulerInterval.Relative
open Finset Real RulerGrid Greedy
variable {K : ℝ} {n D : ℕ}

def cutoff (K : ℝ) := ⌈2*K^2/log K⌉₊

lemma cutoff_ge (hk : 100000 ≤ K) : K ≤ (cutoff K:ℝ) := by
  have hl := log_pos (show 1 < K by linarith)
  apply le_trans _ (Nat.le_ceil _)
  rw [le_div_iff₀ hl]
  nlinarith [log_le_sub_one_of_pos (show 0 < K by linarith)]

lemma small_log (hk : 100000 ≤ K) : log K ≤ K/100 := by
  have h : 0 < K := by linarith
  have ht := log_le_sub_one_of_pos (sqrt_pos.mpr h)
  rw [log_sqrt h.le] at ht
  nlinarith [sq_sqrt h.le,sq_nonneg (sqrt K - 200)]

lemma tail_price (hk : 100000 ≤ K) (hn : (n:ℝ) ≤ K^3/2)
    (hd : cutoff K ≤ D) :
    ((rejected n D (K^2/2+4*K)).card:ℝ) ≤
      exp (K^2/2*(log K-1) - K^2/4) := by
  have hk0 : 0 < K := by linarith
  have hl := log_pos (show 1 < K by linarith)
  have hp : 2*K^2 ≤ D*log K :=
    (div_le_iff₀ hl).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hd))
  have hn' : (n:ℝ)/K ≤ K^2/2 := by
    rw [div_le_iff₀ hk0]
    linarith
  have ht : (n:ℝ) ≤ exp (3*log K) := by
    rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,exp_nat_mul,exp_log hk0]
    linarith [show 0 ≤ K^3 by positivity]
  apply (rejected_bound (show 1 ≤ K by linarith) n D _).trans
  apply (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  have hs := small_log hk
  linarith [mul_le_mul_of_nonneg_left hs hk0.le,
    mul_le_mul_of_nonneg_left hk hk0.le]

theorem relative_bound (hk : 100000 ≤ K) (hn : (n:ℝ) ≤ K^3/2) (hd : cutoff K ≤ D)
    {a b : ℕ} (hab : a ≤ b)
    (ht : b ≤ a + (rejected n D (K^2/2+4*K)).card)
    (ha : 0 < a) (hl : K^2/2*(log K-1) ≤ log a) :
    1 ≤ (b:ℝ)/a ∧ (b:ℝ)/a ≤ 1+exp (-(K^2/4)) := by
  have ha0 : 0 < (a:ℝ) := by positivity
  refine ⟨(one_le_div ha0).mpr (Nat.cast_le.mpr hab),?_⟩
  rw [div_le_iff₀ ha0,add_mul,one_mul,mul_comm (exp _)]
  apply (Nat.cast_le.mpr ht).trans
  rw [Nat.cast_add]
  apply add_le_add_left
  apply (tail_price hk hn hd).trans
  rw [sub_eq_add_neg,exp_add]
  exact mul_le_mul_of_nonneg_right ((le_log_iff_exp_le ha0).mp hl) (exp_pos _).le

end RulerInterval.Relative
#print axioms RulerInterval.Relative.relative_bound
