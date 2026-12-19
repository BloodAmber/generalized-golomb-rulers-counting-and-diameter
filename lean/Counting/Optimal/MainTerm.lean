import Counting.Optimal.RowEntropy

noncomputable section
open Greedy Real RulerEntropy
namespace LMScale

def primitive (x : ℝ) := x^2/2*log x - x^2/4

lemma log_increment {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x*(log y-log x) ≤ y-x := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h hx.le
  have e : x*(y/x-1) = y-x := by field_simp
  rw [e] at hh
  exact hh

lemma step_bounds {x : ℝ} (hx : 1 ≤ x) :
    primitive (x+1)-primitive x ≤ (x+1)*log (x+3) ∧
    (x+1)*log (x+3) ≤ primitive (x+1)-primitive x+log (x+1)+3 := by
  have h0 : 0 < x := by linarith
  have h1 := mul_le_mul_of_nonneg_left (log_increment h0 (show 0 < x+1 by positivity)) h0.le
  have h2 := mul_le_mul_of_nonneg_left (log_increment (show 0 < x+1 by positivity) h0) h0.le
  have h3 := log_increment (show 0 < x+1 by positivity) (show 0 < x+3 by positivity)
  have h4 := mul_le_mul_of_nonneg_left (log_le_log (show 0 < x+1 by positivity)
    (show x+1 ≤ x+3 by linarith)) (show 0 ≤ x+1 by positivity)
  have h5 := log_nonneg (show 1 ≤ x+1 by linarith)
  unfold primitive
  constructor <;> linarith [log_increment h0 (show 0 < x+1 by positivity)]

lemma ref_bounds (K : ℕ) :
    primitive K ≤ refRows K ∧ refRows K ≤ primitive K + K*(log K+3) := by
  induction K with
  | zero => norm_num [primitive,refRows,greedyPrefix,lmCap,RulerEntropy.cost]
  | succ n ih =>
    rw [ref_step,Nat.cast_succ]
    by_cases hn : n = 0
    · subst n
      norm_num [primitive,refRows,greedyPrefix,lmCap,RulerEntropy.cost]
      constructor <;> linarith [log_nonneg (show (1:ℝ) ≤ 3 by norm_num),
        log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]
    have hx : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h := step_bounds hx
    have hh := mul_le_mul_of_nonneg_left (log_le_log (by linarith : 0 < (n:ℝ))
      (show (n:ℝ) ≤ n+1 by linarith)) (Nat.cast_nonneg n)
    constructor <;> linarith

#print axioms ref_bounds

def leading (m : ℕ) := (m:ℝ)/2*(log (2*m:ℝ)-1)

lemma lead_bounds {k y : ℝ} (hk : 3 ≤ k) (hy : k^2 ≤ y) (hy' : y ≤ k^2+3*k) :
    primitive k - k ≤ y/4*(log y-1) ∧
    y/4*(log y-1) ≤ primitive k + 2*k*(log k+1) := by
  have h0 : 0 < k := by linarith
  have h1 : 0 < k^2 := by positivity
  have h2 := log_le_log h1 hy
  have h3 := log_increment h1 (h1.trans_le hy)
  rw [log_pow] at h2 h3
  norm_num at h2 h3
  have h4 := log_nonneg (by linarith : 1 ≤ k)
  have h5 := mul_le_mul_of_nonneg_left h2 (h1.le.trans hy)
  have h6 := mul_le_mul_of_nonneg_right hy h4
  have h7 := mul_le_mul_of_nonneg_right hy' h4
  have h8 := mul_le_mul_of_nonneg_right (show y ≤ 2*k^2 by nlinarith) (sub_nonneg.mpr h2)
  unfold primitive
  constructor <;> linarith [mul_nonneg h0.le h4]

lemma denom_bounds {K t m : ℕ} (hk : 30 ≤ K) (ht : t ≤ K)
    (hm : m = K*(K+1)/2+t) :
    |log (denom K t) - leading m| ≤ 10*K*(log K+1) := by
  have hn : 2*m = K*(K+1)+2*t := by
    rw [hm, ← cap_lmCap_eq,Nat.mul_add,two_mul_cap_lmCap]
  have he : 2*(m:ℝ) = (K:ℝ)*(K+1)+2*t := by exact_mod_cast hn
  have hK : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hT : (t:ℝ) ≤ K := by exact_mod_cast ht
  have h0 : 0 < (K:ℝ) := by linarith
  have h := lead_bounds (by linarith : 3 ≤ (K:ℝ)) (show (K:ℝ)^2 ≤ 2*m by
    linarith [Nat.cast_nonneg (α:=ℝ) t]) (by linarith)
  have hl := log_nonneg (by linarith : 1 ≤ (K:ℝ))
  have hl1 := log_nonneg (by linarith : 1 ≤ (K:ℝ)+1)
  have hl3 := log_nonneg (by linarith : 1 ≤ (K:ℝ)+3)
  rw [ref_formula, leading,abs_le]
  constructor <;> linarith [ref_bounds K, mul_nonneg h0.le hl,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) hl3, mul_le_mul_of_nonneg_right hT hl3,
    log_increment h0 (show 0 < (K:ℝ)+3 by positivity),
    log_le_sub_one_of_pos (show 0 < (K:ℝ)+1 by positivity)]

#print axioms denom_bounds
end LMScale
