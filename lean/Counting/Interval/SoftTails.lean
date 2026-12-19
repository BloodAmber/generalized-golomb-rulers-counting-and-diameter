import Counting.Interval.SoftUpper
import Counting.Interval.IntervalEstimate

noncomputable section
namespace RulerInterval.Soft
open Finset Real
variable {a : ℝ} {n x y : ℕ}

variable {K : ℕ} {β : ℝ}

lemma low (hx : 1 ≤ x) (hb : β = 4*a) :
    (x:ℝ)*potential a x ≤ x*log x - β*(x:ℝ)^2 + exp (β*x) := by
  have hp : 0 < (x:ℝ) := by exact_mod_cast hx
  let t := (x:ℝ)*exp (-(β*x))
  have ht : 0 < t := by unfold t; positivity
  have hh := log_le_sub_one_of_pos (by positivity : 0 < (1+t)/t)
  rw [log_div (by positivity) ht.ne',add_div,div_self ht.ne'] at hh
  have he : log t = log x - β*x := by
    rw [show t = _ from (rfl : t = (x:ℝ)*exp (-(β*x))),log_mul hp.ne' (exp_pos _).ne',log_exp]
    ring
  have hd : (x:ℝ)*(1/t) = exp (β*x) := by unfold t; rw [exp_neg]; field_simp
  unfold potential
  rw [← hb]
  change (x:ℝ)*log (1+t) ≤ _
  rw [he] at hh
  linarith [mul_le_mul_of_nonneg_left hh hp.le]

lemma high (hk : 0 < (K:ℝ)) (hb : β = 4*a) (he : β*K = log K) (x : ℕ) :
    (x:ℝ)*potential a x ≤ (K:ℝ)*exp (-((β-2/K)*(x-K))) := by
  have h1 := log_le_sub_one_of_pos (by positivity : 0 < 1+(x:ℝ)*exp (-(β*x)))
  have h2 : (x:ℝ) ≤ K*exp (((x:ℝ)-K)/K) := by
    have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (((x:ℝ)-K)/K)) hk.le
    rw [mul_add,mul_div_cancel₀ _ hk.ne'] at hh
    linarith
  unfold potential
  rw [← hb]
  apply le_trans (b:=(x:ℝ)^2*exp (-(β*x)))
  · linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) x)]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) x) h2 2)
    (exp_pos _).le).trans
  rw [mul_pow,← exp_nat_mul,mul_assoc,← exp_add,pow_two,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  conv_lhs => lhs; rw [← exp_log hk,← he]
  rw [← exp_add]
  push_cast
  exact le_of_eq (by congr 1; ring)

lemma left_series (hb : 0 < β) (K : ℕ) :
    (∑ i ∈ Icc 1 K, exp (β*i)) ≤ exp (β*K)*(1+1/β) := by
  induction K with
  | zero => simp; positivity
  | succ K ih =>
    rw [show Icc 1 (K+1) = insert (K+1) (Icc 1 K) by
      ext i; simp only [mem_insert,mem_Icc]; omega,sum_insert (by simp)]
    push_cast
    rw [mul_add β,mul_one,exp_add]
    apply (add_le_add_left ih _).trans
    rw [show exp (β*K)*exp β + exp (β*K)*(1+1/β) =
      exp (β*K)*(exp β+(1+1/β)) by ring,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    field_simp
    apply div_le_div_of_nonneg_right _ hb.le
    linarith [add_one_le_exp β]

lemma right_series (hb : 0 < β) (K n : ℕ) :
    (∑ i ∈ Icc (K+1) n, exp (-(β*(i-K)))) ≤ 1/β := by
  simp_rw [mul_sub,neg_sub,sub_eq_add_neg,exp_add]
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (forward_series hb K n) (exp_pos _).le).trans
  rw [← mul_div_assoc,← exp_add,add_neg_cancel,exp_zero]

end RulerInterval.Soft
#print axioms RulerInterval.Soft.high
#print axioms RulerInterval.Soft.low
