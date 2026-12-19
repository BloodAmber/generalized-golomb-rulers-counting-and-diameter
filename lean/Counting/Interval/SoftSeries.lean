import Counting.Interval.SoftUpper
import Counting.Interval.IntervalEstimate
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace RulerInterval.Soft
open Finset Real
variable {a : ℝ} {n x y : ℕ}

lemma geometric_pair {z : ℝ} (hz : 0 < z) (hu : z ≤ 1) (n : ℕ) :
    (1-z^2)*(∑ i ∈ Icc 1 n, (z^i - (z^i)^2)) ≤ z := by
  have he (m : ℕ) : (1-z^2)*(∑ i ∈ Icc 1 m, (z^i - (z^i)^2)) =
      z - z^(m+1)*(1+z-z^(m+1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_Icc_succ_top (by omega),mul_add,ih,pow_succ z (m+1)]
      ring
  rw [he]
  exact sub_le_self _ (mul_nonneg (by positivity) (by linarith [show z^(n+1) ≤ 1 from pow_le_one₀ hz.le hu]))

lemma pair_sum (ha : 0 < a) (n : ℕ) :
    (∑ i ∈ Icc 1 n, (exp (-a)^i - (exp (-a)^i)^2)) ≤ 1/(2*a) := by
  have hu := exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)
  have hh := self_le_sinh_iff.mpr ha.le
  rw [sinh_eq] at hh
  have hb : 2*a*exp (-a) ≤ 1-exp (-a)^2 := by
    have h := mul_le_mul_of_nonneg_right hh (exp_pos (-a)).le
    have he : exp a * exp (-a) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    linarith
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (exp_pos (-a))
  have hp : 0 ≤ ∑ i ∈ Icc 1 n, (exp (-a)^i - (exp (-a)^i)^2) := by
    refine sum_nonneg fun i _ => sub_nonneg.mpr ?_
    rw [pow_two]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (exp_pos _).le hu)
  linarith [mul_le_mul_of_nonneg_right hb hp,geometric_pair (exp_pos _) hu n]

lemma expansion {z : ℝ} (hz : 0 < z) (hu : z < 1) :
    HasSum (fun j : ℕ => (z^(j+1) - (z^(j+1))^2)/((j:ℝ)+1)) (log (1+z)) := by
  have h1 := hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_pos hz] : |z| < 1)
  have h2 := hasSum_pow_div_log_of_abs_lt_one
    (by rw [abs_of_pos (by positivity : 0 < z^2)]; nlinarith : |z^2| < 1)
  have he : -log (1-z) - -log (1-z^2) = log (1+z) := by
    rw [show 1-z^2 = (1-z)*(1+z) by ring,log_mul (by linarith) (by positivity)]
    ring
  rw [← he]
  convert h1.sub h2 using 1
  funext j
  rw [sub_div,← pow_mul,← pow_mul,Nat.mul_comm]

end RulerInterval.Soft
#print axioms RulerInterval.Soft.expansion
#print axioms RulerInterval.Soft.pair_sum
