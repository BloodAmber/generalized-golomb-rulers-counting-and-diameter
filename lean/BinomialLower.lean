import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Binomial Lower Bound

Lower bound for a binomial probability mass term `(N.choose r) * q^r * (1 - q)^(N - r)`
in terms of `exp (r * log s - 2 * q * N)` when `0 ≤ q ≤ 1/2`, `0 < s ≤ 1`, `r ≤ N`, and
`s * r ≤ q * N`.
-/

namespace Sharpness

open Real

private lemma pow_le_choose_mul_pow : ∀ (r N : ℕ), r ≤ N → N ^ r ≤ N.choose r * r ^ r
  | 0, _, _ => by simp
  | r + 1, 0, hr => by omega
  | r + 1, M + 1, hr => by
    have hM : r ≤ M := by omega
    have ih : M ^ r ≤ M.choose r * r ^ r := pow_le_choose_mul_pow r M hM
    have hchoose : (M + 1) * M.choose r = (M + 1).choose (r + 1) * (r + 1) := by
      simpa [Nat.succ_eq_add_one, mul_comm] using Nat.succ_mul_choose_eq M r
    have hrr_pos : 0 < r ^ r := by
      cases r with
      | zero => simp
      | succ k => exact Nat.pow_pos (Nat.succ_pos k)
    have hstep : (M + 1) ^ r ≤ M.choose r * (r + 1) ^ r := by
      apply Nat.le_of_mul_le_mul_right _ hrr_pos
      calc
        (M + 1) ^ r * r ^ r = ((M + 1) * r) ^ r := (Nat.mul_pow _ _ _).symm
        _ ≤ (M * (r + 1)) ^ r := Nat.pow_le_pow_left (by nlinarith) r
        _ = M ^ r * (r + 1) ^ r := Nat.mul_pow _ _ _
        _ ≤ (M.choose r * r ^ r) * (r + 1) ^ r := Nat.mul_le_mul_right _ ih
        _ = (M.choose r * (r + 1) ^ r) * r ^ r := by ring
    calc
      (M + 1) ^ (r + 1) = (M + 1) * (M + 1) ^ r := by rw [pow_succ, mul_comm]
      _ ≤ (M + 1) * (M.choose r * (r + 1) ^ r) := Nat.mul_le_mul_left _ hstep
      _ = ((M + 1) * M.choose r) * (r + 1) ^ r := by ring
      _ = ((M + 1).choose (r + 1) * (r + 1)) * (r + 1) ^ r := by rw [hchoose]
      _ = (M + 1).choose (r + 1) * (r + 1) ^ (r + 1) := by rw [pow_succ]; ring

private lemma neg_two_mul_le_log_one_sub {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) :
    -2 * q ≤ Real.log (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  have hlog : Real.log (1 - q)⁻¹ ≤ (1 - q)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1q)
  rw [Real.log_inv] at hlog
  have hbound : (1 - q)⁻¹ - 1 ≤ 2 * q := by
    have h1 : (1 - q)⁻¹ - 1 = q / (1 - q) := by
      field_simp [h1q.ne']
    rw [h1, div_le_iff₀ h1q]
    nlinarith
  linarith

theorem weighted_lower {N r : ℕ} {u q s : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hs : 0 < s) (hr : r ≤ N) (h : s * r ≤ u * N) :
    Real.exp (r * Real.log s - 2 * q * N) ≤ (N.choose r : ℝ) * u ^ r * (1 - q) ^ N := by
  have hsr_le : s ^ r ≤ (N.choose r : ℝ) * u ^ r := by
    have hnat : (N : ℝ) ^ r ≤ (N.choose r : ℝ) * (r : ℝ) ^ r := by
      exact_mod_cast pow_le_choose_mul_pow r N hr
    have hpow : (s * (r : ℝ)) ^ r ≤ (u * (N : ℝ)) ^ r :=
      pow_le_pow_left₀ (by positivity) h r
    rw [mul_pow, mul_pow] at hpow
    have hrr_pos : (0 : ℝ) < (r : ℝ) ^ r := by
      cases r with
      | zero => simp
      | succ k => positivity
    have hmul : s ^ r * (r : ℝ) ^ r ≤ ((N.choose r : ℝ) * u ^ r) * (r : ℝ) ^ r := by
      calc
        s ^ r * (r : ℝ) ^ r ≤ u ^ r * (N : ℝ) ^ r := hpow
        _ ≤ u ^ r * ((N.choose r : ℝ) * (r : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left hnat (pow_nonneg hu r)
        _ = ((N.choose r : ℝ) * u ^ r) * (r : ℝ) ^ r := by ring
    exact le_of_mul_le_mul_right hmul hrr_pos
  have hexp_le : Real.exp (-(2 * q * (N : ℝ))) ≤ (1 - q) ^ N := by
    have h1q : 0 < 1 - q := by linarith
    have hexp1 : Real.exp (-2 * q) ≤ 1 - q := by
      calc
        Real.exp (-2 * q) ≤ Real.exp (Real.log (1 - q)) :=
          Real.exp_le_exp.mpr (neg_two_mul_le_log_one_sub hq hq')
        _ = 1 - q := Real.exp_log h1q
    calc
      Real.exp (-(2 * q * (N : ℝ))) = Real.exp ((N : ℝ) * (-2 * q)) := by ring_nf
      _ = (Real.exp (-2 * q)) ^ N := Real.exp_nat_mul (-2 * q) N
      _ ≤ (1 - q) ^ N := pow_le_pow_left₀ (Real.exp_nonneg _) hexp1 N
  have hmain :
      Real.exp ((r : ℝ) * Real.log s - 2 * q * (N : ℝ)) =
        s ^ r * Real.exp (-(2 * q * (N : ℝ))) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log hs]
  rw [hmain]
  exact mul_le_mul hsr_le hexp_le (Real.exp_nonneg _) (by positivity)

theorem binomial_lower {N r : ℕ} {q s : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hs : 0 < s) (hs' : s ≤ 1) (hr : r ≤ N) (h : s * r ≤ q * N) :
    Real.exp (r * Real.log s - 2 * q * N) ≤ (N.choose r : ℝ) * q ^ r * (1 - q) ^ (N - r) := by
  have _ := hs'
  exact (weighted_lower hq hq hq' hs hr h).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le N r)) (by positivity))

end Sharpness

#print axioms Sharpness.binomial_lower

#print axioms Sharpness.weighted_lower
