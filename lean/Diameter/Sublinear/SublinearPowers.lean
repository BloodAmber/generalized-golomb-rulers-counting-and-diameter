import Diameter.Sublinear.SublinearBound
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
namespace Sublinear
open Finset Real

lemma power_step {δ x : ℝ} (hd : 0 ≤ δ) (hu : δ < 1) (hx : 1 ≤ x) :
    (1-δ)/x^δ ≤ x^(1-δ) - (x-1)^(1-δ) := by
  have hp : 0 < x := by linarith
  have h := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ -1/x by rw [le_div_iff₀ hp]; linarith)
    (show 0 ≤ 1-δ by linarith) (by linarith)
  rw [show 1 + -1/x = (x-1)/x by field_simp; ring,
    div_rpow (by linarith) hp.le,div_le_iff₀ (by positivity)] at h
  rw [rpow_sub hp,rpow_one] at h ⊢
  have he : (1+(1-δ)*(-1/x))*(x/x^δ) = x/x^δ - (1-δ)/x^δ := by
    field_simp
    ring
  rw [he] at h
  linarith

lemma decreasing_sum {δ : ℝ} (hd : 0 ≤ δ) (hu : δ < 1) (K n : ℕ) :
    (1-δ)*(∑ i ∈ Icc 1 n, ((K:ℝ)/i)^δ) ≤ (K:ℝ)^δ*(n:ℝ)^(1-δ) := by
  induction n with
  | zero => simp [Real.zero_rpow (show 1-δ ≠ 0 by linarith)]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),mul_add,Nat.cast_succ,
      div_rpow (by positivity) (by positivity)]
    have h := power_step hd hu (show 1 ≤ (n:ℝ)+1 by simp)
    rw [add_sub_cancel_right] at h
    have he : (1-δ)*((K:ℝ)^δ/((n:ℝ)+1)^δ) =
        (K:ℝ)^δ*((1-δ)/((n:ℝ)+1)^δ) := by ring
    rw [he]
    linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (K:ℝ)^δ)]

def bump (K : ℕ) (δ : ℝ) (i : ℕ) :=
  if i ≤ K/2 then ((K:ℝ)/i)^δ - 1 else 0

lemma bump_sum {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1/2) {K : ℕ} (hk : 0 < K) :
    ∑ i ∈ Icc 1 K, bump K δ i ≤ 2*δ*K := by
  have h := decreasing_sum hd (by linarith) K K
  rw [← rpow_add (by positivity),add_sub_cancel, rpow_one] at h
  calc
    _ ≤ ∑ i ∈ Icc 1 K, (((K:ℝ)/i)^δ - 1) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hl,hr⟩ := mem_Icc.mp hi
      unfold bump
      split
      · exact le_rfl
      · exact sub_nonneg.mpr (one_le_rpow ((one_le_div (by positivity : 0 < (i:ℝ))).mpr
          (by exact_mod_cast hr)) hd)
    _ ≤ _ := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel]
      apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-δ)
      linarith [mul_nonneg (show 0 ≤ δ*(1-2*δ) by nlinarith) (Nat.cast_nonneg K : (0:ℝ) ≤ K)]

end Sublinear
#print axioms Sublinear.bump_sum
#print axioms Sublinear.decreasing_sum
