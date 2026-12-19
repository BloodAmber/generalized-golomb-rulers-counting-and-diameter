import Diameter.SublinearBounds.SublinearTriplePower

noncomputable section
namespace Sublinear.Settings
open Finset Real
variable (s : Settings) {y : ℕ}

lemma square_budget (hy : y ∈ Icc 1 s.K) :
    (1-2*s.δ)*(∑ i ∈ Icc 1 y, (s.D i)^2) ≤ (y:ℝ)*(s.D y)^2 := by
  have h := decreasing_sum (by linarith [s.lower] : 0 ≤ 2*s.δ)
    (by linarith [s.upperBound]) s.K y
  have he (i : ℕ) : (s.D i)^2 = ((s.K:ℝ)/i)^(2*s.δ) := by
    unfold D
    rw [← rpow_mul_natCast (by positivity)]
    norm_num [mul_comm]
  have hp : 0 < (y:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hy).1
  simp_rw [he]
  rw [rpow_sub hp,rpow_one] at h
  rw [div_rpow (by positivity) hp.le]
  convert h using 1
  ring

def penalty (y : ℕ) := (s.D y)^4/(1-2*s.δ)-1

lemma excess_budget (hy : y ∈ Icc 1 s.K) :
    ∑ i ∈ Icc 1 y, s.excess y i ≤ y*s.penalty y := by
  unfold excess penalty
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,
    Nat.add_sub_cancel,mul_sub,mul_one]
  refine sub_le_sub ?_ le_rfl
  rw [← mul_div_assoc,le_div_iff₀ (by linarith [s.upperBound])]
  linarith [mul_le_mul_of_nonneg_left (s.square_budget hy) (sq_nonneg (s.D y))]

lemma total_penalty :
    ∑ y ∈ Icc 1 s.K, s.penalty y ≤ 10*s.δ*s.K := by
  have hk : 0 < (s.K:ℝ) := Nat.cast_pos.mpr s.size
  have he (i : ℕ) : (s.D i)^4 = ((s.K:ℝ)/i)^(4*s.δ) := by
    unfold D
    rw [← rpow_mul_natCast (by positivity)]
    norm_num [mul_comm]
  have h := decreasing_sum (by linarith [s.lower] : 0 ≤ 4*s.δ)
    (by linarith [s.upperBound]) s.K s.K
  rw [← rpow_add hk,add_sub_cancel,rpow_one] at h
  have hl := s.lower
  have hh := s.upperBound
  have hm : 1 ≤ (1+10*s.δ)*(1-2*s.δ)*(1-4*s.δ) := by
    have h1 : 0 ≤ s.δ*(4-52*s.δ) := mul_nonneg hl (by linarith)
    linarith [mul_nonneg (sq_nonneg s.δ) hl]
  unfold penalty
  simp_rw [he]
  rw [sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel,
    sub_le_iff_le_add,div_le_iff₀ (by linarith)]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-4*s.δ)
  linarith [mul_le_mul_of_nonneg_right hm hk.le]

end Sublinear.Settings
#print axioms Sublinear.Settings.total_penalty
#print axioms Sublinear.Settings.excess_budget
