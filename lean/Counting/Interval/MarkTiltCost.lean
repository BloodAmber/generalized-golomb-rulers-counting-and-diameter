import Counting.Interval.MarkTiltFamily
import Counting.Interval.SoftBasel

noncomputable section
namespace RulerInterval.MarkTilt
open Finset Real Soft
variable {a t : ℝ} {n x y K : ℕ}

open Greedy

def smooth (a t : ℝ) (x : ℕ) := log (1+(x:ℝ)*exp (t-4*a*x))

lemma surcharge_id (ha : 0 < a) (hx : x ∈ Icc 1 (2*n)) :
    (x:ℝ)*fee a t n x ≤ (x:ℝ)*smooth a t x + exp (-(a*x))/a := by
  let z := exp (t-4*a*x)
  let d := exp (-(a*x))/a
  have hz : 0 < z := exp_pos _
  have hd : 0 < d := by unfold d; positivity
  have he : 1+scaled a t x = 1+(x+d)*z := by
    unfold scaled odds H z d
    rw [sub_eq_add_neg,exp_add]
    ring
  rw [fee,if_pos hx,he]
  change (x:ℝ)*log (1+(x+d)*z) ≤ x*log (1+x*z)+d
  have ht := log_le_sub_one_of_pos (by positivity : 0 < (1+(x+d)*z)/(1+x*z))
  rw [log_div (by positivity) (by positivity)] at ht
  have hu := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) x)
  have hb : (x:ℝ)*((1+(x+d)*z)/(1+x*z)-1) ≤ d := by
    rw [mul_sub,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    linarith
  linarith

lemma surcharge (ha : 0 < a) (hx : x ∈ Icc 1 (2*n)) :
    (lmCap x:ℝ)*fee a t n x ≤ (x:ℝ)*smooth a t x + exp (-(a*x))/a := by
  have hcap : (lmCap x:ℝ) ≤ x := Nat.cast_le.mpr (Nat.sub_le x 1)
  apply (mul_le_mul_of_nonneg_right hcap (nn ha t n x)).trans
  exact surcharge_id ha hx

def total (a t : ℝ) (n : ℕ) :=
  4*a*n + ∑ x ∈ Icc 1 (2*n), (x:ℝ)*smooth a t x

theorem cost_le (ha : 0 < a) (t : ℝ) (n : ℕ) :
    cost (4*a) (fee a t n) (2*n) n lmCap ≤ total a t n + 1/a^2 := by
  let C := cost (4*a) (fee a t n) (2*n) n lmCap
  have h1 := sum_le_sum (s:=Icc 1 (2*n)) (fun _ hx => surcharge (t:=t) ha hx)
  rw [sum_add_distrib,← sum_div] at h1
  have h2 := forward_series ha 0 (2*n)
  simp only [Nat.cast_zero,mul_zero,neg_zero,exp_zero] at h2
  have h3 : C ≤ total a t n + 1/a^2 := by
    have h4 := div_le_div_of_nonneg_right h2 ha.le
    have hh : 1/a/a = 1/a^2 := by field_simp; ring
    rw [hh] at h4
    unfold C cost total
    linarith
  exact h3

end RulerInterval.MarkTilt
#print axioms RulerInterval.MarkTilt.cost_le
