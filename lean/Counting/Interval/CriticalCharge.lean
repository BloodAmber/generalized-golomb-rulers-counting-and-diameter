import Counting.Interval.CriticalShort

noncomputable section
namespace RulerInterval.Critical
open Finset Real Filter Layers.Scale Deletion MarkTilt Soft
open scoped Topology
variable {f : ℕ → ℕ} {r s c a t β : ℝ} {K n x : ℕ}

def charge (a t : ℝ) (x : ℕ) := (x:ℝ)*smooth a t x + exp (-(a*x))/a

lemma major (ha : 0 < a) (t : ℝ) (n x : ℕ) :
    (x:ℝ)*fee a t n x ≤ charge a t x := by
  by_cases h : x ∈ Icc 1 (2*n)
  · exact surcharge_id ha h
  rw [fee,if_neg h,mul_zero]
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg
    (by linarith [show 0 ≤ (x:ℝ)*exp (t-4*a*x) by positivity]))) (by positivity)

lemma charges (ha : 0 < a) (t : ℝ) (m n : ℕ) :
    (∑ x ∈ Icc (m+1) n, charge a t x) ≤
      (∑ x ∈ Icc (m+1) n, (x:ℝ)*smooth a t x) + 1/a^2 := by
  unfold charge
  rw [sum_add_distrib,← sum_div]
  apply add_le_add_left
  have h := forward_series ha m n
  have ht := exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ a*m by positivity))
  apply (div_le_div_of_nonneg_right (h.trans (div_le_div_of_nonneg_right ht ha.le)) ha.le).trans
  exact le_of_eq (by field_simp; ring)

def bulk (β : ℝ) (K : ℕ) :=
  β*K*((K:ℝ)*(K+1)/2) - (K:ℝ)*(K-1)/4 - β*(K:ℝ)*(K+1)*(2*K+1)/6

lemma bulk_bound (hp : 0 < (K:ℝ)) (ha : 0 < a) (hb : β = 4*a)
    (he : β*K = log K + t) :
    (∑ x ∈ Icc 1 K, charge a t x) ≤ bulk β K + K + K*(halfBasel/β) + 1/a^2 := by
  apply (charges ha t 0 K).trans
  have hβ : 0 < β := by linarith
  have h2 := sum_le_sum (s:=Icc 1 K) (fun x hx => below hp hb he hx)
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,linear_sum,square_sum,
      ← mul_sum] at h2
  have h5 := mul_le_mul_of_nonneg_left (below_sum hβ K) hp.le
  simp only [zero_add]
  unfold bulk
  linarith only [h2,h5,weighted_log K,congrArg (fun z : ℝ => z*((K:ℝ)*(K+1)/2)) he]

lemma far_bound (hp : 0 < (K:ℝ)) (ha : 0 < a) (hb : β = 4*a)
    (he : β*K = log K + t) (hv : 0 < β-3/K) (n : ℕ) :
    (∑ x ∈ Icc (K+1) n, charge a t x) ≤ K*(halfBasel/(β-3/K)) + 1/a^2 := by
  apply (charges ha t K n).trans
  have h3 := sum_le_sum (s:=Icc (K+1) n) (fun x hx =>
    above hp hb he hv (show K ≤ x by have := (mem_Icc.mp hx).1; omega))
  rw [← mul_sum] at h3
  exact add_le_add_right (h3.trans (mul_le_mul_of_nonneg_left (above_sum hv K n) hp.le)) _

end RulerInterval.Critical
#print axioms RulerInterval.Critical.bulk_bound
