import Counting.Interval.MarkTiltSides

noncomputable section
namespace RulerInterval.MarkTilt
open Finset Real Soft
variable {a t : ℝ} {n x y K : ℕ}

open Greedy
variable {β : ℝ}

lemma estimate (hk : 4 ≤ (K:ℝ)) (hl : 4 ≤ log K)
    (hb : β = 4*a) (he : β*K = log K + t) (hu : 4 ≤ β*K) (ha : 0 < a)
    (hn : (n:ℝ) ≤ ((K:ℝ)+1)^3/3) :
    cost (4*a) (fee a t n) (2*n) n lmCap + 3*log ((n:ℝ)+1) ≤
      mainTerm 1 K + t*((K:ℝ)*(K+1)/2) + 20*K*log K + 2*β*(K:ℝ)^2 +
      K*(halfBasel/β) + K*(halfBasel/(β-3/K)) + 1/a^2 := by
  have hp : 0 < (K:ℝ) := by linarith
  have hβ : 0 < β := by linarith
  have hv : 0 < β-3/K := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
  have h1 := split_ranges (fun x => (x:ℝ)*smooth a t x)
    (fun x => mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by
      linarith [show 0 ≤ (x:ℝ)*exp (t-4*a*x) by positivity]))) (2*n) K
  have h2 := sum_le_sum (s:=Icc 1 K) (fun x hx => below hp hb he hx)
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,linear_sum,square_sum] at h2
  have h3 := sum_le_sum (s:=Icc (K+1) (2*n)) (fun x hx => above hp hb he hv (show K ≤ x by have := (mem_Icc.mp hx).1; omega))
  rw [← mul_sum] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left (above_sum hv K (2*n)) hp.le)
  have h5 := mul_le_mul_of_nonneg_left (below_sum hβ K) hp.le
  have h6 : (n:ℝ)+1 ≤ (K:ℝ)^4 := by
    nlinarith [mul_le_mul_of_nonneg_right hk (pow_nonneg hp.le 3),
      pow_le_pow_left₀ (by positivity : 0 ≤ (K:ℝ)+1)
        (show (K:ℝ)+1 ≤ 2*K by linarith) 3,one_le_pow₀ (show 1 ≤ (K:ℝ) by linarith) (n:=3)]
  have h7 := log_le_log (by positivity) h6
  rw [log_pow] at h7
  push_cast at h7
  have h8 : β*((n:ℝ) - K*((K:ℝ)+1)*(2*K+1)/6) ≤ 2*β*(K:ℝ)^2 := by
    have h : (n:ℝ) - K*((K:ℝ)+1)*(2*K+1)/6 ≤ 2*(K:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h hβ.le]
  have ht := cost_le ha t n
  unfold total at ht
  unfold mainTerm
  rw [← hb] at ht ⊢
  rw [← mul_sum] at h2
  linarith only [ht,h1,h2,h4,h5,h7,h8,weighted_log K,
    mul_le_mul_of_nonneg_left hl hp.le,mul_le_mul_of_nonneg_right hk
      (show 0 ≤ log K by linarith),hp]

end RulerInterval.MarkTilt
#print axioms RulerInterval.MarkTilt.estimate
