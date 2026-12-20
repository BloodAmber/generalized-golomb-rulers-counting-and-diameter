import Counting.Interval.MarkTiltCost
import Counting.Interval.SoftSides

noncomputable section
namespace RulerInterval.MarkTilt
open Finset Real Soft
variable {a t : ℝ} {n x y K : ℕ}

variable {β : ℝ}

lemma below (hk : 0 < (K:ℝ)) (hb : β = 4*a) (he : β*K = log K + t)
    (hx : x ∈ Icc 1 K) :
    (x:ℝ)*smooth a t x ≤ x*log x + t*x - β*(x:ℝ)^2 + K*curve β (K-x) := by
  have hp : 0 < (x:ℝ) := by exact_mod_cast (mem_Icc.mp hx).1
  have ht := perspective hp (Nat.cast_le.mpr (mem_Icc.mp hx).2) (exp_pos (β*x-t))
  have hu : exp (-(β*((K-x:ℕ):ℝ))) = exp (β*x-t)/K := by
    rw [Nat.cast_sub (mem_Icc.mp hx).2,mul_sub,neg_sub,he,show β*x-(log K+t)=β*x-t-log K by ring,exp_sub,exp_log hk]
  have hv : 1+x*exp (t-β*x) = (x:ℝ)*exp (t-β*x)*(1+exp (β*x-t)/x) := by
    rw [show t-β*x = -(β*x-t) by ring,exp_neg]
    field_simp
    ring
  unfold curve smooth
  rw [← hb,hu,hv,log_mul (by positivity) (by positivity),log_mul hp.ne' (by positivity),log_exp]
  linarith

lemma above (hk : 0 < (K:ℝ)) (hb : β = 4*a) (he : β*K = log K + t)
    (hv : 0 < β-3/K) (hx : K ≤ x) :
    (x:ℝ)*smooth a t x ≤ K*curve (β-3/K) (x-K) := by
  let s := ((x:ℝ)-K)/K
  let z := exp (-((β-1/K)*(x-K)))
  have hd : 0 ≤ (x:ℝ)-K := sub_nonneg.mpr (Nat.cast_le.mpr hx)
  have hs : 0 ≤ s := div_nonneg hd hk.le
  have hz : 0 < z := exp_pos _
  have hu : z ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (by have ht := div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 3) hk.le; linarith : 0 ≤ β-1/K) hd))
  have heq : (K:ℝ)*(1+s) = x := by unfold s; rw [mul_add,mul_div_cancel₀ _ hk.ne']; ring
  have h1 : (x:ℝ)*exp (t-β*x) ≤ z := by
    have h2 : (x:ℝ) ≤ K*exp s := by linarith [mul_le_mul_of_nonneg_left (add_one_le_exp s) hk.le]
    apply (mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans
    rw [mul_assoc,← exp_add]
    conv_lhs => lhs; rw [← exp_log hk,show log K = β*K-t by linarith]
    rw [← exp_add]
    unfold s z
    exact le_of_eq (by congr 1; ring)
  have h3 : curve (β-3/K) (x-K) = log (1+z*exp (2*s)) := by
    unfold curve z s
    rw [Nat.cast_sub hx,← exp_add]
    congr 3
    ring
  rw [h3,smooth,← hb]
  apply (mul_le_mul_of_nonneg_left (log_le_log (by positivity)
    (add_le_add_left h1 1)) (Nat.cast_nonneg (α:=ℝ) x)).trans
  have ht := mul_le_mul_of_nonneg_left (lift_log hs hz hu) hk.le
  rwa [← mul_assoc,heq] at ht

end RulerInterval.MarkTilt
#print axioms RulerInterval.MarkTilt.below
#print axioms RulerInterval.MarkTilt.above
