import Counting.Interval.SoftCurve

noncomputable section
namespace RulerInterval.Soft
open Finset Real
variable {a : ℝ} {n x y : ℕ}

variable {K : ℕ} {β : ℝ}

lemma below (hk : 0 < (K:ℝ)) (hb : β = 4*a) (he : β*K = log K)
    (hx : x ∈ Icc 1 K) :
    (x:ℝ)*potential a x ≤ x*log x - β*(x:ℝ)^2 + K*curve β (K-x) := by
  have hp : 0 < (x:ℝ) := by exact_mod_cast (mem_Icc.mp hx).1
  have ht := perspective hp (Nat.cast_le.mpr (mem_Icc.mp hx).2) (exp_pos (β*x))
  have hu : exp (-(β*((K-x:ℕ):ℝ))) = exp (β*x)/K := by
    rw [Nat.cast_sub (mem_Icc.mp hx).2,mul_sub,neg_sub,he,exp_sub,exp_log hk]
  have hv : 1+x*exp (-(β*x)) = (x:ℝ)*exp (-(β*x))*(1+exp (β*x)/x) := by
    rw [exp_neg]
    field_simp
    ring
  unfold curve potential
  rw [← hb,hu,hv,log_mul (by positivity) (by positivity),log_mul hp.ne' (by positivity),log_exp]
  linarith

lemma above (hk : 0 < (K:ℝ)) (hb : β = 4*a) (he : β*K = log K)
    (hv : 0 < β-3/K) (hx : K ≤ x) :
    (x:ℝ)*potential a x ≤ K*curve (β-3/K) (x-K) := by
  let s := ((x:ℝ)-K)/K
  let z := exp (-((β-1/K)*(x-K)))
  have hd : 0 ≤ (x:ℝ)-K := sub_nonneg.mpr (Nat.cast_le.mpr hx)
  have hs : 0 ≤ s := div_nonneg hd hk.le
  have hz : 0 < z := exp_pos _
  have hu : z ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (by have ht := div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 3) hk.le; linarith : 0 ≤ β-1/K) hd))
  have heq : (K:ℝ)*(1+s) = x := by unfold s; rw [mul_add,mul_div_cancel₀ _ hk.ne']; ring
  have h1 : (x:ℝ)*exp (-(β*x)) ≤ z := by
    have h2 : (x:ℝ) ≤ K*exp s := by linarith [mul_le_mul_of_nonneg_left (add_one_le_exp s) hk.le]
    apply (mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans
    rw [mul_assoc,← exp_add]
    conv_lhs => lhs; rw [← exp_log hk,← he]
    rw [← exp_add]
    unfold s z
    exact le_of_eq (by congr 1; ring)
  have h3 : curve (β-3/K) (x-K) = log (1+z*exp (2*s)) := by
    unfold curve z s
    rw [Nat.cast_sub hx,← exp_add]
    congr 3
    ring
  rw [h3,potential,← hb]
  apply (mul_le_mul_of_nonneg_left (log_le_log (by positivity)
    (add_le_add_left h1 1)) (Nat.cast_nonneg (α:=ℝ) x)).trans
  have ht := mul_le_mul_of_nonneg_left (lift_log hs hz hu) hk.le
  rwa [← mul_assoc,heq] at ht

lemma curve_nn (a : ℝ) (i : ℕ) : 0 ≤ curve a i :=
  log_nonneg (by linarith [exp_pos (-(a*i))])

lemma below_sum (ha : 0 < a) (K : ℕ) :
    (∑ i ∈ Icc 1 K, curve a (K-i)) ≤ 1+halfBasel/a := by
  have he : (∑ i ∈ Icc 1 K, curve a (K-i)) = ∑ i ∈ range K, curve a i := by
    refine sum_bij (fun i _ => K-i) ?_ ?_ ?_ (by intros; rfl)
    · simp only [mem_Icc,mem_range]; intros; omega
    · simp only [mem_Icc]; intros; omega
    · intro j hj
      rw [mem_range] at hj
      exact ⟨K-j,mem_Icc.mpr ⟨by omega,by omega⟩,by dsimp; omega⟩
  rw [he]
  have hs : range K ⊆ insert 0 (Icc 1 K) := by
    intro i hi
    simp only [mem_range,mem_insert,mem_Icc] at *
    omega
  apply (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => curve_nn a i)).trans
  rw [sum_insert (by simp)]
  refine add_le_add ?_ (curve_sum ha K)
  norm_num [curve]; linarith [ log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma above_sum (ha : 0 < a) (K n : ℕ) :
    (∑ i ∈ Icc (K+1) n, curve a (i-K)) ≤ halfBasel/a := by
  apply le_trans _ (curve_sum ha (n-K))
  apply le_of_eq
  refine sum_bij (fun i _ => i-K) ?_ ?_ ?_ (by intros; rfl)
  · simp only [mem_Icc]; intros; omega
  · simp only [mem_Icc]; intros; omega
  · intro j hj
    rw [mem_Icc] at hj
    exact ⟨j+K,mem_Icc.mpr ⟨by omega,by omega⟩,by dsimp; omega⟩

end RulerInterval.Soft
#print axioms RulerInterval.Soft.below
#print axioms RulerInterval.Soft.above
