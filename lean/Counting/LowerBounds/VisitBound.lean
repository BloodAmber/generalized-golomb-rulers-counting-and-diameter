import Probability.Markov.DegreeMix

namespace RulerInterval
open Finset RulerScaling
noncomputable section
variable {K L : ℕ}
local notation "D" => Icc L K
local notation "P" => transitionKernel (K+1) (stockR K L)
local notation "d" => degree K L

lemma kernel_nn (hl : 1 ≤ L) (hu : L ≤ K) {i : ℕ} (hi : i ∈ D) (j : ℕ) :
    0 ≤ P i j := by
  have r := regular hl hu
  have h := mem_Icc.mp (alphabet hl hi)
  exact transitionKernel_nonneg r.size r.nn r.pos r.strict h.1 h.2 j

lemma balance (hl : 1 ≤ L) (hu : L ≤ K) {i j : ℕ} (hi : i ∈ D) (hj : j ∈ D) :
    (d i:ℝ) * P i j = (d j:ℝ) * P j i := by
  rw [kernel_eq hl hu (alphabet hl hi) (alphabet hl hj),
    kernel_eq hl hu (alphabet hl hj) (alphabet hl hi), Nat.add_comm j i]
  simp only [hi,hj,true_and]
  split
  · rw [mul_one_div_cancel (positive_degree hl hu hi).ne',
        mul_one_div_cancel (positive_degree hl hu hj).ne']
  · simp

lemma defect (hl : 1 ≤ L) (hu : L ≤ K) {v : ℕ → ℝ} {U e : ℝ}
    (hv : ∀ i ∈ D, v i ≤ U)
    (he : ∀ i ∈ D, v i ≤ (∑ j ∈ D, P i j * v j) + e)
    {i : ℕ} (hi : i ∈ D) (hmax : v i = U) :
    (∑ j ∈ D, (d j:ℝ) * (U - v j)) ≤ (K:ℝ)^2 * (2*e) := by
  let w := fun j => U - v j
  have hw (x : ℕ) (hx : x ∈ D) : ∑ j ∈ D, P x j * w j ≤ w x + e := by
    simp only [w,mul_sub,sum_sub_distrib,← sum_mul,stochastic hl hu hx]
    linarith [he x hx]
  have hk : 0 < (K:ℝ) := by exact_mod_cast hl.trans hu
  rw [← div_le_iff₀' (by positivity : 0 < (K:ℝ)^2), Finset.sum_div]
  calc
    _ ≤ ∑ j ∈ D, (∑ y ∈ D, P i y * P y j) * w j := by
      refine sum_le_sum fun j hj => ?_
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (two_step hl hu hi hj) (sub_nonneg.mpr (hv j hj))
    _ = ∑ y ∈ D, P i y * (∑ j ∈ D, P y j * w j) := by
      simp only [sum_mul,mul_sum,mul_assoc]
      rw [sum_comm]
    _ ≤ ∑ y ∈ D, P i y * (w y + e) :=
      sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hw y hy) (kernel_nn hl hu hi y)
    _ ≤ _ := by
      simp only [mul_add,sum_add_distrib,← sum_mul,stochastic hl hu hi]
      have ht := hw i hi
      rw [show w i = 0 by simp [w,hmax]] at ht
      linarith

theorem visit_bound (hl : 1 ≤ L) (hu : L ≤ K) {N : ℕ → ℝ} {η c : ℝ}
    (heta : 0 ≤ η)
    (hstep : ∀ j ∈ D, N j ≤ (1+η)*(∑ i ∈ D, N i * P i j) + 2*η*d j)
    (hz : 2*η*(K:ℝ)^2 < ∑ j ∈ D, (d j:ℝ))
    (hbudget : (∑ j ∈ D, N j) + (2*c+4)*η*(K:ℝ)^2 ≤ c*(∑ j ∈ D, (d j:ℝ))) :
    ∀ j ∈ D, N j ≤ c*d j := by
  let v := fun j => N j / (d j:ℝ)
  obtain ⟨x,hx,hm⟩ := exists_max_image D v (nonempty_Icc.mpr hu)
  have hdiff (j : ℕ) (hj : j ∈ D) :
      v j ≤ (∑ i ∈ D, P j i * v i) + (η*v x + 2*η) := by
    have ha : (∑ i ∈ D, N i * P i j) = (d j:ℝ) * ∑ i ∈ D, P j i * v i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_assoc, ← balance hl hu hi hj]
      have hp := positive_degree hl hu hi
      dsimp [v]
      field_simp
      ring
    have hb : ∑ i ∈ D, P j i * v i ≤ v x := by
      apply le_trans (sum_le_sum (s:=D) (fun i hi =>
        mul_le_mul_of_nonneg_left (hm i hi) (kernel_nn hl hu hj i)))
      rw [← sum_mul,stochastic hl hu hj,one_mul]
    have hs := hstep j hj
    rw [ha] at hs
    rw [show v j = _ from (rfl : v j = N j / (d j:ℝ)),div_le_iff₀ (positive_degree hl hu hj)]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb heta)
      (positive_degree hl hu hj).le]
  have hd := defect hl hu hm hdiff hx rfl
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at hd
  have ha : ∑ j ∈ D, (d j:ℝ) * v j = ∑ j ∈ D, N j :=
    sum_congr rfl fun j hj => mul_div_cancel₀ _ (positive_degree hl hu hj).ne'
  rw [ha] at hd
  have hmax : v x ≤ c := by
    by_contra! h
    linarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hz)]
  intro j hj
  exact (div_le_iff₀ (positive_degree hl hu hj)).mp ((hm j hj).trans hmax)

end
end RulerInterval
#print axioms RulerInterval.defect
#print axioms RulerInterval.visit_bound
