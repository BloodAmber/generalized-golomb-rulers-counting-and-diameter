import Counting.LowerBounds.BlendMixing

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}
local notation "D" => letters k r
local notation "P" => prob k r
local notation "d" => mass k r

lemma defect (h : Size k r) {v : ℕ → ℝ} {U e : ℝ}
    (hv : ∀ i ∈ D, v i ≤ U)
    (he : ∀ i ∈ D, v i ≤ (∑ j ∈ D, P i j * v j) + e)
    {i : ℕ} (hi : i ∈ D) (hmax : v i = U) :
    (∑ j ∈ D, (d j:ℝ) * (U - v j)) ≤ (4*(k:ℝ)^2) * (2*e) := by
  let w := fun j => U - v j
  have hw (x : ℕ) (hx : x ∈ D) : ∑ j ∈ D, P x j * w j ≤ w x + e := by
    simp only [w,mul_sub,sum_sub_distrib,← sum_mul,stochastic h hx]
    linarith [he x hx]
  have hk : 0 < (k:ℝ) := (positive h hi).trans_le (mass_bounds h hi).2.2
  rw [← div_le_iff₀' (by positivity : 0 < (4*(k:ℝ)^2)), Finset.sum_div]
  calc
    _ ≤ ∑ j ∈ D, (∑ y ∈ D, P i y * P y j) * w j := by
      refine sum_le_sum fun j hj => ?_
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (two_step h hi hj) (sub_nonneg.mpr (hv j hj))
    _ = ∑ y ∈ D, P i y * (∑ j ∈ D, P y j * w j) := by
      simp only [sum_mul,mul_sum,mul_assoc]
      rw [sum_comm]
    _ ≤ ∑ y ∈ D, P i y * (w y + e) :=
      sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hw y hy) (nn h hi y)
    _ ≤ _ := by
      simp only [mul_add,sum_add_distrib,← sum_mul,stochastic h hi]
      have ht := hw i hi
      rw [show w i = 0 by simp [w,hmax]] at ht
      linarith

theorem visit_bound (h : Size k r) {N : ℕ → ℝ} {η c : ℝ}
    (heta : 0 ≤ η)
    (hstep : ∀ j ∈ D, N j ≤ (1+η)*(∑ i ∈ D, N i * P i j) + 2*η*d j)
    (hz : 2*η*(4*(k:ℝ)^2) < ∑ j ∈ D, (d j:ℝ))
    (hbudget : (∑ j ∈ D, N j) + (2*c+4)*η*(4*(k:ℝ)^2) ≤ c*(∑ j ∈ D, (d j:ℝ))) :
    ∀ j ∈ D, N j ≤ c*d j := by
  let v := fun j => N j / (d j:ℝ)
  obtain ⟨x,hx,hm⟩ := exists_max_image D v (nonempty_Icc.mpr (by have := h.large; omega))
  have hdiff (j : ℕ) (hj : j ∈ D) :
      v j ≤ (∑ i ∈ D, P j i * v i) + (η*v x + 2*η) := by
    have ha : (∑ i ∈ D, N i * P i j) = (d j:ℝ) * ∑ i ∈ D, P j i * v i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_assoc, ← balance h hi hj]
      have hp := positive h hi
      dsimp [v]
      field_simp
      ring
    have hb : ∑ i ∈ D, P j i * v i ≤ v x := by
      apply le_trans (sum_le_sum (s:=D) (fun i hi =>
        mul_le_mul_of_nonneg_left (hm i hi) (nn h hj i)))
      rw [← sum_mul,stochastic h hj,one_mul]
    have hs := hstep j hj
    rw [ha] at hs
    rw [show v j = _ from (rfl : v j = N j / (d j:ℝ)),div_le_iff₀ (positive h hj)]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb heta)
      (positive h hj).le]
  have hd := defect h hm hdiff hx rfl
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at hd
  have ha : ∑ j ∈ D, (d j:ℝ) * v j = ∑ j ∈ D, N j :=
    sum_congr rfl fun j hj => mul_div_cancel₀ _ (positive h hj).ne'
  rw [ha] at hd
  have hmax : v x ≤ c := by
    by_contra! h
    linarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hz)]
  intro j hj
  exact (div_le_iff₀ (positive h hj)).mp ((hm j hj).trans hmax)

end RulerInterval.Blend
#print axioms RulerInterval.Blend.visit_bound
