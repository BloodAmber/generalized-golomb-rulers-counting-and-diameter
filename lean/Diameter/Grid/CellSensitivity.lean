import Diameter.Grid.CellCompare
noncomputable section
namespace RulerGrid
open Real
variable {p q M R : ℝ} {W G : ℕ}

lemma coeff_comparison (hp : 0 < p) (hpq : p ≤ q) (hm : 1 ≤ M) :
    coeff p M ≤ coeff q M ∧ coeff q M ≤ M^(q-p)*coeff p M := by
  have hm' := zero_lt_one.trans_le hm
  have hq := hp.trans_le hpq
  have h1 : 1/(q+1) ≤ 1/(p+1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : 1/(p+1)-1/(q+1) ≤ q-p := by
    rw [div_sub_div _ _ (by positivity : p+1 ≠ 0) (by positivity : q+1 ≠ 0)]
    rw [div_le_iff₀ (by positivity)]
    have h := le_mul_of_one_le_right (sub_nonneg.mpr hpq)
      (one_le_mul_of_one_le_of_one_le (show 1 ≤ p+1 by linarith) (show 1 ≤ q+1 by linarith))
    linarith
  unfold coeff factor
  constructor
  · exact div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_ge (by positivity)
      (one_div_le_one_div_of_le zero_lt_one hm |>.trans (by norm_num)) h1) hm'.le
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hm'.le
  rw [one_div M,inv_rpow hm'.le,inv_rpow hm'.le,← rpow_neg hm'.le,
    ← rpow_neg hm'.le,← rpow_add hm']
  exact rpow_le_rpow_of_exponent_le hm (by linarith)

lemma scaled_coeff (hp : 0 < p) (hm : 0 < M) (hr : 1 ≤ R) :
    coeff p (M/R) ≤ R^2*coeff p M := by
  have hr' := zero_lt_one.trans_le hr
  have h := rpow_le_self_of_one_le hr (show 1/(p+1) ≤ 1 by
    rw [div_le_iff₀ (by positivity)]; linarith)
  unfold coeff factor
  rw [show 1/(M/R) = R*(1/M) by field_simp,mul_rpow hr'.le (by positivity)]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
    (by positivity : 0 ≤ M/R)).trans_eq
  field_simp
  <;> ring

lemma hi_compare (hp : 0 < p) (hpq : p ≤ q) (hm : 1 ≤ M) (hw : 0 < W) (G : ℕ) :
    hi q M W G ≤ M^(q-p)*hi p M W G ∧
    hi p (M/(W:ℝ)^(q-p)) W G ≤ (W:ℝ)^(q-p)*hi q M W G := by
  have hm' := zero_lt_one.trans_le hm
  obtain ⟨ha,hb⟩ := coeff_comparison hp hpq hm
  obtain ⟨hc,hd⟩ := row_comparison hpq hw hm'
  have ho (p m : ℝ) (h : 0 < m) : 0 ≤ optimum W p m :=
    (show 0 ≤ m/W by positivity).trans (optimum_bounds hw h p).1
  have hcp : 0 < coeff p M := div_pos (factor_pos p hm') hm'
  have hcq := hcp.trans_le ha
  unfold hi
  constructor
  · apply (mul_le_mul_of_nonneg_right (mul_le_mul hb hc (ho q M hm') (by positivity))
      (show 0 ≤ (W+G:ℝ) by positivity)).trans_eq
    ring
  let R := (W:ℝ)^(q-p)
  have hr : 1 ≤ R := one_le_rpow (by exact_mod_cast hw) (sub_nonneg.mpr hpq)
  have hr' := zero_lt_one.trans_le hr
  have he := (scaled_coeff hp hm' hr).trans (mul_le_mul_of_nonneg_left ha (sq_nonneg R))
  have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ R*coeff q M by positivity)
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (ho p _ (div_pos hm' hr')))
    (show 0 ≤ (W+G:ℝ) by positivity) |>.trans
  convert mul_le_mul_of_nonneg_right h (show 0 ≤ (W+G:ℝ) by positivity) using 1 <;>
    unfold R <;> ring

end RulerGrid
#print axioms RulerGrid.hi_compare
