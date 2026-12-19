import Diameter.Sublinear.SublinearPowers

noncomputable section
namespace Sublinear
open Real Finset

lemma tangent_power {p x y : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^(p+1)+(p+1)*x^p*(y-x) ≤ y^(p+1) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [zero_rpow hp.ne',zero_rpow (by linarith : p+1 ≠ 0)]
    simpa using (show 0 ≤ y^(p+1) by positivity)
  have ht := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ y/x-1 by linarith [div_nonneg hy h.le]) (show 1 ≤ p+1 by linarith)
  rw [add_sub_cancel,div_rpow hy h.le,le_div_iff₀ (by positivity)] at ht
  refine le_trans (le_of_eq ?_) ht
  rw [rpow_add_one h.ne']
  field_simp
  ring

theorem power_sum_bounds {p : ℝ} (hp : 0 < p) (K : ℕ) :
    (K:ℝ)^(p+1)/(p+1) ≤ ∑ i ∈ Icc 1 K, (i:ℝ)^p ∧
    ∑ i ∈ Icc 1 K, (i:ℝ)^p ≤ (K:ℝ)^(p+1)/(p+1) + (K:ℝ)^p := by
  induction K with
  | zero => simp [zero_rpow hp.ne',zero_rpow (by linarith : p+1 ≠ 0)]
  | succ K ih =>
    have h1 := tangent_power hp (by positivity : 0 ≤ (K:ℝ)+1) (Nat.cast_nonneg K)
    have h2 := tangent_power hp (Nat.cast_nonneg K) (by positivity : 0 ≤ (K:ℝ)+1)
    have h : 0 < p+1 := by linarith
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    constructor
    · rw [div_le_iff₀ h]
      linarith [(div_le_iff₀ h).mp ih.1]
    · rw [← sub_le_iff_le_add,le_div_iff₀ h]
      linarith [(le_div_iff₀ h).mp (sub_le_iff_le_add.mpr ih.2)]

end Sublinear
#print axioms Sublinear.power_sum_bounds
