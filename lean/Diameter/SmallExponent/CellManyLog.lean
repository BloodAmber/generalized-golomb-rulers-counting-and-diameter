import Diameter.SmallExponent.CellMany
noncomputable section
namespace RulerGrid
open Real Filter Topology
variable {p a : ℝ} {m : ℕ}

theorem many_log (hp : 0 < p) (hp' : p ≤ 1) (ha : 0 < a) (hm : 0 < m)
    (h1 : 2*p*m ≤ 1) (h2 : -p*log a*m ≤ 1/2) (h3 : 2*a*m ≤ 1/2) :
    log (constant p) ≤ -(p/(p+1))*log m+8*a*m := by
  obtain ⟨h,hh⟩ := exists_nat_gt (2/a)
  have hh' : 0 < (h:ℝ) := lt_trans (by positivity) hh
  have hh0 : 0 < h := Nat.cast_pos.mp hh'
  have hh2 : 2 < a*h := by linarith [(div_lt_iff₀ ha).mp hh]
  let T := ⌈a*h⌉₊
  have hat : a*h ≤ T := Nat.le_ceil _
  have ht : 2 ≤ T := by exact_mod_cast hh2.le.trans hat
  have hu : (T:ℝ)+1 ≤ 2*a*h := by
    have hl : (T:ℝ) < a*h+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  let θ := 1-2*a*m
  have hz : 1/2 ≤ θ := by unfold θ; linarith
  have hθ : 0 < θ := lt_of_lt_of_le (by norm_num) hz
  let M := θ*(h:ℝ)^(p+1)/m
  have hM : 0 < M := by unfold M; positivity
  have hl := log_le_log (constant_pos hp hp')
    (many_width hp hp' ha hm h1 h2 hh0 ht hat hu hM rfl)
  have hc : 0 < coeff p M := div_pos (factor_pos p hM) hM
  rw [log_mul (by positivity) hh'.ne',log_mul hc.ne' (by positivity),
    log_div (by positivity) (by positivity),log_rpow hh',log_pow,
    coeff,log_div (factor_pos p hM).ne' hM.ne',factor,log_rpow (by positivity),log_div
      one_ne_zero hM.ne',log_one] at hl
  have hlog : log M = log θ+(p+1)*log h-log m := by
    rw [show M = θ*(h:ℝ)^(p+1)/m by rfl,log_div (by positivity) (by positivity),
      log_mul hθ.ne' (by positivity),log_rpow hh']
  rw [hlog] at hl
  have hln : -(4*a*m) ≤ log θ := by
    have hv := log_le_sub_one_of_pos (inv_pos.mpr hθ)
    rw [log_inv] at hv
    have ht' : θ⁻¹-1 ≤ 4*a*m := by
      apply le_of_mul_le_mul_left _ hθ
      rw [mul_sub,mul_inv_cancel₀ hθ.ne',mul_one]
      have hs : 1-θ = 2*a*m := by unfold θ; ring
      rw [hs]
      exact le_trans (le_of_eq (by ring : 2*a*m = (1/2)*(4*a*m))) (mul_le_mul_of_nonneg_right hz (by positivity))
    linarith
  have hq : 0 < p+1 := by positivity
  norm_num at hl
  apply le_trans hl
  field_simp
  apply div_le_div_of_nonneg_right _ hq.le
  linarith only [mul_le_mul_of_nonneg_left hln (show 0 ≤ p+2 by positivity),
    show 0 ≤ p*a*m by positivity]

end RulerGrid
#print axioms RulerGrid.many_log
