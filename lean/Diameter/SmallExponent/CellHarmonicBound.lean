import Diameter.SmallExponent.CellHarmonicLP
noncomputable section
namespace RulerGrid
open Real Filter Topology
variable {p : ℝ} {K : ℕ}

theorem harmonic_bound (hp : 0 < p) (hp' : p ≤ 1) (hk : 3 < K) (hk' : 8*p*K ≤ 1) :
    constant p ≤ coeff p (loadMass p K)*price p K := by
  have hM := load_pos p hk
  obtain ⟨G,hg,hg'⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop (loadMass p K)))).exists
  let W := fun n : ℕ => n*K.factorial*K
  have hw : Tendsto W atTop atTop := by
    refine tendsto_atTop_mono (f:=id) ?_ tendsto_id
    intro n
    exact (Nat.le_mul_of_pos_right n (Nat.factorial_pos K)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have ht := (tendsto_const_nhds (x:=(G:ℝ))).div_atTop
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hw)
  have hlim := (ht.const_add 1).const_mul (coeff p (loadMass p K)*price p K)
  rw [add_zero,mul_one] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop 0,hw.eventually (eventually_gt_atTop 0)] with n hn hw'
  have hc := div_pos (factor_pos p hM) hM
  apply (bounds hp hp' hw' hM hg hg').2.trans
  unfold hi
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (harmonic_lp hp hk hk' hn) hc.le) (show 0 ≤ (W n+G:ℝ) by positivity)).trans_eq
  change coeff p (loadMass p K)*(price p K/(W n:ℝ))*(W n+G:ℝ) =
    coeff p (loadMass p K)*price p K*(1+(G:ℝ)/(W n))
  field_simp

theorem harmonic_log (hp : 0 < p) (hp' : p ≤ 1) (hk : 6 ≤ K) (hk' : 8*p*K ≤ 1) :
    log (constant p) ≤ p/(p+1)*(log 4-log K)+12/K := by
  have hk0 : 0 < (K:ℝ) := by positivity
  have hk6 : (6:ℝ) ≤ K := by exact_mod_cast hk
  have hM := load_pos p (show 3 < K by omega)
  have hb : 0 < budget p K := by unfold budget; positivity
  have hc : 0 < coeff p (loadMass p K) := div_pos (factor_pos p hM) hM
  let θ := 1-3/(K:ℝ)
  have hz : 1/2 ≤ θ := by
    have he : 3/(K:ℝ) ≤ 1/2 := by rw [div_le_div_iff₀ hk0 (by norm_num)]; linarith
    unfold θ
    linarith
  have hθ := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hz
  have hl := log_le_log (constant_pos hp hp') (harmonic_bound hp hp' (by omega : 3 < K) hk')
  have hlog : log (budget p K) = p*(2*log K-log 4) := by
    rw [budget,log_rpow (by positivity),log_div (by positivity) (by norm_num),log_pow]
    norm_num
  have hm : log (loadMass p K) = log θ + log K + log (budget p K) := by
    rw [loadMass,log_mul (mul_pos hθ hk0).ne' hb.ne',log_mul hθ.ne' hk0.ne']
  rw [log_mul hc.ne' (by unfold price; positivity),price,
    log_mul (by positivity) hb.ne',log_pow,coeff,log_div (factor_pos p hM).ne' hM.ne',
    factor,log_rpow (by positivity),log_div one_ne_zero hM.ne',log_one,hm,hlog] at hl
  have ht : -(6/(K:ℝ)) ≤ log θ := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hθ)
    rw [log_inv] at h
    have he : θ⁻¹-1 ≤ 6/(K:ℝ) := by
      apply le_of_mul_le_mul_left _ hθ
      rw [mul_sub,mul_inv_cancel₀ hθ.ne',mul_one,show 1-θ = 3/(K:ℝ) by unfold θ; ring]
      apply le_trans _ (mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ 6/(K:ℝ)))
      exact le_of_eq (by ring)
    linarith
  apply hl.trans
  norm_num
  have he := mul_le_mul_of_nonneg_left ht (show 0 ≤ p+2 by positivity)
  have hj := show 0 ≤ p*(6/(K:ℝ)) by positivity
  have hq : 0 < p+1 := by positivity
  have hfinal : (p+2)*(-log θ) ≤ (p+1)*(12/(K:ℝ)) := by
    rw [show 12/(K:ℝ) = 2*(6/(K:ℝ)) by ring]
    linarith only [he,hj]
  apply le_of_mul_le_mul_left _ hq
  rw [mul_add (p+1) _ (12/(K:ℝ)),← mul_assoc (p+1) (p/(p+1)),
      mul_div_cancel₀ _ hq.ne']
  rw [mul_add,mul_sub,← mul_assoc,mul_inv_cancel₀ hq.ne']
  linarith only [hfinal]

end RulerGrid
#print axioms RulerGrid.harmonic_log
