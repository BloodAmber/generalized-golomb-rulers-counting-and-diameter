import Diameter.SmallExponent.CellOne
import Diameter.SmallExponent.CellHarmonicBound
import Diameter.SmallExponent.CellFirstOrder
noncomputable section
namespace RulerGrid
open Real
variable {p : ℝ}

lemma depth_control (hp : 0 < p) (hp' : p ≤ 1) :
    0 ≤ depth p ∧ p*depth p ≤ 1 ∧ p*(depth p)^2 ≤ 4 := by
  have h := neg_nonneg.mpr (log_nonpos hp.le hp')
  refine ⟨h,?_,?_⟩
  · have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv] at hl
    unfold depth
    linarith [mul_le_mul_of_nonneg_left hl hp.le,mul_inv_cancel₀ hp.ne']
  have hs := sqrt_pos.mpr hp
  have ht := log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv,log_sqrt hp.le] at ht
  have hu : √p*depth p ≤ 2 := by
    unfold depth
    linarith [mul_le_mul_of_nonneg_left ht hs.le,mul_inv_cancel₀ hs.ne']
  have hv : 0 ≤ √p*depth p := mul_nonneg hs.le h
  have he := pow_le_pow_left₀ hv hu 2
  rw [mul_pow,sq_sqrt hp.le] at he
  exact he.trans_eq (by norm_num)

lemma harmonic_choice (hp : 0 < p) (hp' : p ≤ 1/48) :
    ∃ K : ℕ, 6 ≤ K ∧ 8*p*K ≤ 1 ∧ 1 ≤ 16*p*K := by
  let x := 1/(8*p)
  have hx : 6 ≤ x := (le_div_iff₀ (by positivity)).mpr (by linarith)
  let K := ⌊x⌋₊
  have h1 : (K:ℝ) ≤ x := Nat.floor_le (by linarith)
  have h2 : x < (K:ℝ)+1 := Nat.lt_floor_add_one _
  have h3 : 6 ≤ K := by
    have : (5:ℝ) < K := by linarith
    exact_mod_cast (show 5 < K by exact_mod_cast this)
  refine ⟨K,h3,?_,?_⟩
  · linarith [(le_div_iff₀ (by positivity : 0 < 8*p)).mp h1]
  · have h4 : x ≤ 2*K := by linarith
    linarith [(div_le_iff₀ (by positivity : 0 < 8*p)).mp h4]

theorem linear_log (hp : 0 < p) (hp' : p ≤ 1/48) :
    p*depth p-211*p ≤ -log (constant p) := by
  obtain ⟨K,hk,h1,h2⟩ := harmonic_choice hp hp'
  have hle : p ≤ 1 := by linarith
  have hk0 : 0 < (K:ℝ) := by positivity
  have hu := harmonic_log hp hle hk h1
  have hL := log_le_log one_pos h2
  rw [log_one,log_mul (by positivity) hk0.ne',log_mul (by norm_num) hp.ne'] at hL
  have h4 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have h16 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)
  have hdiff : log 4-log K ≤ 18-depth p := by unfold depth; linarith
  have hb : 12/(K:ℝ) ≤ 192*p := (div_le_iff₀ hk0).mpr (by linarith)
  have ha : p/(p+1)*(18-depth p) ≤ 19*p-p*depth p := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have h := (depth_control hp hle).2.1
    linarith [mul_le_mul_of_nonneg_left h hp.le,sq_nonneg p]
  linarith [mul_le_mul_of_nonneg_left hdiff (show 0 ≤ p/(p+1) by positivity)]

theorem linear_error (hp : 0 < p) (hp' : p ≤ 1/48) :
    p*log (1/p)-216*p ≤ 1-constant p ∧ 1-constant p ≤ p*log (1/p)+p := by
  rw [one_div,log_inv,← depth]
  have hle : p ≤ 1 := by linarith
  have hc := constant_pos hp hle
  have hlo := linear_log hp hp'
  have hup : -log (constant p) ≤ p*depth p+p := log_lower hp hle
  have h1 : 1-constant p ≤ p*depth p+p := by linarith [log_le_sub_one_of_pos hc]
  refine ⟨?_,h1⟩
  have h2 := log_le_sub_one_of_pos (inv_pos.mpr hc)
  rw [log_inv] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hc.le
  rw [mul_sub,mul_inv_cancel₀ hc.ne',mul_one] at h3
  obtain ⟨hd,ha,hb⟩ := depth_control hp hle
  have h4 : (1-constant p)*(p*depth p) ≤ 5*p := by
    linarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hp.le hd),
      mul_le_mul_of_nonneg_left ha hp.le,mul_le_mul_of_nonneg_left hb hp.le]
  have h5 := mul_le_mul_of_nonneg_left hlo hc.le
  linarith [mul_le_mul_of_nonneg_left (unit_upper hp hle) hp.le]

end RulerGrid
#print axioms RulerGrid.linear_error
