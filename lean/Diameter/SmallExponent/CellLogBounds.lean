import Diameter.SmallExponent.CellManyLog
import Diameter.SmallExponent.CellPowerBound
noncomputable section
namespace RulerGrid
open Real Filter Topology
variable {p L : ℝ}

lemma log_lower (hp : 0 < p) (hp' : p ≤ 1) :
    -log (constant p) ≤ p*(-log p)+p := by
  have h := log_le_log (by positivity) (power_lower hp hp')
  rw [log_div (by positivity) (by positivity),log_rpow hp] at h
  have hl := log_le_sub_one_of_pos (show 0 < 1+p by positivity)
  have he : p/(p+1) ≤ p := div_le_self hp.le (by linarith)
  linarith [mul_le_mul_of_nonpos_right he (log_nonpos hp.le hp')]

lemma choose_layers (hp : 0 < p) (hL : 1 ≤ L) (hs : 8*p*L ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ 2*p*m ≤ 1 ∧ 2*p*L*m ≤ 1/2 ∧
      8*p^2*m ≤ 2*p ∧ 1/(8*p*L) ≤ m := by
  have hl := zero_lt_one.trans_le hL
  let x := 1/(4*p*L)
  have hx : 2 ≤ x := (le_div_iff₀ (by positivity)).mpr (by linarith)
  let m := ⌊x⌋₊
  have hfloor : (m:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hceil : x < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hm : 0 < (m:ℝ) := by linarith
  have he := (le_div_iff₀ (by positivity : 0 < 4*p*L)).mp hfloor
  have hh := mul_le_mul_of_nonneg_left hL (show 0 ≤ 4*p*m by positivity)
  refine ⟨m,Nat.cast_pos.mp hm,by linarith,by linarith,?_,?_⟩
  · have ht : 4*p*m ≤ 1 := by linarith
    linarith [mul_le_mul_of_nonneg_left ht hp.le]
  · rw [show 1/(8*p*L) = x/2 by unfold x; ring]
    linarith

lemma log_upper (hp : 0 < p) (hp' : p ≤ 1) (hL : 1 ≤ L)
    (he : L = -log p) (hs : 8*p*L ≤ 1) :
    p/(p+1)*(L-log L-log 8)-2*p ≤ -log (constant p) := by
  have hl := zero_lt_one.trans_le hL
  obtain ⟨m,hm,h1,h2,h3,h4⟩ := choose_layers hp hL hs
  have hu := many_log hp hp' (show 0 < p^2 by positivity) hm h1
    (by rw [log_pow]; norm_num; rw [he] at h2; linarith) (by linarith)
  have hlog := log_le_log (by positivity) h4
  rw [log_div one_ne_zero (by positivity),log_one,log_mul (by positivity) hl.ne',
    log_mul (by positivity) hp.ne'] at hlog
  have hle : L-log L-log 8 ≤ log m := by linarith
  linarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ p/(p+1) by positivity)]

end RulerGrid
#print axioms RulerGrid.log_upper
#print axioms RulerGrid.log_lower
