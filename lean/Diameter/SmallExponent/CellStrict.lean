import Diameter.SmallExponent.CellTwoLimit
noncomputable section
namespace RulerGrid
open Real
variable {p r : ℝ}

lemma saving (hp : 0 < p) (hr : 1 < r) (h : (p+1)*r^2 < r+1) :
    coeff p (moment p r 2)*moment p r 3 < 1 := by
  let s := 1+1/(p+1)
  have hs : 1 ≤ s := le_add_of_nonneg_right (by positivity)
  have he : r^2+r+1 < s*(r+1) := by
    have hl : r^2 < (r+1)/(p+1) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    unfold s
    rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    linarith only [hl]
  have hm := moment_one hp hr.le 2
  have hm' := zero_lt_one.trans_le hm
  have hu : moment p r 3 < 1+s*(moment p r 2-1) := by
    unfold moment
    linarith only [mul_lt_mul_of_pos_left he (show 0 < p/2*(r-1) by
      exact mul_pos (by positivity) (sub_pos.mpr hr))]
  have hb := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ moment p r 2-1 by linarith) hs
  rw [show 1+(moment p r 2-1) = moment p r 2 by ring] at hb
  have hc : coeff p (moment p r 2) = 1/(moment p r 2)^s := by
    unfold coeff factor s
    rw [rpow_add hm',rpow_one,div_rpow (by norm_num) hm'.le,one_rpow]
    ring
  rw [hc,one_div,inv_mul_lt_iff₀ (by positivity),mul_one]
  exact hu.trans_le hb

theorem strict_upper (hp : 0 < p) (hp' : p < 1) : constant p < 1 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (6/(1-p))
  have hpos := sub_pos.mpr hp'
  have hk0 : 0 < (k:ℝ) := lt_trans (by positivity) hk
  let r := 1+1/(k:ℝ)
  have hr : 1 < r := lt_add_of_pos_right _ (by positivity)
  have hd : r-1 < (1-p)/6 := by
    unfold r
    rw [add_sub_cancel_left,div_lt_div_iff₀ hk0 (by norm_num)]
    linarith [(div_lt_iff₀ hpos).mp hk]
  have hd' := (lt_div_iff₀ (by norm_num : (0:ℝ)<6)).mp hd
  have hr' : r ≤ 2 := by linarith only [hd',hp]
  have he : ((k+1:ℕ):ℝ) = r*k := by
    unfold r
    push_cast
    field_simp
  apply (mixture hp hp'.le hr.le hr' (Nat.cast_pos.mp hk0) (Nat.succ_pos k) he).trans_lt
  apply saving hp hr
  have h1 : r^2-1 ≤ 3*(r-1) := by nlinarith
  have h2 : (p+1)*(r^2-1) ≤ 2*(r^2-1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
  linarith only [h1,h2,hd',hr]

end RulerGrid
#print axioms RulerGrid.strict_upper
