import Diameter.Grid.CellProfile
noncomputable section
namespace RulerGrid
open Real
variable {p r x : ℝ}

lemma short_chord (hp : 0 < p) (hx : 1 ≤ x) (hx' : x ≤ 2) :
    1+p/2*(x-1) ≤ x^p := by
  have hpos := zero_lt_one.trans_le hx
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [log_inv] at hl
  have h1 : (x-1)/2 ≤ log x := by
    apply le_of_mul_le_mul_left _ hpos
    nlinarith [mul_le_mul_of_nonneg_left hl hpos.le,mul_inv_cancel₀ hpos.ne']
  have h2 := log_le_sub_one_of_pos (rpow_pos_of_pos hpos p)
  rw [log_rpow hpos] at h2
  linarith [mul_le_mul_of_nonneg_left h1 hp.le]

lemma chord (hp : 0 < p) (hp' : p ≤ 1) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hx : 0 < x) :
    (1-p/2)*min 1 x + p/2*min r x ≤ x^p := by
  rcases le_total x 1 with h|h
  · rw [min_eq_right h,min_eq_right (h.trans hr)]
    have ht := rpow_le_rpow_of_exponent_ge hx h hp'
    rw [rpow_one] at ht
    linarith
  rw [min_eq_left h]
  have hc := short_chord hp (le_min hr h) ((min_le_left r x).trans hr')
  exact le_trans (by linarith : (1-p/2)*1+p/2*min r x ≤ (min r x)^p)
    (rpow_le_rpow (by have := zero_lt_one.trans_le hr; positivity) (min_le_right _ _) hp.le)

lemma chord_scaled (hp : 0 < p) (hp' : p ≤ 1) (hr : 1 ≤ r) (hr' : r ≤ 2)
    {h d : ℝ} (hh : 0 < h) (hd : 0 < d) :
    h^p/h*((1-p/2)*min h d+p/2*min (r*h) d) ≤ d^p := by
  have h1 := chord hp hp' hr hr' (div_pos hd hh)
  rw [div_rpow hd.le hh.le] at h1
  have hm (a : ℝ) : min a (d/h) = min (a*h) d / h := by
    rw [eq_div_iff hh.ne',min_mul_of_nonneg _ _ hh.le,div_mul_cancel₀ _ hh.ne']
  rw [hm,hm,one_mul] at h1
  apply le_trans _ ((le_div_iff₀ (by positivity)).mp h1)
  exact le_of_eq (by ring)

end RulerGrid
#print axioms RulerGrid.chord_scaled
