import Diameter.Grid.CellSensitivity
noncomputable section
namespace RulerGrid
open Real
variable {p q M t : ℝ} {W G : ℕ}

theorem compare_constants (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1)
    (ht : 1 < t) (hm : 1 ≤ M) (hw : 0 < W) (hg : 1 ≤ G)
    (hmg : M ≤ (G:ℝ)^p) (hM : M+5 ≤ t*M) (hW : (W+G:ℝ) ≤ t*W) :
    constant q ≤ M^(q-p)*(t^3*constant p) ∧
    constant p ≤ (W:ℝ)^(q-p)*(t^3*constant q) := by
  have hm' := zero_lt_one.trans_le hm
  have ht' := zero_lt_one.trans ht
  have hq' := hp.trans_le hpq
  have hp' := hpq.trans hq
  have hg' : (1:ℝ) ≤ G := by exact_mod_cast hg
  have hgq := hmg.trans (rpow_le_rpow_of_exponent_le hg' hpq)
  obtain ⟨h1,h2⟩ := hi_compare hp hpq hm hw G
  have huv (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) (hb : M ≤ (G:ℝ)^r) :
      hi r M W G ≤ t^3*constant r :=
    (narrow hr hm' hw ht hM hW).trans (mul_le_mul_of_nonneg_left
      (bounds hr hr' hw hm' hg hb).1 (by positivity))
  constructor
  · exact (bounds hq' hq hw hm' hg hgq).2.trans (h1.trans
      (mul_le_mul_of_nonneg_left (huv p hp hp' hmg) (by positivity)))
  have hr : 1 ≤ (W:ℝ)^(q-p) := one_le_rpow (by exact_mod_cast hw) (sub_nonneg.mpr hpq)
  have hm'' := div_pos hm' (zero_lt_one.trans_le hr)
  exact (bounds hp hp' hw hm'' hg ((div_le_self hm'.le hr).trans hmg)).2.trans
    (h2.trans (mul_le_mul_of_nonneg_left (huv q hq' hq hgq) (by positivity)))

theorem log_gap (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1)
    (ht : 1 < t) (hm : 1 ≤ M) (hw : 0 < W) (hg : 1 ≤ G)
    (hmg : M ≤ (G:ℝ)^p) (hM : M+5 ≤ t*M) (hW : (W+G:ℝ) ≤ t*W)
    (hmw : M ≤ W) :
    |log (constant q)-log (constant p)| ≤ (q-p)*log W+3*(t-1) := by
  obtain ⟨h1,h2⟩ := compare_constants hp hpq hq ht hm hw hg hmg hM hW
  have ht' := zero_lt_one.trans ht
  have hcp := constant_pos hp (hpq.trans hq)
  have hcq := constant_pos (hp.trans_le hpq) hq
  have h3 := h1.trans (mul_le_mul_of_nonneg_right
    (rpow_le_rpow (zero_lt_one.trans_le hm).le hmw (sub_nonneg.mpr hpq)) (by positivity))
  have hl (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
      (he : x ≤ (W:ℝ)^(q-p)*(t^3*y)) : log x-log y ≤ (q-p)*log W+3*(t-1) := by
    have h := log_le_log hx he
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) hy.ne',
      log_pow,log_rpow (by positivity)] at h
    norm_num at h
    linarith [log_le_sub_one_of_pos ht']
  exact abs_sub_le_iff.mpr ⟨hl _ _ hcq hcp h3,hl _ _ hcp hcq h2⟩

end RulerGrid
#print axioms RulerGrid.log_gap
