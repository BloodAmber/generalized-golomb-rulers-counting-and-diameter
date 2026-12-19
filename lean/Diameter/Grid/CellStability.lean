import Diameter.Grid.CellModulus
noncomputable section
namespace RulerGrid
open Real
variable {p q δ : ℝ}

lemma round_double {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ ⌈x⌉₊ ∧ x ≤ (⌈x⌉₊:ℝ) ∧ (⌈x⌉₊:ℝ) ≤ 2*x := by
  have h := Nat.le_ceil x
  have he := Nat.ceil_lt_add_one (zero_le_one.trans hx)
  exact ⟨by exact_mod_cast hx.trans h,h,by linarith⟩

theorem stability (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    |log (constant q)-log (constant p)| ≤
      (q-p)*((1+1/p)*log (5/δ))+3*δ := by
  let M := 5/δ
  have hm : 1 ≤ M := (le_div_iff₀ hd).mpr (by linarith)
  have hm' := zero_lt_one.trans_le hm
  have h1 : 1 ≤ 1/p := (le_div_iff₀ hp).mpr (by linarith)
  have hx : M ≤ M^(1/p) := by
    simpa using rpow_le_rpow_of_exponent_le hm h1
  let G := ⌈M^(1/p)⌉₊
  obtain ⟨hg,hg1,hg2⟩ := round_double (hm.trans hx)
  have hmg : M ≤ (G:ℝ)^p := by
    apply le_trans _ (rpow_le_rpow (by positivity) hg1 hp.le)
    rw [← rpow_mul hm'.le,one_div,inv_mul_cancel₀ hp.ne',rpow_one]
  have hg' : M ≤ (G:ℝ) := hx.trans hg1
  have hge : (G:ℝ) ≤ G/δ := (le_div_iff₀ hd).mpr
    (mul_le_of_le_one_right (by positivity) hd')
  let W := ⌈(G:ℝ)/δ⌉₊
  obtain ⟨hw,hw1,hw2⟩ := round_double ((hm.trans hg').trans hge)
  have hmw : M ≤ W := hg'.trans (hge.trans hw1)
  have hM : M+5 ≤ (1+δ)*M := by
    have : M*δ = 5 := div_mul_cancel₀ _ hd.ne'
    linarith
  have hW : (W+G:ℝ) ≤ (1+δ)*W := by
    have h : (G:ℝ) ≤ W*δ := (div_le_iff₀ hd).mp hw1
    linarith
  have hw' : (W:ℝ) ≤ M*M^(1/p) := by
    apply hw2.trans
    rw [← mul_div_assoc,show M*M^(1/p) = (5*M^(1/p))/δ by
      change 5/δ*M^(1/p) = _; ring]
    change (G:ℝ) ≤ 2*M^(1/p) at hg2
    exact div_le_div_of_nonneg_right (by linarith [hx]) hd.le
  have hl := log_le_log (hm'.trans_le hmw) hw'
  rw [log_mul hm'.ne' (by positivity),log_rpow hm'] at hl
  have h := log_gap hp hpq hq (lt_add_of_pos_right 1 hd) hm hw hg hmg hM hW hmw
  rw [add_sub_cancel_left] at h
  apply h.trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hpq)
  rw [add_mul,one_mul]
  exact hl

theorem log_modulus (hp : 0 < p) (hpq : p < q) (hq : q ≤ 1) :
    |log (constant q)-log (constant p)| ≤
      (q-p)*(3+(1+1/p)*log (5/(q-p))) := by
  apply (stability hp hpq.le hq (sub_pos.mpr hpq) (by linarith)).trans_eq
  ring

end RulerGrid
#print axioms RulerGrid.log_modulus
