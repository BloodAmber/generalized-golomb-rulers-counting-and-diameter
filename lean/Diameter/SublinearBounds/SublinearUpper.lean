import Diameter.Sublinear.SublinearLimits

noncomputable section
namespace Sublinear
open Real Filter Topology ExactRuler

lemma small_cut {q a : ℝ} (hq : 0 < q) (ha : 1 < a) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/1000000 ∧
      1/q < (1-4*e)*(1/q-2*e)*a^q := by
  have hp : 1 < a^q := one_lt_rpow ha hq
  have h : Continuous (fun e : ℝ => (1-4*e)*(1/q-2*e)*a^q) := by fun_prop
  have hz : 1/q < (1-4*(0:ℝ))*(1/q-2*0)*a^q := by
    simpa using (lt_mul_of_one_lt_right (by positivity : 0 < 1/q) hp)
  have ev := h.continuousAt.eventually (lt_mem_nhds hz)
  have pos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,hs,hh⟩ := (pos.and (((gt_mem_nhds
    (show (0:ℝ) < 1/1000000 by norm_num) : ∀ᶠ e : ℝ in 𝓝 0, e < 1/1000000).and ev).filter_mono
      nhdsWithin_le_nhds)).exists
  exact ⟨e,he,hs.le,hh⟩

lemma enough_mesh {q c a e : ℝ} (hq : 0 < q) (hc : 0 < c) (ha : 1 < a)
    (he : e ≤ 1/1000000) (hq' : q ≤ 2)
    (hs : 1/q < (1-4*e)*(1/q-2*e)*a^q) (n : ℕ) :
    ((n-1:ℕ):ℝ) ≤ (1-4*e)*c*(1/q-2*e)*(mesh q c a n:ℝ)^q := by
  have hr : 0 ≤ radius q c n := by unfold radius; positivity
  have ha' : 0 < a := by linarith
  have hb : 0 ≤ (1-4*e)*c*(1/q-2*e) := by
    have h : 1/2 ≤ 1/q := one_div_le_one_div_of_le hq hq'
    exact mul_nonneg (mul_nonneg (by linarith) hc.le) (by linarith)
  refine le_trans (Nat.cast_le.mpr (Nat.sub_le n 1)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rpow_le_rpow (mul_nonneg ha'.le hr)
    (Nat.le_ceil (a*radius q c n)) hq.le) hb)
  rw [mul_rpow ha'.le hr]
  have heq : (n:ℝ) = 1/q*(c*(radius q c n)^q) := by
    rw [radius_pow hq hc]; field_simp
  calc
    _ = _ := heq
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right hs.le (mul_nonneg hc.le (rpow_nonneg hr q)) using 1
      ring

theorem upper_witness {p c a : ℝ} {f : ℕ → ℕ}
    (hp : 1-1/1000000000 ≤ p) (hp' : p ≤ 1) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c)) (ha : 1 < a) :
    ∀ᶠ n : ℕ in atTop, ∃ g, Valid f (n-1) g ∧
      (g.sum:ℝ)/(radius (p+1) c n)^(p+1+1) < upperRatio (p+1) c a n := by
  have hq : 0 < p+1 := by linarith
  obtain ⟨e,he,he',hs⟩ := small_cut hq ha
  have h := construction hp hp' hc he (by linarith) he he' hf
  filter_upwards [(mesh_top hq hc (by linarith : 0 < a)).eventually h,
    eventually_ge_atTop 4] with n hn hn'
  obtain ⟨g,hg,hd⟩ := hn (n-1) (by omega) (enough_mesh hq hc ha he' (by linarith) hs n)
  exact ⟨g,hg,div_lt_div_of_pos_right hd
    (rpow_pos_of_pos (radius_pos hq hc (by omega : 0 < n)) _)⟩

end Sublinear
#print axioms Sublinear.upper_witness
