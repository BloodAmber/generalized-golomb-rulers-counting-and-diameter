import Counting.Interval.CriticalBand

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}

theorem room (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 2*a^2*D < b+t) :
    ∀ᶠ K : ℕ in atTop, expense a b D K < (K:ℝ)^3/3+t*(K:ℝ)^2*unit 2 K := by
  have hx := (unit_limit 2).inv_tendsto_atTop
  have hy := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  have h1 := hx.add (((((center_limit hb).const_mul 2).add hy).mul (square_limit ha)).mul_const D)
  have h2 := (shift_limit hb).mul ((center_limit hb).pow 2)
  have he := h1.eventually_lt (h2.add_const t) (by simpa using hd)
  filter_upwards [he,positive,shift_small hb,(unit_limit 2).eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop 1)] with K h hk hs hu hv
  have hc : (center b K:ℝ) ≤ K := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hm := Layers.Scale.cubic (Nat.cast_nonneg _) hc hv
  have ht : (shift b K:ℝ) = K-(center b K:ℝ) := by
    rw [center,Nat.cast_sub hs]
    ring
  have hp := hk.1
  change (unit 2 K)⁻¹ + (2*((center b K:ℝ)/K)+(K:ℝ)⁻¹)*
    ((radius a K:ℝ)^2/(K*unit 2 K))*D <
    (shift b K:ℝ)/unit 2 K*((center b K:ℝ)/K)^2 + t at h
  rw [ht] at h
  field_simp [hu.ne'] at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (unit 2 K)^2*(K:ℝ)^2 by positivity)
  unfold expense Blend.moment
  linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ (unit 2 K)^2*(K:ℝ)^2 by positivity),h]


lemma scaled_span (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 2*a^2*D + max r 0/3 < b) :
    ∀ᶠ K in atTop, factor r K * expense a b D K < factor (min r 0) K*((K:ℝ)^3/3) := by
  rcases le_total r 0 with hr|hr
  · rw [min_eq_left hr]
    rw [max_eq_right hr] at hd
    filter_upwards [expense_lt ha hb (D:=D) (by linarith),
      (factor_limit r).eventually (lt_mem_nhds zero_lt_one)] with K hh hc
    exact mul_lt_mul_of_pos_left hh hc
  rw [min_eq_right hr]
  rw [max_eq_left hr] at hd
  filter_upwards [positive,room ha hb (t:=-r/3) (D:=D) (by linarith)] with K hk h
  obtain ⟨hp,hl⟩ := hk
  have hc : 1 ≤ factor r K := le_add_of_nonneg_right (by positivity)
  apply (mul_lt_mul_of_pos_left h (zero_lt_one.trans_le hc)).trans_le
  have he : factor r K*((K:ℝ)^3/3) = (K:ℝ)^3/3+r/3*(K:ℝ)^2*unit 2 K := by
    unfold factor unit
    field_simp
    ring
  rw [mul_add,he,show factor 0 K = 1 by simp [factor]]
  have hx := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ r/3*(K:ℝ)^2*unit 2 K by unfold unit; positivity)
  linarith only [hx]

end RulerInterval.Critical
#print axioms RulerInterval.Critical.scaled_span
