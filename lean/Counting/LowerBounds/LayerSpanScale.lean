import Counting.LowerBounds.LayerCenter

noncomputable section
namespace RulerInterval.Layers.Scale
open Finset Real Filter
open scoped Topology
variable {a b : ℝ} {N K : ℕ} {q : ℕ → ℝ}

def expense (a b D : ℝ) (K : ℕ) :=
  Blend.moment (center b K) + (2*(center b K:ℝ)+1)*(radius a K:ℝ)^2*D

lemma cubic {x y : ℝ} (hy : 0 ≤ y) (hx : y ≤ x) (hu : 1 ≤ x) :
    y*(y+1)*(2*y+1)/6 + (x-y)*y^2 ≤ x^3/3+x^2 := by
  have hh : y^2 ≤ x^2 := pow_le_pow_left₀ hy hx 2
  nlinarith only [hh,hx,hu,mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ x+2*y by linarith),
    mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr hu)]

theorem expense_lt (ha : 0 ≤ a) (hb : 0 ≤ b) {D : ℝ} (hd : 2*a^2*D < b) :
    ∀ᶠ K : ℕ in atTop, expense a b D K < (K:ℝ)^3/3 := by
  have hx := (unit_limit 2).inv_tendsto_atTop
  have hy := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  have h1 := hx.add (((((center_limit hb).const_mul 2).add hy).mul (square_limit ha)).mul_const D)
  have h2 := (shift_limit hb).mul ((center_limit hb).pow 2)
  have he := h1.eventually_lt h2 (by simpa using hd)
  filter_upwards [he,positive,shift_small hb,(unit_limit 2).eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop 1)] with K h hk hs hu hv
  have hc : (center b K:ℝ) ≤ K := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hm := cubic (Nat.cast_nonneg _) hc hv
  have ht : (shift b K:ℝ) = K-(center b K:ℝ) := by
    rw [center,Nat.cast_sub hs]
    ring
  have hp := hk.1
  change (unit 2 K)⁻¹ + (2*((center b K:ℝ)/K)+(K:ℝ)⁻¹)*
    ((radius a K:ℝ)^2/(K*unit 2 K))*D <
    (shift b K:ℝ)/unit 2 K*((center b K:ℝ)/K)^2 at h
  rw [ht] at h
  field_simp [hu.ne'] at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (unit 2 K)^2*(K:ℝ)^2 by positivity)
  unfold expense Blend.moment
  linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ (unit 2 K)^2*(K:ℝ)^2 by positivity),h]

end RulerInterval.Layers.Scale
#print axioms RulerInterval.Layers.Scale.expense_lt
