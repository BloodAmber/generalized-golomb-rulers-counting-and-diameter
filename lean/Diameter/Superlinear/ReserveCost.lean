import Diameter.Scaling.DistanceSlack

open Filter Real
namespace Superlinear

theorem reserve_cost {p c e : ℝ} (hp : 1 < p) (hc : 0 < c) (he : 0 < e) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+2)*m+1 ≤ e/2*(c*(n:ℝ)^p) := by
  have hu : Tendsto (fun n : ℕ => e/2*c*(n:ℝ)^(p-1)) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith : 0 < p-1)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  filter_upwards [hu.eventually (eventually_ge_atTop (3*(m:ℝ)+1)),eventually_ge_atTop 1]
    with n hh hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh' := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (n:ℝ))
  have heq : (n:ℝ)^(p-1)*(n:ℝ) = (n:ℝ)^p := by
    rw [← Real.rpow_add_one (by positivity : (n:ℝ) ≠ 0),sub_add_cancel]
  rw [mul_assoc (e/2*c),heq] at hh'
  nlinarith [mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ (m:ℝ))]

end Superlinear
#print axioms Superlinear.reserve_cost
