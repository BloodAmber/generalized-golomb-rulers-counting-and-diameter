import Diameter.SublinearBounds.SublinearLongSample
import Diameter.SublinearBounds.SublinearRate

noncomputable section
namespace Sublinear
open Real Filter Topology

lemma double_delay {K b x : ℝ} (hk : 1 ≤ K) (hb : 1 ≤ b)
    (h : K*(b*exp (-x)) ≤ 1/K^4) : K*(b*exp (-(2*x))) ≤ 1/K^8 := by
  have he : exp (-(2*x)) = exp (-x)^2 := by rw [show -(2*x) = -x + -x by ring,exp_add,sq]
  have hp : 1 ≤ K*b := one_le_mul_of_one_le_of_one_le hk hb
  have hk' : 0 < K := by linarith
  have hb' : 0 < b := by linarith
  calc
    _ ≤ (K*(b*exp (-x)))^2 := by
      rw [he]
      convert mul_le_mul_of_nonneg_right (show K*b ≤ (K*b)^2 by nlinarith)
        (sq_nonneg (exp (-x))) using 1 <;> ring
    _ ≤ (1/K^4)^2 := pow_le_pow_left₀ (by positivity) h 2
    _ = _ := by rw [div_pow,one_pow,← pow_mul]

theorem long_decay {p c η : ℝ} (hp : 0 < p) (hc : 0 < c) (he : 0 < η) :
    ∀ᶠ K : ℕ in atTop,
      let b := ((2+delay K:ℕ):ℝ)
      (delay K:ℝ)+1+8*c ≤ c*(K:ℝ)^p ∧
      exp (-(c*(K:ℝ)^p/100000000)) +
        K*(b*exp (-(log (1+η)*(2*(c*(K:ℝ)^p))/b))) ≤ 2/(K:ℝ)^8 := by
  have hl : Tendsto (fun K : ℕ => log (K:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [delay_estimates 2 (by decide) (by decide) hp hc hc he,
    log_sq_small hp (show 0 < c/800000000 by positivity),
    hl.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with K hr hs hlog hk
  intro b
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hb : b = 2+(delay K:ℝ) := by unfold b; push_cast; rfl
  have hv : b+8*c ≤ c*(K:ℝ)^p := hr.1
  refine ⟨by linarith,?_⟩
  have hd := double_delay hk' (show 1 ≤ b by linarith [Nat.cast_nonneg (delay K) (α:=ℝ)]) hr.2
  have he8 : exp (-(8*log K)) = 1/(K:ℝ)^8 := by
    rw [exp_neg,one_div]
    congr 1
    simpa [exp_log (by positivity : 0 < (K:ℝ))] using exp_nat_mul (log K) 8
  have hh : exp (-(c*(K:ℝ)^p/100000000)) ≤ 1/(K:ℝ)^8 := by
    rw [← he8,exp_le_exp]
    nlinarith
  rw [show log (1+η)*(2*(c*(K:ℝ)^p))/b = 2*(log (1+η)*(c*(K:ℝ)^p)/b) by ring]
  exact (add_le_add hh hd).trans (by ring_nf; linarith)

end Sublinear
#print axioms Sublinear.long_decay
