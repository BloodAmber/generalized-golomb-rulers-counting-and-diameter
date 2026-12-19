import Counting.Interval.ReadyRate

noncomputable section
namespace RulerInterval
open Real Filter

theorem log_remainder {c : ℝ} {f : ℕ → ℕ}
    (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c) :
    ∀ᶠ n in atTop, let K := layer c n;
      |log (sets n f).card - mainTerm c K| ≤ 81*c*(K:ℝ)^2/log K := by
  obtain ⟨B,α,hb,hα,_,hf⟩ := envelope hc hu
  have hh := layer_limit hc
  filter_upwards [lower_precision hc hl,hh.eventually (upper_precision (A:=B) hc hα),
    (tendsto_natCast_atTop_atTop.comp hh).eventually (eventually_ge_atTop (max 3 (3*c))),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hh)).eventually
      (eventually_ge_atTop 40)] with n hm herr hk hlog
  let K := layer c n
  obtain ⟨hk3,hk4⟩ := max_le_iff.mp (show max 3 (3*c) ≤ (K:ℝ) from hk)
  change 40 ≤ log K at hlog
  have hp : 0 < log K := by linarith
  have hk1 : 1 ≤ (K:ℝ) := by linarith
  have hready := (ready_log hk1 (by positivity : 0 < 40/log K)
    ((div_le_one hp).mpr hlog) (by rw [div_mul_cancel₀ _ hp.ne'])).1
  have hδ : 1 ≤ (1/log K)*(log K+1) := by rw [div_mul_eq_mul_div,one_mul,one_le_div hp]; linarith
  have hx := (layer_bracket hc n).2
  have hsize : (n:ℝ) ≤ (K:ℝ)^4 := by
    have ht := pow_le_pow_left₀ (show 0 ≤ (K:ℝ)+1 by positivity)
      (show (K:ℝ)+1 ≤ 2*K by linarith) 3
    change (n:ℝ) ≤ c*((K:ℝ)+1)^3/3 at hx
    linarith [mul_le_mul_of_nonneg_left ht hc.le,
      mul_le_mul_of_nonneg_right hk4 (pow_nonneg (Nat.cast_nonneg (α:=ℝ) K) 3),
      show 0 ≤ c*(K:ℝ)^3 by positivity]
  have h1 := hready.estimate hc.le (by positivity) (hf K) hk3 hsize hx
  have h2 := absorb_log hc hk1 hδ herr
  have h3 := hm _ hδ
  change |log (sets n f).card - mainTerm c K| ≤ 81*c*(K:ℝ)^2/log K
  rw [show 81*c*(K:ℝ)^2/log K = 81*(c*(1/log K)*(K:ℝ)^2) by ring,abs_le]
  rw [show 40/log K = 40*(1/log K) by ring] at h1
  unfold K at *
  constructor <;> linarith only [h1,h2,h3,show 0 ≤ c*(1/log (layer c n))*(layer c n:ℝ)^2 by positivity]

end RulerInterval
#print axioms RulerInterval.log_remainder
