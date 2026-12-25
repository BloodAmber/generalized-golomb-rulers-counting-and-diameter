import Counting.Relative.BlockHorizon

namespace RulerInterval.Relative.Fine
open Greedy Marks Layers Finset Real Filter Layers.Scale

lemma block_cost_bound {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∀ᶠ n in atTop, ∀ d w m : ℕ, (w:ℝ) ≤ d + δ*scale (layer 1 n) →
      (m:ℝ)*layer 1 n ≤ (3/2+δ)*w →
      5*log ((n:ℝ)+1) + m*log (layer 1 n) + w/(layer 1 n:ℝ) ≤
      (3/2+2*δ)*d*(log (layer 1 n)/layer 1 n) + 5*δ*unit 1 (layer 1 n) := by
  have h := layer_limit one_pos
  filter_upwards [h.eventually (eventually_ge_atTop 4),
    (log_limit.comp h).eventually (eventually_ge_atTop (1/δ)),
    ((unit_limit 2).comp h).eventually (eventually_ge_atTop (20/δ))]
    with n hk hl hu
  let K := layer 1 n
  change 1/δ ≤ log K at hl
  change 20/δ ≤ unit 2 K at hu
  have hk' : (4:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < (K:ℝ) := by linarith
  have hlog : 0 < log K := (by positivity : 0 < 1/δ).trans_le hl
  have hb := Deletion.log_size (n:=n) hk' (by simpa using (layer_bracket one_pos n).2)
  intro d w m hw hm
  change (m:ℝ)*K ≤ (3/2+δ)*w at hm
  have ht : 5*log ((n:ℝ)+1) ≤ δ*unit 1 K := by
    have he : unit 2 K * log K = unit 1 K := by unfold unit; field_simp; ring
    rw [← he]
    nlinarith only [hb,mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hu) hlog.le]
  have hx : (m:ℝ)*log K + w/(K:ℝ) ≤ (3/2+2*δ)*w*(log K/K) := by
    apply le_of_mul_le_mul_right _ hp
    rw [add_mul,div_mul_cancel₀ _ hp.ne',mul_assoc ((3/2+2*δ)*w),div_mul_cancel₀ _ hp.ne']
    nlinarith only [mul_le_mul_of_nonneg_right hm hlog.le,
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hl) (Nat.cast_nonneg (α:=ℝ) w)]
  have he : scale K * (log K/K) = unit 1 K := by unfold scale loss unit; field_simp; ring
  change (w:ℝ) ≤ d + δ*scale K at hw
  have hz := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 3/2+2*δ)) (div_nonneg hlog.le hp.le)
  rw [mul_add,add_mul _ _ (log K/K), mul_assoc _ (δ*scale K),mul_assoc δ,he] at hz
  have hunit : 0 ≤ unit 1 K := by unfold unit; positivity
  change _ ≤ (3/2+2*δ)*d*(log K/K) + 5*δ*unit 1 K
  change 5*log ((n:ℝ)+1) + m*log K + w/(K:ℝ) ≤ _
  linarith only [ht,hx,hz,mul_le_mul_of_nonneg_right
    (show 3/2+2*δ ≤ 4 by linarith) (mul_nonneg hd.le hunit)]

end RulerInterval.Relative.Fine
