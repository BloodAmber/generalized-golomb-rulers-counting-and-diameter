import Counting.LowerBounds.LowerParameters
import Counting.LowerBounds.LowerScale
import Counting.Interval.IntervalLayer

namespace RulerInterval
open Real Filter Topology Finset

lemma log_square {α : ℝ} (ha : 0 < α) :
    Tendsto (fun k : ℕ => (log k+1)^2/(k:ℝ)^α) atTop (𝓝 0) := by
  have ht := (log_error (half_pos ha)).pow 2
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0)] at ht
  apply ht.congr
  intro k
  rw [div_pow,← rpow_natCast ((k:ℝ)^(α/2)),← rpow_mul (Nat.cast_nonneg k)]
  norm_num

lemma upper_precision {c A α : ℝ} (hc : 0 < c) (ha : 0 < α) :
    ∀ᶠ K : ℕ in atTop,
      (4*c+10+A*(K:ℝ)^(1-α))*K*(log K+1)^2 ≤ c*(K:ℝ)^2 := by
  have hh := ((log_square (by norm_num : (0:ℝ)<1)).const_mul (4*c+10)).add
    ((log_square ha).const_mul A)
  simp only [rpow_one,mul_zero,add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hc),eventually_ge_atTop 1] with K hk h1
  have hK : 0 < (K:ℝ) := by positivity
  have hu := mul_le_mul_of_nonneg_right hk.le (sq_nonneg (K:ℝ))
  rw [rpow_sub hK,rpow_one]
  apply le_trans _ hu
  exact le_of_eq (by field_simp; ring)

lemma absorb_log {δ c x k : ℝ} (hc : 0 < c) (hk : 1 ≤ k)
    (hd : 1 ≤ δ*(log k+1)) (h : x*(log k+1)^2 ≤ c*k^2) :
    x*(log k+1) ≤ c*δ*k^2 := by
  apply le_of_mul_le_mul_right _ (by linarith [log_nonneg hk] : 0 < log k+1)
  linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ c*k^2 by positivity)]

theorem lower_precision {f : ℕ → ℕ} {c : ℝ}
    (hc : 0 < c) (hf : LinearLower f c) :
    ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 1 ≤ δ*(log (layer c n)+1) →
      mainTerm c (layer c n) ≤ log (sets n f).card + c*δ*(layer c n:ℝ)^2 := by
  obtain ⟨γ,hg,hg',hh⟩ := lower_envelope hf
  have ht := (log_square hg).const_mul (20*c+20)
  rw [mul_zero] at ht
  have hK := layer_limit hc
  filter_upwards [hK.eventually hh,hK.eventually (cutoff_bounds hg'
      (show 0 < min 1 (c/2) by positivity)),
    hK.eventually (small_slack hg hc zero_lt_one),
    hK.eventually (ht.eventually (gt_mem_nhds hc)),
    (tendsto_natCast_atTop_atTop.comp hK).eventually (eventually_ge_atTop (max 2 (3*c)))]
    with n hf' hcut hsl herr hk
  let K := layer c n
  obtain ⟨h2,h3⟩ := max_le_iff.mp (show max 2 (3*c) ≤ (K:ℝ) from hk)
  obtain ⟨hl,hu,hlo,hp⟩ := hcut
  obtain ⟨hs,ht,hm,_⟩ := hsl
  obtain ⟨hn,hn'⟩ := layer_bracket hc n
  have hsize : (n:ℝ) ≤ (K:ℝ)^4 := by
    have h := pow_le_pow_left₀ (show 0 ≤ (K:ℝ)+1 by positivity)
      (show (K:ℝ)+1 ≤ 2*K by linarith) 3
    linarith [mul_le_mul_of_nonneg_left h hc.le,
      mul_le_mul_of_nonneg_right h3 (pow_nonneg (Nat.cast_nonneg (α:=ℝ) K) 3),
      show 0 ≤ c*(K:ℝ)^3 by positivity]
  intro δ hd
  apply (lower_scale hc h2 hl hu hs ht hlo hm hp hf' hn hsize).trans
  apply add_le_add_left
  apply absorb_log hc (by linarith : 1 ≤ (K:ℝ)) hd
  apply le_trans _ (mul_le_mul_of_nonneg_right herr.le (sq_nonneg (K:ℝ)))
  unfold slack K
  rw [rpow_neg (Nat.cast_nonneg _)]
  exact le_of_eq (by rw [div_eq_mul_inv]; ring)

end RulerInterval
#print axioms RulerInterval.lower_precision
#print axioms RulerInterval.upper_precision
