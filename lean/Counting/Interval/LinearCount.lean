import Counting.LowerBounds.LowerScale
import Counting.LowerBounds.LowerParameters
import Counting.Interval.IntervalLayer

namespace RulerInterval
open Real Filter

theorem interval_lower_K {f : ℕ → ℕ} {c ε : ℝ}
    (hc : 0 < c) (hf : LinearLower f c) (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, c*(K:ℝ)^3/3 ≤ n → (n:ℝ) ≤ c*((K:ℝ)+1)^3/3 →
      mainTerm c K ≤ log (sets n f).card + ε*(K:ℝ)^2 := by
  obtain ⟨γ,hg,hg',hh⟩ := lower_envelope hf
  filter_upwards [hh,cutoff_bounds hg' (show 0 < min 1 (c/2) by positivity),
    small_slack hg hc he,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max 2 (3*c)))]
    with K hf' hcut hsl hk
  obtain ⟨h2,h3⟩ := max_le_iff.mp (show max 2 (3*c) ≤ (K:ℝ) from hk)
  obtain ⟨hl,hu,hlo,hp⟩ := hcut
  obtain ⟨hs,ht,hm,herr⟩ := hsl
  intro n hn hn'
  have hsize : (n:ℝ) ≤ (K:ℝ)^4 := by
    have h := pow_le_pow_left₀ (show 0 ≤ (K:ℝ)+1 by positivity)
      (show (K:ℝ)+1 ≤ 2*K by linarith) 3
    linarith [mul_le_mul_of_nonneg_left h hc.le,
      mul_le_mul_of_nonneg_right h3 (pow_nonneg (Nat.cast_nonneg (α:=ℝ) K) 3),
      show 0 ≤ c*(K:ℝ)^3 by positivity]
  apply (lower_scale hc h2 hl hu hs ht hlo hm hp hf' hn hsize).trans
  linarith [mul_le_mul_of_nonneg_right herr (sq_nonneg (K:ℝ))]

/-- Theorem 1 for arbitrary integer capacities with a power saving on both sides.
No monotonicity, positivity at small distances or uniformity in the capacity is assumed. -/
theorem linear_count {f : ℕ → ℕ} {c ε : ℝ}
    (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      |log (sets n f).card - mainTerm c (layer c n)| ≤ ε*(layer c n:ℝ)^2 := by
  filter_upwards [(layer_limit hc).eventually (interval_lower_K hc hl he),
    (layer_limit hc).eventually (interval_upper_K hc hu he)] with n ha hb
  obtain ⟨h1,h2⟩ := layer_bracket hc n
  rw [abs_le]
  constructor <;> linarith [ha n h1 h2,hb n h2]

end RulerInterval
#print axioms RulerInterval.interval_lower_K
#print axioms RulerInterval.linear_count
