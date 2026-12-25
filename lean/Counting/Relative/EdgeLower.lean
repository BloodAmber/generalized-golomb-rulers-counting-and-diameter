import Counting.Relative.EdgePadding

noncomputable section
namespace RulerInterval.Relative.Fine
open Real Filter LMTransfer LMScale

/-- The bound is simultaneous in the span, with no upper cutoff. -/
theorem all_span_lower : ∀ᶠ m : ℕ in atTop, ∀ S x : ℕ,
    firstSpan (m+1) ≤ S → atSize (m+1) S x →
    0 < x ∧ leading m - 120*(m:ℝ)^((37:ℝ)/40) ≤ log x := by
  obtain ⟨B,hB⟩ := exists_nat_gt (exp 12000000)
  let N := B+30
  filter_upwards [eventually_ge_atTop (N*(N+1))] with m h
  intro S x hs hx
  obtain ⟨K,t,ht,hm⟩ := layer_exists m
  have hNK : N ≤ K := by
    by_contra! hh
    have : (K+1)*(K+2) ≤ N*(N+1) := Nat.mul_le_mul hh (Nat.succ_le_succ hh)
    have : (K+1)*(K+2) = K*(K+1)+2*K+2 := by ring
    omega
  have hk : 30 ≤ K := by unfold N at hNK; omega
  have hl : 12000000 ≤ log K := (le_log_iff_exp_le (by positivity)).mpr
    (hB.le.trans (Nat.cast_le.mpr (by unfold N at hNK; omega)))
  have hz := (edge_padding hm ((first_lower hm).trans hs)).trans (size_bracket hx).2
  obtain ⟨hp,hgap⟩ := spacious_entropy ht hz hk hl
  refine ⟨Nat.cast_pos.mp hp, ?_⟩
  have hb := base_large K hl
  have hx1 : 1 ≤ base K := by nlinarith
  have h3 : 10*K*(log K+1) ≤ 20*base K^222 := by
    have hh : log K+1 ≤ 2*base K := by nlinarith
    calc
      _ ≤ 10*K*(2*base K) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 20*base K^121 := by rw [← base_pow K (by omega)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by decide)) (by norm_num)
  have h4 := scale_power (show 0 < K by omega) (show K^2 ≤ 2*m by
    rw [hm]; have : K^2+1 ≤ K*(K+1) := by nlinarith
    omega)
  linarith [(abs_le.mp (denom_bounds hk ht hm)).1]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.all_span_lower
