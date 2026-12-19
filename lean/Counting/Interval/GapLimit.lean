import Counting.LowerBounds.GapCeiling

namespace RulerInterval
open Real Filter Finset
noncomputable section

def gapExceptions (n : ℕ) (f : ℕ → ℕ) (c ε : ℝ) :=
  let N := c*(layer c n:ℝ)^2/2
  (sets n f).filter (fun A => ε*N < |(gaps A:ℝ)-N|)

/-- Quantitative gap count in Theorem 2. The estimate applies to the uniform
measure on actual subsets, including the empty set and singletons. -/
theorem gap_limit {c ε : ℝ} {f : ℕ → ℕ}
    (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((gapExceptions n f c ε).card:ℝ) ≤ (sets n f).card *
      exp (-(ε*c/4)*(layer c n:ℝ)^2*log (layer c n)) := by
  let a := ε*c/2
  have ha : 0 < a := by unfold a; positivity
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (layer_limit hc))
  filter_upwards [gap_upper hc hu ha,deficit_bound hc hl hu,
    ht.eventually (eventually_ge_atTop ((4*c+2)/(a/2)))] with n h1 h2 h3
  let K := layer c n
  have hs : gapExceptions n f c ε ⊆ smallSets n f ((c/2-a)*(K:ℝ)^2) := by
    intro A hA
    obtain ⟨hm,h⟩ := mem_filter.mp hA
    apply mem_filter.mpr
    refine ⟨hm,?_⟩
    have hh := h1 A hm
    change ε*(c*(K:ℝ)^2/2) < |(gaps A:ℝ)-c*(K:ℝ)^2/2| at h
    change (gaps A:ℝ) ≤ (c/2+a)*(K:ℝ)^2 at hh
    unfold a at *
    rcases lt_abs.mp h with h|h <;> linarith
  apply le_trans (Nat.cast_le.mpr (card_le_card hs))
  apply (h2 a).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [exp_le_exp]
  change (4*c+2)/(a/2) ≤ log (layer c n) at h3
  rw [div_le_iff₀ (half_pos ha)] at h3
  unfold a at *
  linarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (layer c n:ℝ))]

end
end RulerInterval
#print axioms RulerInterval.gap_limit
