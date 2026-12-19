import Probability.Windows.WindowDeviation
import Probability.Markov.SeedStep

namespace RulerInterval
open Real Filter Topology Finset MeasureTheory Marks Classical
noncomputable section

/-- Theorem 2, empirical windows of a uniformly chosen interval ruler.
The argument r denotes one less than the window length. The exceptional
family includes every set with fewer than r+1 gaps. -/
theorem interval_windows {c ε : ℝ} {f : ℕ → ℕ}
    (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (r : ℕ) {u : (Fin (r+1) → ℝ) → ℝ} (hf : Continuous u)
    {M : ℝ} (hp : 0 < M) (hb : ∀ y, |u y| ≤ M) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      ((windowExceptions n f c ε u (∫ y, u y ∂chain r)).card:ℝ) ≤
        3*((sets n f).card*exp (-a*(layer c n:ℝ)^2)) := by
  let v := fun y => M⁻¹*u y
  have hv : Continuous v := continuous_const.mul hf
  have hv' (y) : |v y| ≤ 1 := by
    rw [show v y = _ from (rfl : v y = M⁻¹*u y),abs_mul,abs_of_pos (inv_pos.mpr hp),
      inv_mul_le_iff₀ hp,mul_one]
    exact hb y
  obtain ⟨a,ha,hh⟩ := two_sided hc hl hu (by omega) (chain_law r) hv hv'
    (mul_pos (inv_pos.mpr hp) he)
  refine ⟨a,ha,?_⟩
  filter_upwards [hh] with n hn
  apply le_trans _ hn
  apply Nat.cast_le.mpr
  apply card_le_card
  intro A hA
  obtain ⟨hm,hbad⟩ := mem_filter.mp hA
  apply mem_filter.mpr
  refine ⟨hm,hbad.imp_right ?_⟩
  unfold v
  rw [average_mul,integral_const_mul,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hp)]
  exact fun h => mul_lt_mul_of_pos_left h (inv_pos.mpr hp)

end
end RulerInterval
#print axioms RulerInterval.interval_windows
#print axioms RulerInterval.gap_limit
#print axioms RulerInterval.linear_count
