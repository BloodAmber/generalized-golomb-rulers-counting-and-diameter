import Probability.Windows.WindowIdentity
import Probability.Markov.StationaryChain

namespace RulerInterval
open Classical Filter Topology Finset Real MeasureTheory Marks
noncomputable section

variable {c ε : ℝ} {f : ℕ → ℕ}

lemma sets_pos (n : ℕ) (f : ℕ → ℕ) : 0 < ((sets n f).card:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨∅,by simp [sets,sorted,differences]⟩)

lemma exp_limit (hc : 0 < c) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => exp (-a*(layer c n:ℝ)^2)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => a*(layer c n:ℝ)^2) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp (layer_limit hc))).const_mul_atTop ha
  simpa [Function.comp_def,neg_mul,exp_neg] using (tendsto_exp_atTop.comp ht).inv_tendsto_atTop

theorem gap_probability (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (he : 0 < ε) :
    Tendsto (fun n => ((gapExceptions n f c ε).card:ℝ)/(sets n f).card) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _
    (exp_limit hc (show 0 < ε*c/4 by positivity))
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (layer_limit hc))
  filter_upwards [gap_limit hc hl hu he,ht.eventually (eventually_ge_atTop 1)] with n hn hk
  rw [div_le_iff₀' (sets_pos n f)]
  apply hn.trans
  apply mul_le_mul_of_nonneg_left _ (sets_pos n f).le
  rw [exp_le_exp,neg_mul,neg_mul]
  apply neg_le_neg
  exact le_mul_of_one_le_right (by positivity) hk

theorem window_probability (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (r : ℕ) {u : (Fin (r+1) → ℝ) → ℝ} (hf : Continuous u)
    {M : ℝ} (hp : 0 < M) (hb : ∀ y, |u y| ≤ M) (he : 0 < ε) :
    let P := fun n => ((windowExceptions n f c ε u (∫ y, u y ∂chain r)).card:ℝ)/(sets n f).card
    Tendsto P atTop (𝓝 0) ∧ ∃ a : ℝ, 0 < a ∧
      ∀ᶠ n : ℕ in atTop, P n ≤ 3*exp (-a*(layer c n:ℝ)^2) := by
  intro P
  obtain ⟨a,ha,h⟩ := interval_windows hc hl hu r hf hp hb he
  have hh : ∀ᶠ n : ℕ in atTop, P n ≤ 3*exp (-a*(layer c n:ℝ)^2) := by
    filter_upwards [h] with n hn
    unfold P
    rw [div_le_iff₀ (sets_pos n f)]
    exact hn.trans_eq (by ring)
  refine ⟨?_,a,ha,hh⟩
  have ht := (exp_limit hc ha).const_mul 3
  rw [mul_zero] at ht
  exact squeeze_zero' (Eventually.of_forall fun n => by unfold P; positivity) hh ht

end
end RulerInterval
#print axioms RulerInterval.window_probability
#print axioms RulerInterval.gap_probability
#print axioms Marks.stationary
