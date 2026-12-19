import Probability.Windows.IntervalProbability

namespace RulerInterval
open Filter Topology Finset MeasureTheory Marks
noncomputable section

def orthant (r : ℕ) := {x : Fin r → ℝ | ∀ i, 0 ≤ x i}

private theorem extend_test {r : ℕ} {u : (Fin (r+1) → ℝ) → ℝ}
    (hf : ContinuousOn u (orthant (r+1))) {M : ℝ}
    (hb : ∀ y ∈ orthant (r+1), |u y| ≤ M) :
    ∃ v, Continuous v ∧ (∀ y, |v y| ≤ M) ∧
      (∀ y ∈ orthant (r+1), v y = u y) ∧
      (∫ y, v y ∂chain r) = ∫ y, u y ∂chain r := by
  let p := fun x : Fin (r+1) → ℝ => fun i => max 0 (x i)
  have hpc : Continuous p := continuous_pi fun i => continuous_const.max (continuous_apply i)
  have hpm (x) : p x ∈ orthant (r+1) := fun i => le_max_left _ _
  let v := u ∘ p
  have hv : Continuous v := hf.comp_continuous hpc hpm
  have eq (x) (hx : x ∈ orthant (r+1)) : v x = u x :=
    congrArg u (funext fun i => max_eq_right (hx i))
  have hi : (∫ y, v y ∂chain r) = ∫ y, u y ∂chain r := by
    apply integral_congr_ae
    filter_upwards [(chain_law r).support] with y hy
    exact eq y (fun i => (hy i).1.le)
  exact ⟨v,hv,fun y => hb _ (hpm y),eq,hi⟩

theorem orthant_probability {c ε : ℝ} {f : ℕ → ℕ}
    (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (r : ℕ) {u : (Fin (r+1) → ℝ) → ℝ} (hf : ContinuousOn u (orthant (r+1)))
    {M : ℝ} (hp : 0 < M) (hb : ∀ y ∈ orthant (r+1), |u y| ≤ M) (he : 0 < ε) :
    let P := fun n => ((windowExceptions n f c ε u (∫ y, u y ∂chain r)).card:ℝ)/(sets n f).card
    Tendsto P atTop (𝓝 0) ∧ ∃ a : ℝ, 0 < a ∧
      ∀ᶠ n : ℕ in atTop, P n ≤ 3*Real.exp (-a*(layer c n:ℝ)^2) := by
  obtain ⟨v,hv,hv',eq,hi⟩ := extend_test hf hb
  have hs (K : ℕ) : scaled K v = scaled K u := by
    funext w
    exact eq _ (fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have h := window_probability hc hl hu r hv hp hv' he
  simp only [windowExceptions,hi,average,hs] at h ⊢
  exact h

theorem optimal_orthant (r : ℕ) {u : (Fin (r+1) → ℝ) → ℝ}
    (hf : ContinuousOn u (orthant (r+1))) {M : ℝ} (hp : 0 < M)
    (hb : ∀ y ∈ orthant (r+1), |u y| ≤ M) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m in atTop, ∃ hrm : r+1 ≤ m,
      ∀ pick : Rule, (∀ A ∈ rulers m, pick A ∈ A) →
      let S := sample m pick
      ((S.filter (fun x => ε < |LMScale.empirical hrm (avgTest m (index m) u) x -
        ∫ y, u y ∂chain r|)).card:ℝ) ≤ 2*(S.card*Real.exp (-(c*m))) := by
  obtain ⟨v,hv,hv',eq,hi⟩ := extend_test hf hb
  have hs (m K : ℕ) : avgTest m K v = avgTest m K u := by
    funext w
    exact eq _ (fun i => by unfold scaledGap; positivity)
  simpa only [hs,hi] using continuous_test r hv hp hv' he

end
end RulerInterval
#print axioms RulerInterval.orthant_probability


#print axioms RulerInterval.optimal_orthant
