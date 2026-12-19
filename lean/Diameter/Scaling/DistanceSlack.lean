import Diameter.Scaling.UniformSlack

open Real Filter Topology
namespace RulerScaling
noncomputable section

/-- Uniform headroom in the stationary short-window cost and the
two-candidate long-distance budget. -/
theorem distance_slack {p c : ℝ} {f : ℕ → ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => f i / (i:ℝ)^p) atTop (𝓝 c)) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ b, ThickLayer n f b →
      (∀ i, 1 ≤ i → i ≤ n+1 → 0 ≤ b i) →
      let W := c*(n:ℝ)^p
      PeakBound n b ((1+e)*W) ((p-1)/4) ∧
      (∀ u, shortCost (n+2) b u + e*W ≤ f (n+2+u)) ∧
      (∀ d, 2*(n+2) ≤ d → 2*((1+e)*W) + e*W ≤ f d) := by
  obtain ⟨e,he,hs,h1,h2,h3⟩ := slack_constants hp
  refine ⟨e,he,hs,?_⟩
  filter_upwards [uniform_peak hp hc hf he hs, band_growth hp hc hf,
    lower_growth hp hc hf he hs, eventually_ge_atTop 8] with n hq hband hl hn
  intro b h hb W
  have hw : 0 ≤ W := by unfold W; positivity
  have hv : 0 ≤ (1+e)*W := by positivity
  have q := hq b h
  rw [mul_assoc] at q
  refine ⟨q,?_,?_⟩
  · intro u
    by_cases hu : 8*u ≤ n
    · have low := hband b h.toLayerData e hs
      simp only [mul_assoc (1+e) c] at low
      have save := q.saving hb hn (by positivity : 0 ≤ (1/2:ℝ)^p/4) hv
        (by linarith) low hu
      have bound := hl (n+2+u) (by omega) 1 (by norm_num) (by push_cast; linarith)
      rw [Real.one_rpow,mul_one] at bound
      change shortCost (n+2) b u ≤ (1-gain p)*((1+e)*W) at save
      refine le_trans ?_ bound
      change _ ≤ (1-e)*W
      linarith [mul_le_mul_of_nonneg_right h1 hw]
    · have hh : (n:ℝ) < 8*u := by exact_mod_cast (lt_of_not_ge hu)
      refine le_trans ?_ (hl (n+2+u) (by omega) (9/8) (by norm_num) (by push_cast; linarith))
      change _ ≤ (1-e)*(9/8:ℝ)^p*W
      have base : shortCost (n+2) b u ≤ (1+e)*W := q.basic hb hv u
      linarith [mul_le_mul_of_nonneg_right h2 hw]
  · intro d hd
    have hh : 2*(n:ℝ) ≤ d := by exact_mod_cast (show 2*n ≤ d by omega)
    refine le_trans ?_ (hl d (by omega) 2 (by norm_num) hh)
    change _ ≤ (1-e)*(2:ℝ)^p*W
    linarith [mul_le_mul_of_nonneg_right h3 hw]

end
end RulerScaling
#print axioms RulerScaling.distance_slack
