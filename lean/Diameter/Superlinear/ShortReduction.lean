import Diameter.Superlinear.LongBreach
import Diameter.Superlinear.AllSizesReduction

open Classical ExactRuler Filter RulerScaling Adjacency Finset Real Greedy
namespace Superlinear
noncomputable section

def shortDistance (f : ℕ → ℕ) (p c : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → e < 1 → ∃ a : ℝ, 0 < a ∧
    ∀ᶠ n : ℕ in atTop, ∀ v, Usable f n v →
      let m := stock f n v
      let b := fun i => (m i:ℝ)
      let W := c*(n:ℝ)^p
      PeakBound n b ((1+e)*W) ((p-1)/4) →
      ∀ d : ℕ, n+2 ≤ d → d < 2*(n+2) →
        (((candidates f n v).filter (fun g => decide
          (shortCost (n+2) b (d-(n+2)) + e/2*W < (fullWindows d g:ℝ)))).map
          (WordMass.stationaryMass (n+1) m)).sum ≤ exp (-(a*(n:ℝ)^p))

theorem single_of_short {f : ℕ → ℕ} {p c : ℝ} (hc : 0 < c)
    (h : shortDistance f p c) : singleDistance f p c := by
  intro e he hs
  obtain ⟨a,ha,hh⟩ := h e he hs
  obtain ⟨l,hl,hu⟩ := long_breach he
  refine ⟨min a (l*c),lt_min ha (by positivity),?_⟩
  filter_upwards [hh,eventually_ge_atTop 1] with n hn h1
  intro v hv m b W q d hd
  obtain ⟨hd1,_⟩ := mem_Icc.mp hd
  rcases lt_or_ge d (2*(n+2)) with hlt|hle
  · have heq : ∀ g, breach n b e W g d ↔
        shortCost (n+2) b (d-(n+2)) + e/2*W < (fullWindows d g:ℝ) := by
      intro g
      simp [breach,hlt,not_le.mpr hlt]
    simp only [heq]
    refine (hn v hv q d hd1 hlt).trans ?_
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))
  · have hw : 0 < W := by unfold W; positivity
    refine (hu f n v d W _ hw hle q).trans ?_
    apply exp_le_exp.mpr
    apply neg_le_neg
    calc
      _ ≤ l*c*(n:ℝ)^p := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = l*W := by unfold W; ring

theorem rare_of_short {f : ℕ → ℕ} {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Growth f p c) (h : shortDistance f p c) : ∃ a, 0 < a ∧ strongRare f p a :=
  rare_of_single hp hc hf (single_of_short hc h)

end
end Superlinear
#print axioms Superlinear.rare_of_short
