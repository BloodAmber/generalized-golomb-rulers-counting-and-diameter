import Probability.Markov.PastWindow

noncomputable section
namespace Marks
open Classical Filter Topology RulerMixing RulerWindowTV Rounding LMScale

theorem distant_past_windows {C : ℝ} (hc : 0 < C)
    (pick : ℕ → Rule) (hp : ∀ m, ∀ A ∈ rulers m, pick m A ∈ A)
    (r : ℕ → ℕ) (hrm : ∀ m, r m ≤ m)
    (hr0 : ∀ᶠ m : ℕ in atTop, 1 ≤ r m)
    (hr : Tendsto (fun m => (r m:ℝ)/(m:ℝ)^((3:ℝ)/40)) atTop (𝓝 0)) :
    Tendsto (fun m =>
      tv (jointPast (hrm m) (uniformWords (sample m (pick m))) (separation C m))
        (independentPast (hrm m) (uniformWords (sample m (pick m)))
          (target (index m) (r m)) (separation C m))) atTop (𝓝 0) := by
  obtain ⟨hb,ht,_⟩ := uniform_ruler_windows hc pick hp r hrm hr
  refine squeeze_zero' (Eventually.of_forall fun m => tv_nonneg _ _) ?_ ht
  filter_upwards [hb,optimal_ruler_count,hr0] with m hm hm' hpos
  have hn : (rulers m).Nonempty := Set.nonempty_of_ncard_ne_zero hm'.2.1.ne'
  obtain ⟨A,ha⟩ := hn
  obtain ⟨x,hx,_⟩ := hm.surjOn ha
  have hs : (sample m (pick m)).Nonempty := ⟨x,hx⟩
  have hq : IsProb (target (index m) (r m)) := by
    cases he : r m with
    | zero => omega
    | succ n => exact rounded_prob _ _
  exact joint_past_bound (hrm m) (words_prob hs) hq _

end Marks
#print axioms Marks.distant_past_windows
