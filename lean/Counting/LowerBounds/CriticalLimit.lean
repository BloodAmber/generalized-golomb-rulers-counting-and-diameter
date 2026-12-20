import Counting.LowerBounds.CriticalLower

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}

theorem coefficient (hf : Tendsto (fun i : ℕ => ((f i:ℝ)-i)*(log i)^2/i) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ => let K := layer 1 n
      (log (sets n f).card - (K:ℝ)^2/2*(log K-1/2))/((K:ℝ)^2/log K))
      atTop (𝓝 (π^2/6+s/6)) := by
  suffices H : Tendsto (value f) atTop (𝓝 (π^2/6+s/6)) by
    unfold value mainTerm at H
    simpa using H
  apply tendsto_order.2
  refine ⟨fun _ ht => Profile.lower hf ht,?_⟩
  intro v hv
  obtain ⟨u,hu,hu'⟩ := exists_between hv
  filter_upwards [upper hf hu,(layer_limit one_pos).eventually positive] with n h hk
  refine lt_of_le_of_lt ?_ hu'
  have hp := hk.1
  have hy := hk.2
  unfold value
  dsimp only
  rw [div_le_iff₀ (by positivity)]
  linarith

end RulerInterval.Critical
#print axioms RulerInterval.Critical.coefficient
