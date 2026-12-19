import Counting.LowerBounds.LayerLiminf

noncomputable section
namespace RulerInterval.Layers.Scale
open Finset Real Filter
open scoped Topology
variable {a b : ℝ} {N K : ℕ} {q : ℕ → ℝ}

open Greedy

theorem third_limit : Tendsto normalized atTop (𝓝 (π^2/6)) := by
  apply tendsto_order.2
  refine ⟨fun _ ht => third_lower ht,?_⟩
  intro t ht
  have hm := ((log_limit.inv_tendsto_atTop.const_mul (36+π^2/2)).const_add (π^2/6))
  rw [mul_zero,add_zero] at hm
  have hh := layer_limit one_pos
  filter_upwards [Soft.third_bounds,hh.eventually positive,
    hh.eventually (hm.eventually (gt_mem_nhds ht))] with n hb hk hu
  let K := layer 1 n
  have hK : 0 < (K:ℝ) := hk.1
  have hL : 0 < log K := hk.2
  have he : (π^2/6 + (36+π^2/2)*(log K)⁻¹)*((K:ℝ)^2/log K) =
      π^2/6*((K:ℝ)^2/log K) + (36+π^2/2)*((K:ℝ)^2/(log K)^2) := by ring
  apply lt_of_le_of_lt _ hu
  apply (div_le_iff₀ (by positivity : 0 < (K:ℝ)^2/log K)).mpr
  exact hb.2.trans_eq he.symm

theorem count_third_term :
    Tendsto (fun n : ℕ => let K := layer 1 n
      (log (sets n lmCap).card - (K:ℝ)^2/2*(log K-1/2))/((K:ℝ)^2/log K))
      atTop (𝓝 (π^2/6)) := by
  have h := third_limit
  unfold normalized mainTerm at h
  simpa using h

end RulerInterval.Layers.Scale
#print axioms RulerInterval.Layers.Scale.count_third_term
