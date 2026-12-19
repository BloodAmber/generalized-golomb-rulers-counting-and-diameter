import Counting.LowerBounds.LayerGeometric

noncomputable section
namespace RulerInterval.Layers
open Finset Shannon
variable {T R N L : ℕ} {q : ℕ → ℝ}

open Real Filter
open scoped Topology
variable {a : ℝ}

lemma term_limit (ha : 0 < a) (j : ℕ) :
    Tendsto (fun N => lowerTerm a N j) atTop
      (𝓝 (exp (-(a*((j:ℝ)+1)))/((j:ℝ)+1)^2)) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (exp_pos (-(a*((j:ℝ)+1)))).le (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  have hu := ht.comp (tendsto_add_atTop_nat 1)
  simpa [lowerTerm,Function.comp_def] using
    (((hu.const_mul 2).const_sub (exp (-(a*((j:ℝ)+1))))).div_const (((j:ℝ)+1)^2))

theorem grid_lower {b : ℝ} (hb : b < π^2/6) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ N : ℕ in atTop, b < score N a (gridTail N a) := by
  have hz : HasSum (fun j : ℕ => (1:ℝ)/((j:ℝ)+1)^2) (π^2/6) := by
    have ht := (hasSum_nat_add_iff (f:=fun j : ℕ => (1:ℝ)/(j:ℝ)^2)
      (g:=π^2/6) 1).mpr (by simpa using hasSum_zeta_two)
    simpa using ht
  obtain ⟨m,hm⟩ := (hz.tendsto_sum_nat.eventually (lt_mem_nhds hb)).exists
  let f (a : ℝ) (j : ℕ) := exp (-(a*((j:ℝ)+1)))/((j:ℝ)+1)^2
  have hc : Continuous (fun a => ∑ j ∈ range m, f a j) := by
    unfold f
    fun_prop (disch := positivity)
  have h0 : b < ∑ j ∈ range m, f 0 j := by simpa [f] using hm
  filter_upwards [self_mem_nhdsWithin,
    (hc.continuousWithinAt (s:=Set.Ioi 0)).eventually (lt_mem_nhds h0)] with a ha h
  have ht : Tendsto (fun N => ∑ j ∈ range m, lowerTerm a N j) atTop
      (𝓝 (∑ j ∈ range m, f a j)) :=
    tendsto_finset_sum _ fun j _ => term_limit ha j
  filter_upwards [ht.eventually (lt_mem_nhds h)] with N hN
  exact lt_of_lt_of_le hN (lower_sum ha N m)

end RulerInterval.Layers
#print axioms RulerInterval.Layers.grid_lower
