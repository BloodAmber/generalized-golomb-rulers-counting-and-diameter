import Counting.Interval.CriticalUpper
import Counting.LowerBounds.DeletionRate

noncomputable section
namespace RulerInterval.Critical
open Finset Real Filter Layers.Scale Deletion MarkTilt Soft
open scoped Topology
variable {f : ℕ → ℕ} {r s c a t β : ℝ} {K n x : ℕ}

def rounded (s : ℝ) (i : ℕ) := ⌊factor s i*i⌋₊

lemma rounded_profile (s : ℝ) : Profile (rounded s) s := by
  have hh : Tendsto (fun i : ℕ => (log i)^2/(i:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := hh.const_sub s
  rw [sub_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [positive] with i hi
    obtain ⟨hp,hl⟩ := hi
    have h : factor s i*i < (rounded s i:ℝ)+1 := Nat.lt_floor_add_one _
    rw [factor,add_mul,one_mul,div_mul_eq_mul_div] at h
    have hu := (div_lt_iff₀ (sq_pos_of_pos hl)).mp (lt_sub_iff_add_lt'.mpr h)
    rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith
  · filter_upwards [positive,(factor_limit s).eventually (lt_mem_nhds zero_lt_one)] with i hi hs
    obtain ⟨hp,hl⟩ := hi
    have h : (rounded s i:ℝ) ≤ factor s i*i := Nat.floor_le (mul_nonneg hs.le hp.le)
    rw [factor,add_mul,one_mul,div_mul_eq_mul_div] at h
    have hu := (le_div_iff₀ (sq_pos_of_pos hl)).mp (sub_le_iff_le_add'.mpr h)
    exact (div_le_iff₀ hp).mpr hu

theorem Profile.loss (hf : Profile f s) {v : ℝ} (hv : v < -s/6) :
    ∀ᶠ n in atTop, (sets n f).card ≤
      ((sets n Greedy.lmCap).card:ℝ)*exp (-v*size (layer 1 n)) := by
  obtain ⟨u,hu,hu'⟩ := exists_between (show π^2/6+s/6 < π^2/6-v by linarith)
  filter_upwards [upper hf hu,third_limit.eventually (lt_mem_nhds
    (show u+v < π^2/6 by linarith)),(layer_limit one_pos).eventually positive] with n hn ht hp
  let K := layer 1 n
  have hz := positive_count n Greedy.lmCap
  have hy := positive_count n f
  have hx : 0 < size K := div_pos (sq_pos_of_pos hp.1) hp.2
  change u+v < (log (sets n Greedy.lmCap).card - mainTerm 1 K)/size K at ht
  change log (sets n f).card ≤ mainTerm 1 K + u*size K at hn
  rw [← exp_log hz,← exp_add,← log_le_iff_le_exp hy]
  change log (sets n f).card ≤ log (sets n Greedy.lmCap).card + -v*size K
  linarith [(lt_div_iff₀ hx).mp ht]

end RulerInterval.Critical
#print axioms RulerInterval.Critical.rounded_profile
#print axioms RulerInterval.Critical.Profile.loss
