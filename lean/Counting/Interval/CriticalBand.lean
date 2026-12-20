import Counting.LowerBounds.DeletionCut
import Counting.Interval.MarkTiltBound

noncomputable section
namespace RulerInterval.Critical
open Finset Real Filter Layers.Scale Deletion MarkTilt Soft
open scoped Topology
variable {f : ℕ → ℕ} {r s c a t β : ℝ} {K n x : ℕ}

def Profile (f : ℕ → ℕ) (s : ℝ) :=
  Tendsto (fun i : ℕ => ((f i:ℝ)-i)*(log i)^2/i) atTop (𝓝 s)

def factor (r : ℝ) (K : ℕ) := 1+r/(log K)^2

lemma factor_limit (r : ℝ) : Tendsto (factor r) atTop (𝓝 1) := by
  simpa [factor,div_eq_mul_inv] using
    (((log_limit.inv_tendsto_atTop.pow 2).const_mul r).const_add 1)

lemma floor_log :
    Tendsto (fun K : ℕ => log (unit 2 K/2)/log K) atTop (𝓝 1) := by
  have h : Tendsto (fun K : ℕ => log (log K)/log K) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp log_limit
  have ht := ((h.const_mul 2).const_sub 1).sub (log_limit.inv_tendsto_atTop.const_mul (log 2))
  simp only [mul_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [positive] with K hk
  obtain ⟨hp,hl⟩ := hk
  rw [unit,log_div (by positivity) (by norm_num),log_div hp.ne' (by positivity),log_pow]
  push_cast
  field_simp

lemma Profile.band (hf : Profile f s) (hr : s < r) :
    ∀ᶠ K in atTop, ∀ i ≥ threshold K, i ≤ K →
      (f i:ℝ) ≤ factor r K*i := by
  obtain ⟨u,hu,hv⟩ := exists_between hr
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.eventually (gt_mem_nhds hu))
  have ht := (floor_log.pow 2).const_mul r
  rw [one_pow,mul_one] at ht
  filter_upwards [threshold_bounds,threshold_limit.eventually (eventually_ge_atTop N),
    ht.eventually (lt_mem_nhds hv),positive,(unit_limit 2).eventually (eventually_gt_atTop 2)]
    with K hb hn hh hk hx
  intro i hi hi'
  have hl := hk.2
  have h1 : unit 2 K/2 ≤ (i:ℝ) := hb.1.trans (Nat.cast_le.mpr hi)
  have hp : 0 < (i:ℝ) := by linarith
  have hy : 0 < log i := log_pos (by linarith)
  have ha : u ≤ r*(log i/log K)^2 := by
    rcases le_total 0 r with h|h
    · exact le_trans (le_of_lt hh) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (div_nonneg (log_nonneg (by linarith)) hl.le)
        (div_le_div_of_nonneg_right (log_le_log (by linarith) h1) hl.le) 2) h)
    · have hm := pow_le_pow_left₀ (div_nonneg hy.le hl.le)
        (div_le_one_of_le₀ (log_le_log hp (Nat.cast_le.mpr hi')) hl.le) 2
      simpa using hv.le.trans (show r ≤ _ from by
        simpa using mul_le_mul_of_nonpos_left hm h)
  have hm : ((f i:ℝ)-i)*(log i)^2/i ≤ r*(log i/log K)^2 := (le_of_lt (hN i (hn.trans hi))).trans ha
  rw [div_le_iff₀ hp,div_pow,← mul_div_assoc,mul_div_right_comm r] at hm
  unfold factor
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hy)
  linarith only [hm]

end RulerInterval.Critical
#print axioms RulerInterval.Critical.Profile.band
