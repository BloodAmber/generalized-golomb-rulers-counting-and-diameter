import Counting.Interval.CriticalBand

noncomputable section
namespace RulerInterval.Critical
open Finset Real Filter Layers.Scale Deletion MarkTilt Soft
open scoped Topology
variable {f : ℕ → ℕ} {r s c a t β : ℝ} {K n x : ℕ}

lemma Profile.far (hf : Profile f s) (hr : s < r) :
    ∀ᶠ K : ℕ in atTop, ∀ i ≥ K, (f i:ℝ) ≤ factor |r| K*i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.eventually (gt_mem_nhds hr))
  filter_upwards [eventually_ge_atTop N,positive] with K hn hk
  intro i hi
  have hp := hk.1.trans_le (Nat.cast_le.mpr hi)
  have hl := hk.2
  have h := (div_lt_iff₀ hp).mp (hN i (hn.trans hi))
  have hh := pow_le_pow_left₀ hl.le (log_le_log hk.1 (Nat.cast_le.mpr hi)) 2
  have hu := mul_le_mul_of_nonneg_right (le_abs_self r) hp.le
  unfold factor
  rw [add_mul,one_mul,← sub_le_iff_le_add',div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rcases le_total (f i:ℝ) i with he|he
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (sq_nonneg _)) (by positivity)
  exact (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr he)).trans (h.le.trans hu)

lemma Profile.small (hf : Profile f s) :
    ∀ᶠ K in atTop, ∀ i < threshold K, (f i:ℝ) ≤ 3*unit 2 K := by
  have h := hf.far (lt_add_one s)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and ((factor_limit |s+1|).eventually
    (gt_mem_nhds (by norm_num : (1:ℝ)<2))))
  filter_upwards [threshold_bounds,(unit_limit 2).eventually
    (eventually_ge_atTop (∑ i ∈ range N, (f i:ℝ)))] with K hb hx
  intro i hi
  have hu : (i:ℝ) ≤ unit 2 K := (Nat.cast_le.mpr hi.le).trans hb.2.1
  by_cases he : i < N
  · have hh := single_le_sum (f:=fun j => (f j:ℝ)) (fun _ _ => by positivity) (mem_range.mpr he)
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  have ht := (hN N le_rfl).1 i (by omega)
  linarith [mul_le_mul_of_nonneg_right (hN N le_rfl).2.le (Nat.cast_nonneg (α:=ℝ) i),
    Nat.cast_nonneg (α:=ℝ) i]

lemma short_fee (ha : 0 < a) (hk : 0 < (K:ℝ)) (hx : x ≤ K)
    (hu : 4 ≤ 4*a*K) (he : 4*a*K = log K + t) :
    fee a t n x ≤ 4*a*K+2 := by
  unfold fee
  split
  · have hh : H a x ≤ 2*K := by
      have h := exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ a*x by positivity))
      unfold H
      linarith [show exp (-(a*x))/a ≤ K from (div_le_iff₀ ha).mpr (by linarith),
        show (x:ℝ) ≤ K from Nat.cast_le.mpr hx]
    have hv : scaled a t x ≤ 2*exp (4*a*K) := by
      unfold scaled odds
      rw [he,exp_add,exp_log hk]
      have h := mul_le_mul_of_nonneg_left
        (exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ 4*a*x by positivity))) (H_pos ha x).le
      linarith [mul_le_mul_of_nonneg_left (show H a x * exp (-(4*a*x)) ≤ 2*K by linarith) (exp_pos t).le]
    rw [← exp_le_exp,exp_log (by linarith [pos ha t x]),exp_add]
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp 2) (exp_pos (4*a*K)).le,add_one_le_exp (4*a*K)]
  · linarith

end RulerInterval.Critical
#print axioms RulerInterval.Critical.short_fee
