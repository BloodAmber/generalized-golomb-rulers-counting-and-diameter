import Counting.Interval.CriticalBand

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}

def cap (f : ℕ → ℕ) (i : ℕ) := min (f i) i

lemma Profile.floor_bound (hf : Profile f s) (hs : s ≤ 0) (hr : r < s) :
    ∀ᶠ K in atTop, ∀ i ≥ Deletion.threshold K,
      (1+Layers.Scale.slack K)*factor r K*i < (cap f i:ℝ) := by
  obtain ⟨u,hu,hv⟩ := exists_between hr
  obtain ⟨v,hv',hw⟩ := exists_between hv
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.eventually (lt_mem_nhds hw))
  have ht := (floor_log.pow 2).const_mul u
  rw [one_pow,mul_one] at ht
  have hu' := log_limit.inv_tendsto_atTop.eventually (gt_mem_nhds (sub_pos.mpr hu))
  filter_upwards [Deletion.threshold_bounds,Deletion.threshold_limit.eventually (eventually_ge_atTop N),
    ht.eventually (gt_mem_nhds hv'),positive,(unit_limit 2).eventually (eventually_gt_atTop 2),hu'] with K hb hn hh hk hx hy
  intro i hi
  have hl := hk.2
  have h1 : unit 2 K/2 ≤ (i:ℝ) := hb.1.trans (Nat.cast_le.mpr hi)
  have hp : 0 < (i:ℝ) := by linarith
  have hz : 0 < log i := log_pos (by linarith)
  have ha : u*(log i/log K)^2 ≤ v := by
    exact le_trans (mul_le_mul_of_nonpos_left (pow_le_pow_left₀
      (div_nonneg (log_nonneg (by linarith)) hl.le)
      (div_le_div_of_nonneg_right (log_le_log (by linarith) h1) hl.le) 2)
      (by linarith : u ≤ 0)) (le_of_lt hh)
  have hm : u*(log i/log K)^2 ≤ ((f i:ℝ)-i)*(log i)^2/i :=
    ha.trans (le_of_lt (hN i (hn.trans hi)))
  rw [le_div_iff₀ hp,div_pow,← mul_div_assoc,mul_div_right_comm u] at hm
  have hle : factor u K*i ≤ (f i:ℝ) := by
    unfold factor
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hz)
    linarith only [hm]
  have hone (x : ℝ) (h : x ≤ 0) : factor x K ≤ 1 :=
    add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))
  have hf' : (1+Layers.Scale.slack K)*factor r K < factor u K := by
    have hx' := mul_le_of_le_one_right (show 0 ≤ Layers.Scale.slack K by unfold Layers.Scale.slack; positivity)
      (hone r (by linarith))
    rw [add_mul,one_mul]
    apply (add_le_add_left hx' _).trans_lt
    unfold factor Layers.Scale.slack
    change (log K)⁻¹ < u-r at hy
    rw [inv_eq_one_div,div_lt_iff₀ hl] at hy
    apply lt_of_mul_lt_mul_right _ (pow_pos hl 3).le
    simp only [add_mul,div_mul_eq_mul_div]
    field_simp
    rw [div_lt_div_iff_of_pos_right (sq_pos_of_pos hl)]
    linarith only [mul_lt_mul_of_pos_right hy (sq_pos_of_pos hl)]
  apply (mul_lt_mul_of_pos_right hf' hp).trans_le
  rw [cap,Nat.cast_min]
  exact le_min hle (mul_le_of_le_one_left hp.le (hone u (by linarith)))

end RulerInterval.Critical
#print axioms RulerInterval.Critical.Profile.floor_bound
