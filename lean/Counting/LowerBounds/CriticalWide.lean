import Counting.LowerBounds.CriticalFloor

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}

def wide (f : ℕ → ℕ) (i : ℕ) := min (f i) (2*i)

lemma Profile.wide_bound (hf : Profile f s) (hs : 0 < s) (hr : r < s) :
    ∀ᶠ K in atTop, ∀ i ≥ Deletion.threshold K, ∀ j : ℕ, j ≤ i → j ≤ 4*K →
      (1+Layers.Scale.slack K)*factor r K*j < (wide f i:ℝ) := by
  obtain ⟨u,hu,hv⟩ := exists_between (max_lt hs hr)
  obtain ⟨hu0,hu1⟩ := max_lt_iff.mp hu
  obtain ⟨v,hv',hw⟩ := exists_between hv
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.eventually (lt_mem_nhds hw))
  have ht := (((log_limit.inv_tendsto_atTop.const_mul (log 8)).add_const 1).pow 2).const_mul u
  rw [mul_zero,zero_add,one_pow,mul_one] at ht
  have hu' := (log_limit.inv_tendsto_atTop.const_mul 2).eventually
    (gt_mem_nhds (show 2*0 < u-r by linarith))
  filter_upwards [Deletion.threshold_bounds,Deletion.threshold_limit.eventually (eventually_ge_atTop N),
    ht.eventually (gt_mem_nhds hv'),positive,(unit_limit 2).eventually (eventually_gt_atTop 2),hu',
    (factor_limit u).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    (factor_limit r).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    (factor_limit r).eventually (lt_mem_nhds zero_lt_one)] with K hb hn hh hk hx hy h2 h3 h4
  intro i hi j hj hj'
  have hl := hk.2
  have h1 : unit 2 K/2 ≤ (i:ℝ) := hb.1.trans (Nat.cast_le.mpr hi)
  have hp : 0 < (i:ℝ) := by linarith
  have hz : 0 < log i := log_pos (by linarith)
  have hf' : (1+Layers.Scale.slack K)*factor r K < factor u K := by
    have hx' := mul_le_mul_of_nonneg_left h3.le (show 0 ≤ Layers.Scale.slack K by unfold Layers.Scale.slack; positivity)
    rw [add_mul,one_mul]
    apply (add_le_add_left hx' _).trans_lt
    unfold factor Layers.Scale.slack
    change 2*(log K)⁻¹ < u-r at hy
    rw [← div_eq_mul_inv,div_lt_iff₀ hl] at hy
    rw [show 1/(log K)^3*2 = (2/log K)/(log K)^2 by ring,add_assoc,← add_div]
    exact add_lt_add_left (div_lt_div_of_pos_right (by linarith [(div_lt_iff₀ hl).mpr hy]) (sq_pos_of_pos hl)) _
  have hm0 : 0 ≤ (1+Layers.Scale.slack K)*factor r K := by unfold Layers.Scale.slack; positivity
  rw [wide,Nat.cast_min,Nat.cast_mul,Nat.cast_ofNat]
  apply lt_min
  · by_cases he : i ≤ 8*K
    · have ha : u*(log i/log K)^2 ≤ v := by
        have h8 : (i:ℝ) ≤ 8*K := by exact_mod_cast he
        have hm := log_le_log hp h8
        rw [log_mul (by norm_num) hk.1.ne'] at hm
        have hle := div_le_div_of_nonneg_right hm hl.le
        rw [add_div,div_self hl.ne',div_eq_mul_inv] at hle
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 2) hu0.le).trans (le_of_lt hh)
      have hm : u*(log i/log K)^2 ≤ ((f i:ℝ)-i)*(log i)^2/i :=
        ha.trans (le_of_lt (hN i (hn.trans hi)))
      rw [le_div_iff₀ hp,div_pow,← mul_div_assoc,mul_div_right_comm u] at hm
      have hle : factor u K*i ≤ (f i:ℝ) := by
        unfold factor
        apply le_of_mul_le_mul_right _ (sq_pos_of_pos hz)
        linarith only [hm]
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hm0).trans_lt
        ((mul_lt_mul_of_pos_right hf' hp).trans_le hle)
    have hi' : (i:ℝ) < f i := by
      have ht' := (lt_div_iff₀ hp).mp (hN i (hn.trans hi))
      exact sub_pos.mp (pos_of_mul_pos_left (lt_trans (mul_pos (hu0.trans hv') hp) ht') (sq_nonneg _))
    exact ((mul_le_mul_of_nonneg_right (hf'.trans h2).le (Nat.cast_nonneg (α:=ℝ) j)).trans
      (by exact_mod_cast (show 2*j ≤ i by omega) : (2:ℝ)*j ≤ i)).trans_lt hi'
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hm0).trans_lt (mul_lt_mul_of_pos_right (hf'.trans h2) hp)

lemma Profile.uniform (hf : Profile f s) (hr : r < s) :
    ∀ᶠ K in atTop, ∀ i ≥ Deletion.threshold K, ∀ j : ℕ, j ≤ i → j ≤ 4*K →
      (1+Layers.Scale.slack K)*factor r K*j < (wide f i:ℝ) := by
  rcases lt_or_ge 0 s with hs|hs
  · exact hf.wide_bound hs hr
  filter_upwards [hf.floor_bound hs hr,(factor_limit r).eventually (lt_mem_nhds zero_lt_one),
    positive] with K h hk hp
  intro i hi j hj _
  have hl := hp.2
  have hm : 0 ≤ (1+Layers.Scale.slack K)*factor r K := by unfold Layers.Scale.slack; positivity
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hm).trans_lt
  exact (h i hi).trans_le (Nat.cast_le.mpr (min_le_min le_rfl (by omega)))

end RulerInterval.Critical
#print axioms RulerInterval.Critical.Profile.wide_bound
