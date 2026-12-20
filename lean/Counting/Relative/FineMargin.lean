import Counting.Relative.FineTest

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S : ℕ}

theorem pass {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, let K := layer 1 n
    ∀ H : ℕ, ε*scale K ≤ H → 2*(6*K) ≤ H ∧ 2 ≤ margin n H := by
  have hh := layer_limit one_pos
  have ht := (((Critical.rate_limit one_pos 0).add (log_limit.inv_tendsto_atTop.const_mul 5)).comp hh).sub
    third_limit
  rw [div_one,mul_zero,zero_div,add_zero,mul_zero,add_zero,sub_self] at ht
  filter_upwards [hh.eventually (eventually_ge_atTop 30),hh.eventually Layers.Scale.positive,
    ((unit_limit 2).comp hh).eventually (eventually_ge_atTop (12/ε)),
    (large_scale.comp hh).eventually (eventually_ge_atTop 2),
    ht.eventually (gt_mem_nhds (show (0:ℝ) < ε/6 by positivity))] with n hk hp hu hs ht'
  intro K H hH
  have hp' : 0 < (K:ℝ) := hp.1
  have hl : 0 < log K := hp.2
  have hb : 0 < loss K := by unfold loss; positivity
  have hw : scale K = (K:ℝ)*unit 2 K := by unfold scale loss unit; ring
  have h0 : 2*(6*K) ≤ H := by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply le_trans _ hH
    rw [hw]
    push_cast
    change 12/ε ≤ unit 2 K at hu
    linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp hu) hp'.le]
  refine ⟨h0,?_⟩
  have hy := log_le_log (Deletion.positive_count n lmCap) (sandwich hk h0)
  change Critical.rate 1 0 K + 5*(log K)⁻¹ -
    (log (sets n lmCap).card-mainTerm 1 K)/loss K < ε/6 at ht'
  have ht'' := mul_lt_mul_of_pos_right ht' hb
  rw [sub_mul,div_mul_cancel₀ _ hb.ne'] at ht''
  have hq := mul_le_mul_of_nonneg_right hH hl.le
  rw [mul_assoc,scale,div_mul_cancel₀ _ hl.ne'] at hq
  change 2 ≤ scale K at hs
  change 2 ≤ log (total H n) - (estimate K H + 2*scale K)
  unfold estimate scale
  unfold scale at hs
  simp only [div_eq_mul_inv] at ht'' hs ⊢
  linarith only [ht'',hs,hq,hy]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.pass
