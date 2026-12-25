import Counting.Relative.BlockCost
import Counting.Relative.BlockFactor

namespace RulerInterval.Relative.Fine
open Greedy Marks Layers Finset Real Filter Layers.Scale

theorem block_slope {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∀ᶠ n in atTop, ∀ S : ℕ, S < n → ((n-S:ℕ):ℝ) ≤ δ/6*n →
      (directed S:ℝ) ≤ intervals n ∧
      (intervals n:ℝ) ≤ directed S * exp
        ((3/2+2*δ)*((n-S:ℕ):ℝ)*(log (layer 1 n)/layer 1 n) + 5*δ*unit 1 (layer 1 n)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (span_horizon hd)
  have h := layer_limit one_pos
  filter_upwards [block_density hd,block_cost_bound hd hd',eventually_ge_atTop (2*N+4),
    h.eventually (eventually_ge_atTop 18),(log_limit.comp h).eventually (eventually_ge_atTop 1)]
    with n hb hc hn hk hl
  intro S hs hr
  have hsmall : 2*(n-S) ≤ n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α:=ℝ) n)]
  obtain ⟨H,hh,hu,hD⟩ := hN S (by omega) n hs
  let K := layer 1 n
  change 18 ≤ K at hk
  change 1 ≤ log K at hl
  have hw : scale K ≤ (n:ℝ)/6 := by
    have hk' : (18:ℝ) ≤ K := by exact_mod_cast hk
    have hbr : 1*(K:ℝ)^3/3 ≤ n := (layer_bracket one_pos n).1
    have h2 : scale K ≤ (K:ℝ)^2 := by
      unfold scale loss
      exact (div_le_self (div_nonneg (sq_nonneg _) (by linarith)) hl).trans
        (div_le_self (by positivity) hl)
    nlinarith [mul_le_mul_of_nonneg_right hk' (sq_nonneg (K:ℝ))]
  let w := n-S+2*H
  have hw' : (w:ℝ) ≤ ((n-S:ℕ):ℝ) + δ*scale K := by
    unfold w
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact add_le_add_left hu _
  have hbound : (w:ℝ) ≤ δ/(2+δ)*n := by
    calc
      _ ≤ δ/3*n := by linarith [mul_le_mul_of_nonneg_left hw hd.le]
      _ ≤ _ := by gcongr; linarith
  obtain ⟨m,hm,hA⟩ := hb w (by unfold w; omega) hbound
  refine ⟨Nat.cast_le.mpr (slice_le hs),?_⟩
  apply (block_factor (K:=K) (by omega) (by omega) hs hh rfl hA hD).trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hc _ w m hw' hm)) (Nat.cast_nonneg _)

end RulerInterval.Relative.Fine

#print axioms RulerInterval.Relative.Fine.block_slope
