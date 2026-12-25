import Counting.Relative.BlockSlope

namespace RulerInterval.Relative.Fine
open Greedy Marks Layers Finset Real Filter Layers.Scale

def wide (n S : ℕ) := S < n ∧
  ((n-S:ℕ):ℝ) ≤ (layer 1 n:ℝ)^3/(4*(log (layer 1 n))^3)

theorem wide_comparison : ∀ᶠ n in atTop, ∀ S, wide n S →
    2 ≤ S ∧ n ≤ 2*S ∧ (intervals n:ℝ) ≤ directed S * exp (scale (layer 1 n)/2) := by
  have ht := layer_limit one_pos
  filter_upwards [block_slope (by norm_num : (0:ℝ) < 1/8) (by norm_num),
    (log_limit.comp ht).eventually (eventually_ge_atTop 4),
    ((unit_limit 1).comp ht).eventually (eventually_ge_atTop 10),
    ht.eventually (eventually_ge_atTop 2),eventually_ge_atTop 4]
    with n hc hl hu hk hn
  intro S hs
  let K := layer 1 n
  change 4 ≤ log K at hl
  change 10 ≤ unit 1 K at hu
  have hp : 0 < (K:ℝ) := Nat.cast_pos.mpr (show 0 < layer 1 n by omega)
  have hlog : 0 < log K := by linarith
  have hd : ((n-S:ℕ):ℝ) ≤ (K:ℝ)^3/(4*(log K)^3) := hs.2
  have hsmall : ((n-S:ℕ):ℝ) ≤ 1/8/6*n := by
    have hb : 1*(K:ℝ)^3/3 ≤ n := (layer_bracket one_pos n).1
    apply hd.trans
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hl 3)
      (Nat.cast_nonneg (α:=ℝ) n)]
  have hhalf : 2*(n-S) ≤ n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  refine ⟨by omega,by omega,(hc S hs.1 hsmall).2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply exp_le_exp.mpr
  have he : (K:ℝ)^3/(4*(log K)^3) * (log K/K) = scale K/4 := by
    unfold scale loss
    field_simp
    ring
  have hv : unit 1 K * unit 1 K = scale K := by unfold scale loss unit; ring
  have hx := mul_le_mul_of_nonneg_right hd (div_nonneg hlog.le hp.le)
  rw [he] at hx
  change (3/2+2*(1/8))*((n-S:ℕ):ℝ)*(log K/K) + 5*(1/8)*unit 1 K ≤ scale K/2
  nlinarith

end RulerInterval.Relative.Fine
