import Diameter.Scaling.BandGrowth
import Diameter.Superlinear.LayerReduction

namespace Sharpness

open Filter Real Topology

def middle (K i : ℕ) : Prop := K ≤ 4*i ∧ 3*i ≤ K

theorem complement_gap {p c : ℝ} {f : ℕ → ℕ} (hp : 1 < p) (hc : 0 < c)
    (hf : Superlinear.Growth f p c) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ K : ℕ in Filter.atTop, ∀ i : ℕ, middle K i →
      a*(K:ℝ)^p ≤ (f i:ℝ) ∧ (f i:ℝ)+a*(K:ℝ)^p ≤ (f (K+1-i):ℝ) := by
  refine ⟨(1/4 : ℝ) * c * (1/4 : ℝ)^p, by positivity, ?_⟩
  have hlo := hf.eventually (lt_mem_nhds (show (3/4 : ℝ) * c < c by linarith))
  have hhi := hf.eventually (gt_mem_nhds (show c < (5/4 : ℝ) * c by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlo.and hhi)
  have h2p : (2 : ℝ) ≤ (2 : ℝ)^p := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp.le
  filter_upwards [eventually_ge_atTop (4 * N + 4)] with K hK i ⟨hi1, hi2⟩
  have hiN : N ≤ i := by omega
  have hi0 : 0 < i := by omega
  have hcomp_ge : 2 * i ≤ K + 1 - i := by omega
  have hcompN : N ≤ K + 1 - i := by omega
  have hcomp0 : 0 < K + 1 - i := by omega
  have hfi_lo : (3/4 : ℝ) * c * (i : ℝ)^p ≤ (f i : ℝ) := by
    have hpos : (0 : ℝ) < (i : ℝ)^p := by positivity
    exact ((lt_div_iff₀ hpos).mp (hN i hiN).1).le
  have hfi_hi : (f i : ℝ) ≤ (5/4 : ℝ) * c * (i : ℝ)^p := by
    have hpos : (0 : ℝ) < (i : ℝ)^p := by positivity
    exact ((div_lt_iff₀ hpos).mp (hN i hiN).2).le
  have hfc_lo : (3/4 : ℝ) * c * ((K + 1 - i : ℕ) : ℝ)^p ≤ (f (K + 1 - i) : ℝ) := by
    have hpos : (0 : ℝ) < ((K + 1 - i : ℕ) : ℝ)^p := by positivity
    exact ((lt_div_iff₀ hpos).mp (hN (K + 1 - i) hcompN).1).le
  have hKi : (1/4 : ℝ)^p * (K : ℝ)^p ≤ (i : ℝ)^p := by
    rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg K)]
    have hK4 : (1/4 : ℝ) * (K : ℝ) ≤ (i : ℝ) := by
      have : (K : ℝ) ≤ 4 * (i : ℝ) := by exact_mod_cast hi1
      linarith
    exact Real.rpow_le_rpow (by positivity) hK4 (by linarith)
  have ha_le : (1/4 : ℝ) * c * (1/4 : ℝ)^p * (K : ℝ)^p ≤ (1/4 : ℝ) * c * (i : ℝ)^p := by
    have : (1/4 : ℝ) * c * (1/4 : ℝ)^p * (K : ℝ)^p = (1/4 : ℝ) * c * ((1/4 : ℝ)^p * (K : ℝ)^p) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hKi (by positivity)
  refine ⟨?_, ?_⟩
  · have hpos : (0 : ℝ) ≤ c * (i : ℝ)^p := by positivity
    linarith
  · have h2i : (2 : ℝ)^p * (i : ℝ)^p ≤ ((K + 1 - i : ℕ) : ℝ)^p := by
      rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg i)]
      have : (2 : ℝ) * (i : ℝ) ≤ ((K + 1 - i : ℕ) : ℝ) := by exact_mod_cast hcomp_ge
      exact Real.rpow_le_rpow (by positivity) this (by linarith)
    have hstep1 : (f i : ℝ) + (1/4 : ℝ) * c * (1/4 : ℝ)^p * (K : ℝ)^p ≤
        (3/4 : ℝ) * c * (2 * (i : ℝ)^p) := by
      linarith
    have hstep2 : (3/4 : ℝ) * c * (2 * (i : ℝ)^p) ≤ (3/4 : ℝ) * c * ((2 : ℝ)^p * (i : ℝ)^p) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right h2p (by positivity)
    have hstep3 : (3/4 : ℝ) * c * ((2 : ℝ)^p * (i : ℝ)^p) ≤
        (3/4 : ℝ) * c * ((K + 1 - i : ℕ) : ℝ)^p :=
      mul_le_mul_of_nonneg_left h2i (by positivity)
    linarith

#print axioms complement_gap

end Sharpness
