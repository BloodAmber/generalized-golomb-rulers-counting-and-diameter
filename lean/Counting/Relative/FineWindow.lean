import Counting.Relative.FineTest

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S L D : ℕ}

def window (K : ℕ) := ⌊(unit 2 K)^3/3⌋₊

lemma window_large : ∀ᶠ K in atTop, 8*K^2 ≤ window K := by
  filter_upwards [(unit_limit 6).eventually (eventually_ge_atTop 24)] with K hk
  apply Nat.le_floor
  push_cast
  rw [show unit 2 K ^ 3 = (K:ℝ)^2*unit 6 K by unfold unit; ring]
  linarith [mul_le_mul_of_nonneg_left hk (sq_nonneg (K:ℝ))]

lemma window_limit : Tendsto window atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_id
  filter_upwards [window_large] with K hk
  change K ≤ window K
  exact le_trans (by nlinarith : K ≤ 8*K^2) hk

lemma window_small (hl : 2 ≤ log K) : (window K:ℝ) ≤ (K:ℝ)^3/3 ∧
    (layer 1 (window K):ℝ) ≤ unit 2 K ∧ unit 2 K ≤ K := by
  have h : 0 ≤ unit 2 K := by unfold unit; positivity
  have hu : unit 2 K ≤ K := by
    unfold unit
    exact div_le_self (by positivity) (by nlinarith)
  have hf : (window K:ℝ) ≤ (unit 2 K)^3/3 := Nat.floor_le (by positivity)
  refine ⟨hf.trans (by gcongr),?_,hu⟩
  have hb := (layer_bracket one_pos (window K)).1.trans hf
  by_contra! hh
  linarith [pow_lt_pow_left₀ hh h (by decide : 3 ≠ 0)]

lemma window_cost : ∀ᶠ K in atTop,
    log (sets (window K) lmCap).card ≤ scale K/4 := by
  filter_upwards [log_limit.eventually (eventually_ge_atTop 4),
    window_limit.eventually (RulerInterval.interval_count one_pos),
    (layer_limit one_pos |>.comp window_limit).eventually Layers.Scale.positive] with K hl hh hj
  let j := layer 1 (window K)
  have hp : 0 < (j:ℝ) := hj.1
  obtain ⟨_,hu,hv⟩ := window_small (K:=K) (by linarith)
  have hx := log_le_log hp (hu.trans hv)
  have hy := (abs_le.mp hh).2
  change log (sets (window K) lmCap).card - mainTerm 1 j ≤ 1*(j:ℝ)^2 at hy
  apply le_trans (b:=(unit 2 K)^2*log K)
  · apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hu 2) (by linarith : 0 ≤ log K))
    unfold mainTerm at hy
    linarith [sq_nonneg (j:ℝ),mul_le_mul_of_nonneg_left hx (sq_nonneg (j:ℝ)),
      mul_le_mul_of_nonneg_left hl (sq_nonneg (j:ℝ))]
  have hlp : 0 < log K := by linarith
  rw [show (unit 2 K)^2*log K = scale K/log K by unfold unit scale loss; field_simp; ring]
  exact div_le_div_of_nonneg_left (by unfold scale loss; positivity)
    (by norm_num) hl

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.window_cost
