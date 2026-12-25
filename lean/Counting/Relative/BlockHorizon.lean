import Counting.Relative.BlockDensity
import Counting.Relative.BlockCode

namespace RulerInterval.Relative.Fine
open Greedy Marks Layers Finset Real Filter Layers.Scale

lemma width_mono {s n : ℕ} (hs : s ≤ n) (hl : 1 ≤ log (layer 1 s)) :
    scale (layer 1 s) ≤ scale (layer 1 n) := by
  have h : layer 1 s ≤ layer 1 n := by
    unfold layer
    gcongr
  let j : ℝ := layer 1 s
  let k : ℝ := layer 1 n
  change 1 ≤ log j at hl
  have hj : 0 < j := by
    have hn : 0 ≤ j := Nat.cast_nonneg _
    by_contra! hh
    rw [le_antisymm hh hn,log_zero] at hl
    norm_num at hl
  have hjk : j ≤ k := Nat.cast_le.mpr h
  have hk := hj.trans_le hjk
  have hlog := hl.trans (log_le_log hj hjk)
  have hp : j / log j ≤ k / log k := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have ht := log_le_sub_one_of_pos (div_pos hk hj)
    rw [log_div hk.ne' hj.ne',le_sub_iff_add_le,le_div_iff₀ hj] at ht
    nlinarith [mul_nonneg (sub_nonneg.mpr hjk) (sub_nonneg.mpr hl)]
  have he (x : ℝ) : x^2/log x/log x = (x/log x)^2 := by ring
  unfold scale loss
  rw [he,he]
  exact pow_le_pow_left₀ (div_nonneg hj.le (by linarith)) hp 2

lemma span_horizon {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ S in atTop, ∀ n : ℕ, S < n → ∃ H : ℕ, H < S ∧
      2*(H:ℝ) ≤ δ*scale (layer 1 n) ∧ sumShort H S S ≤ 2 * directed S := by
  have hq : accurate margin := Eventually.of_forall fun _ _ _ => by simp
  have ht : Tendsto (fun S : ℕ => S+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have h := (layer_limit one_pos).comp ht
  filter_upwards [ht.eventually (choice_bound hq (half_pos hd)),ht.eventually (directed_error hq),
    final_span,(log_limit.comp h).eventually (eventually_ge_atTop 1),
    (large_scale.comp h).eventually (eventually_ge_atTop 0),
    ht.eventually (sparse_parameters (half_pos hd))]
    with S hc he hs hl hw hp
  intro n hn
  let H := stop margin (S+1)
  have hu : (H:ℝ)+1 ≤ δ/2*scale (layer 1 (S+1)) := hc.2
  have ha : 2*(H+1) ≤ S+1 := (hp (H+1) (by omega) (by push_cast; exact hu)).1
  refine ⟨H,by omega,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left (width_mono (s:=S+1) hn hl) hd.le]
  · have hb : exp (-(scale (layer 1 (S+1))/2)) ≤ 1 := exp_le_one_iff.mpr
      (by change 0 ≤ scale (layer 1 (S+1)) at hw; linarith)
    have hd' := (he S hs).2
    have : (sumShort H S S:ℝ) ≤ 2*directed S := by
      unfold H
      linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) (directed S))]
    exact_mod_cast this

end RulerInterval.Relative.Fine
