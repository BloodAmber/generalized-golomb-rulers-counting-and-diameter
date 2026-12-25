import Counting.Relative.BlockHorizon

namespace RulerInterval.Relative.Fine
open Greedy Marks Layers Finset Real Filter Layers.Scale

lemma half_pal : ∀ᶠ n in atTop, ∀ S, S < n → n ≤ 2*S →
    (symmetric S:ℝ) ≤ directed S * exp (-(scale (layer 1 n)/2)) := by
  have ht : Tendsto (fun S : ℕ => S+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have h := layer_limit one_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp (final_span.and ((ht.eventually (pal_speed one_pos)).and
    ((h.comp ht).eventually (eventually_ge_atTop 2) |>.and
      ((log_limit.comp (h.comp ht)).eventually (eventually_ge_atTop 1)))))
  filter_upwards [eventually_ge_atTop (2*N),
    (log_limit.comp h).eventually (eventually_ge_atTop 5)] with n hn hl
  intro S hs hh
  obtain ⟨he,hp,hj,hlog⟩ := hN S (by omega)
  apply (hp S he).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply exp_le_exp.mpr
  let j := layer 1 (S+1)
  let K := layer 1 n
  have hu : j ≤ K := by
    unfold j K layer
    gcongr
    exact hs
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hk : (K:ℝ) ≤ 3*j := by
    have ha : 1*(K:ℝ)^3/3 ≤ n := (layer_bracket one_pos n).1
    have hb : ((S+1:ℕ):ℝ) ≤ 1*((j:ℝ)+1)^3/3 := (layer_bracket one_pos (S+1)).2
    push_cast at hb
    have hd : (n:ℝ) ≤ 2*S := by exact_mod_cast hh
    by_contra hlt'
    have hlt := lt_of_not_ge hlt'
    have hpow := pow_lt_pow_left₀ (show 2*((j:ℝ)+1) < K by linarith)
      (by positivity) (by decide : 3 ≠ 0)
    linarith [show 0 ≤ ((j:ℝ)+1)^3 by positivity]
  change 5 ≤ log K at hl
  change 1 ≤ log j at hlog
  change -1*loss j ≤ -(scale K/2)
  have hpos : 0 < log j := by linarith
  have hpos' : 0 < log K := by linarith
  have hm := log_le_log (show 0 < (j:ℝ) by linarith) (Nat.cast_le.mpr hu)
  have hb : loss K ≤ 9*loss j := by
    unfold loss
    rw [← mul_div_assoc]
    apply div_le_div₀ (by positivity) _ hpos hm
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) K) hk 2]
  have he' : 0 ≤ loss j := div_nonneg (sq_nonneg _) hpos.le
  have : scale K ≤ 2*loss j := (div_le_iff₀ hpos').mpr (by nlinarith)
  linarith

end RulerInterval.Relative.Fine
