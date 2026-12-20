import Counting.Relative.FineBudget

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S : ℕ}

variable {q : ℕ → ℕ → ℝ}

def tables (n J : ℕ) :=
  ∑ H ∈ range (J+1), (n+1)^3 * budget H

theorem small_tables {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ J : ℕ, (J:ℝ)+1 ≤ 1*scale (layer 1 n) →
      (J:ℝ)+1 ≤ ε/2/3*scale (layer 1 n) → (tables n J:ℝ) ≤ exp (ε*loss (layer 1 n)) := by
  have hh := layer_limit one_pos
  filter_upwards [small_states (ε/2),
    hh.eventually (eventually_ge_atTop 30),hh.eventually
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (28/ε))),
    (log_limit.comp hh).eventually (eventually_ge_atTop 12000000)] with n hb hk hu hl
  intro J h h2
  let K := layer 1 n
  specialize hb J h h2
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < (K:ℝ) := by linarith
  change 12000000 ≤ log K at hl
  have hl' : 0 < log K := by linarith
  have hm : (J:ℝ)+1 ≤ (K:ℝ)^2 := by
    apply le_trans h
    rw [one_mul,scale,div_le_iff₀ hl']
    apply (loss_bounds hk hl).2.2.trans
    nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (K:ℝ))]
  have hn : (n:ℝ)+1 ≤ (K:ℝ)^4 := by
    apply le_trans _ (width_le hk)
    have hN : (n:ℝ) ≤ 1*((K:ℝ)+1)^3/3 := (layer_bracket one_pos n).2
    unfold width
    nlinarith
  rw [tables]
  push_cast
  apply le_trans (b:=∑ _H ∈ range (J+1), ((K:ℝ)^4)^3 * exp (ε/2*loss K))
  · refine sum_le_sum fun H hH => ?_
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hn 3) (hb H (by
      exact Nat.le_of_lt_succ (mem_range.mp hH))) (by positivity) (by positivity)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (by positivity : 0 ≤ ((K:ℝ)^4)^3)) (exp_pos _).le)
  rw [show (K:ℝ)^2*(K^4:ℝ)^3 = K^14 by ring,
    ← exp_log (by positivity : 0 < (K:ℝ)^14),← exp_add,log_pow,exp_le_exp]
  push_cast
  change 28/ε ≤ (K:ℝ) at hu
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hu) hl'.le,
    mul_le_mul_of_nonneg_right (loss_bounds hk hl).1 he.le]

theorem all_tables (hq : accurate q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, (tables n (stop q n):ℝ) ≤ exp (ε*loss (layer 1 n)) := by
  filter_upwards [choice_bound hq one_pos,choice_bound hq (show 0 < ε/2/3 by positivity),
    small_tables he] with n h1 h2 h
  exact h _ h1.2 h2.2

theorem ratio_limit (hq : accurate q) :
    Tendsto (fun n => (total (stop q n) n:ℝ)/(sets n lmCap).card) atTop (𝓝 1) := by
  have ht := (tendsto_exp_neg_atTop_nhds_zero.comp (large_scale.comp (layer_limit one_pos))).const_add 1
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    ((relative hq).mono fun _ h => h.1) ((relative hq).mono fun _ h => h.2)

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.all_tables
#print axioms RulerInterval.Relative.Fine.ratio_limit
