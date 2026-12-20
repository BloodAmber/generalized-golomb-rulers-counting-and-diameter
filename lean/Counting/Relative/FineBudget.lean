import Counting.Relative.FineChoose

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S : ℕ}

variable {q : ℕ → ℕ → ℝ}

theorem small_states (ε : ℝ) :
    ∀ᶠ n in atTop, ∀ J : ℕ, (J:ℝ)+1 ≤ 1*scale (layer 1 n) →
      (J:ℝ)+1 ≤ ε/3*scale (layer 1 n) → ∀ H ≤ J, (budget H:ℝ) ≤ exp (ε*loss (layer 1 n)) := by
  have hh := layer_limit one_pos
  filter_upwards [hh.eventually (eventually_ge_atTop 30),(log_limit.comp hh).eventually
      (eventually_ge_atTop 12000000)] with n hk hl
  intro J h1 h2 H hH
  let K := layer 1 n
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < (K:ℝ) := by linarith
  change 12000000 ≤ log K at hl
  have hl' : 0 < log K := by linarith
  have hm : (H:ℝ)+1 ≤ (J:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hH 1
  have hu : (H:ℝ)+1 ≤ (K:ℝ)^2 := by
    apply le_trans (hm.trans h1)
    rw [one_mul,scale,div_le_iff₀ hl']
    apply (loss_bounds hk hl).2.2.trans
    nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (K:ℝ))]
  have hb := mul_le_mul_of_nonneg_right (hm.trans h2) hl'.le
  change ((H:ℝ)+1)*log K ≤ ε/3*(loss K/log K)*log K at hb
  rw [mul_assoc,div_mul_cancel₀ _ hl'.ne'] at hb
  have ht := log_le_log (by positivity : 0 < (H:ℝ)+1) hu
  rw [log_pow] at ht
  norm_num at ht
  change (↑(2^(H+1)*(H+1)^(H+1) : ℕ) : ℝ) ≤ exp (ε*loss K)
  push_cast
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_exp]
  push_cast
  have hlog : log 2 ≤ log (K:ℝ) := log_le_log (by norm_num) (by linarith)
  linarith only [hb,mul_le_mul_of_nonneg_left (add_le_add hlog ht)
    (by positivity : 0 ≤ (H:ℝ)+1)]

theorem state_bound (hq : accurate q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ H ≤ stop q n, (budget H:ℝ) ≤ exp (ε*loss (layer 1 n)) := by
  filter_upwards [choice_bound hq one_pos,choice_bound hq (show 0 < ε/3 by positivity),
    small_states ε] with n h1 h2 h
  exact h _ h1.2 h2.2

theorem exact_test :
    (∀ᶠ n in atTop, 1 ≤ (total (stop margin n) n:ℝ)/(sets n lmCap).card ∧
      (total (stop margin n) n:ℝ)/(sets n lmCap).card ≤ 1+exp (-scale (layer 1 n))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ H ≤ stop margin n,
      (budget H:ℝ) ≤ exp (ε*loss (layer 1 n)) := by
  have h : accurate margin := Eventually.of_forall fun _ _ _ => by simp
  exact ⟨relative h,fun _ he => state_bound h he⟩

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.state_bound
#print axioms RulerInterval.Relative.Fine.exact_test
