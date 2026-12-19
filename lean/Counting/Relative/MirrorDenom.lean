import Counting.Relative.MirrorPrice

noncomputable section
namespace RulerInterval.Relative
open Finset Real Greedy Filter Topology
variable {K S : ℕ}

lemma inner_layer (hk : 30 ≤ K) : layer (1/2) (innerSize K) = K := by
  have ha : (K:ℝ)^3 < 6*(innerSize K:ℝ) := by
    exact_mod_cast (show K^3 < 6*innerSize K by unfold innerSize; omega)
  have hb : 6*(innerSize K:ℝ) ≤ (K:ℝ)^3+6 := by
    exact_mod_cast (show 6*innerSize K ≤ K^3+6 by unfold innerSize; omega)
  have hr : 30 ≤ (K:ℝ) := by exact_mod_cast hk
  let k := layer (1/2) (innerSize K)
  obtain ⟨h1,h2⟩ := layer_bracket (by norm_num : (0:ℝ)<1/2) (innerSize K)
  change k = K
  rcases lt_trichotomy k K with h|h|h
  · have hle : (k:ℝ)+1 ≤ K := by exact_mod_cast h
    linarith [pow_le_pow_left₀ (by positivity) hle 3]
  · exact h
  · have hle : (K:ℝ)+1 ≤ k := by exact_mod_cast h
    nlinarith [pow_le_pow_left₀ (by positivity) hle 3]

lemma inner_limit : Tendsto innerSize atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_id
  filter_upwards [eventually_ge_atTop 30] with k hk
  change k ≤ innerSize k
  have he := (inner_bounds hk).1
  have hr : (30:ℝ) ≤ k := by exact_mod_cast hk
  apply Nat.cast_le (α:=ℝ) |>.mp
  nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg (k:ℝ))]

lemma symmetric_pos (hk : 30 ≤ K) (h : band K S) : 0 < (symmetric S : ℝ) := by
  have hr : 30 ≤ (K:ℝ) := by exact_mod_cast hk
  have hs : 2 ≤ (S:ℝ) := by nlinarith [h.1,show 0 ≤ (K:ℝ)^3 by positivity]
  apply Nat.cast_pos.mpr
  rw [← pal_card]
  exact card_pos.mpr ⟨_,reflected (g:=[]) (by simp) (by simp [segSums])
    (by have : 2 ≤ S := by exact_mod_cast hs
        simpa)⟩

theorem mirror_floor : ∀ᶠ K : ℕ in atTop, ∀ S, band K S →
    exp (mainTerm (1/2) K - 4*loss K) ≤ (symmetric S:ℝ) := by
  filter_upwards [eventually_ge_atTop 30,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 12000000),
    inner_limit.eventually (lower_precision (by norm_num : (0:ℝ)<1/2) half_envelopes.1)]
    with K hk hl hf
  intro S h
  change 12000000 ≤ log K at hl
  have hp : 0 < log K := by linarith
  rw [← log_le_log_iff (exp_pos _) (symmetric_pos hk h),log_exp]
  rw [inner_layer hk] at hf
  specialize hf (1/log K) (by rw [div_mul_eq_mul_div,one_mul,one_le_div hp]; linarith)
  have he : 1/2*(1/log K)*(K:ℝ)^2 = loss K/2 := by unfold loss; ring
  linarith [(mirror_logs hk h).1,(loss_bounds hk hl).2.1]

end RulerInterval.Relative
#print axioms RulerInterval.Relative.mirror_floor
