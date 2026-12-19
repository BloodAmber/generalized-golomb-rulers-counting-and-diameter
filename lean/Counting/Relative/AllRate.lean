import Counting.Relative.AllSizes

noncomputable section
namespace RulerInterval.Relative
open Greedy Finset Real LMTransfer Filter Topology

lemma absorb {K : ℝ} {m S : ℕ} (hk : 100000 ≤ K) (hl : 20 ≤ log K)
    (hm : (m:ℝ)+1 ≤ (K^2/2+4*K)) (hs : ((S+1:ℕ):ℝ) ≤ K^3/2) :
    let L := K^2/2*(log K-1)
    let f := exp ((S+1:ℝ)/K + ((m:ℝ)/2+2)*(1+log K))
    f ≤ exp (L-K^2/4) ∧ (m+1:ℝ)*exp (L-K^2/4) ≤ exp L * exp (-(K^2/8)) := by
  intro L f
  have hp : 0 < K := by linarith
  have h1 : (m:ℝ)/2+2 ≤ K^2/3 := by nlinarith
  have h2 : (S+1:ℝ)/K ≤ K^2/2 := by
    push_cast at hs
    rw [div_le_iff₀ hp]
    linarith
  constructor
  · unfold f L
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1+log K by linarith),
      mul_le_mul_of_nonneg_left hl (sq_nonneg K)]
  have h3 : (m+1:ℝ) ≤ exp (K^2/8) := by
    have ht : K^2 ≤ exp (K^2/8) := by
      rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,log_pow]
      norm_num
      nlinarith [small_log hk]
    exact le_trans (by nlinarith) ht
  apply (mul_le_mul_of_nonneg_right h3 (exp_pos _).le).trans
  rw [← exp_add,← exp_add]
  exact le_of_eq (congrArg exp (by ring))

theorem all_rate : ∀ᶠ K : ℕ in atTop, ∀ t ≤ K,
    let m := K*(K+1)/2+t
    let S := greedySum lmCap (K+1) t
    |(sumShort (cutoff K) m S:ℝ)/(2*allSizes m S)-1| ≤ exp (-((K:ℝ)^2/8)) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp small_error
  filter_upwards [eventually_ge_atTop 100000,eventually_ge_atTop B,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 12000000)] with K hk hb hl
  intro t ht m S
  change 12000000 ≤ log (K:ℝ) at hl
  have hk' : (100000:ℝ) ≤ K := by exact_mod_cast hk
  obtain ⟨hkm,_,hcap⟩ := inventory_size (by omega) ht (show m = _ from rfl)
  obtain ⟨hp,ha⟩ := abundant (by omega) ht hl (show m = _ from rfl) (hB m (hb.trans hkm))
  have hs := span_size hk ht
  obtain ⟨hf,he⟩ := absorb hk' (by linarith) hcap hs
  obtain ⟨hn,h1,h2⟩ := sandwich_all (H:=cutoff K) (S:=S) (by linarith : (1:ℝ) ≤ K) hcap
  have hu := tail_price hk' hs (le_refl (cutoff K))
  have hlow := ((le_log_iff_exp_le (Nat.cast_pos.mpr hp)).mp ha).trans hn
  have hpos := lt_of_lt_of_le (exp_pos _) hlow
  have hb' := he.trans (mul_le_mul_of_nonneg_right hlow (exp_pos _).le)
  have hu' := (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (m+1:ℝ))).trans hb'
  have hf' := (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (m+1:ℝ))).trans hb'
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hpos]
    unfold S at *
    linarith
  · rw [sub_le_iff_le_add,div_le_iff₀ hpos]
    unfold S at *
    linarith

end RulerInterval.Relative
#print axioms RulerInterval.Relative.all_rate
