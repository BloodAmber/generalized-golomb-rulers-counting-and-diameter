import Counting.Relative.JointFinite

noncomputable section
namespace RulerInterval.Relative.Joint
open Greedy LMTransfer Finset Real Filter Topology
open LMScale (base base_pow base_large classes entropy_gap free_count)
variable {K t : ℕ}

def intensity (K : ℕ) := 1/(64*log K)

lemma ready (hk : 30 ≤ K) (hl : 12000000 ≤ log K) :
    intensity K * (2 + 4*log ((K:ℝ)+K^3)) ≤ 1/2 := by
  have hK : 30 ≤ (K:ℝ) := by exact_mod_cast hk
  have hh : (K:ℝ)+K^3 ≤ (K:ℝ)^4 := by
    have h := pow_le_pow_right₀ (show 1 ≤ (K:ℝ) by linarith) (by decide : 1 ≤ 3)
    rw [pow_one] at h
    nlinarith [mul_le_mul_of_nonneg_right hK (show 0 ≤ (K:ℝ)^3 by positivity)]
  have h := log_le_log (by positivity) hh
  rw [log_pow] at h
  norm_num at h
  rw [intensity,div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
  linarith

lemma cost (hk : 30 ≤ K) (hl : 12000000 ≤ log K) :
    2*K*log K + 2 + ((K:ℝ)+3)*(2*exp (tax K (intensity K))) + 50*base K^222 ≤
      intensity K*((K:ℝ)^2/2) := by
  have hK : 30 ≤ (K:ℝ) := by exact_mod_cast hk
  have hx := base_large K hl
  have h1 : 1 ≤ base K := by nlinarith
  have hp : 0 < log K := by linarith
  have hu : 0 < intensity K := by unfold intensity; positivity
  have hlog : log K ≤ base K := by nlinarith
  have he := base_pow K (by omega)
  have hsmall : (K:ℝ)*log K ≤ base K^222 := by
    calc
      _ ≤ (K:ℝ)*base K := by gcongr
      _ = base K^121 := by rw [← he,pow_succ _ 120]
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  have hbig : 54*base K^222 ≤ intensity K*((K:ℝ)^2/4) := by
    rw [intensity,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have h : 54*64*4*log K ≤ base K^18 := by
      exact le_trans (by nlinarith : 54*64*4*log K ≤ base K) (le_self_pow₀ h1 (by decide))
    have e : base K^222*base K^18 = (K:ℝ)^2 := by
      rw [← pow_add,show 222+18 = 120*2 by decide,pow_mul,he]
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ base K^222 by positivity)]
  rw [tax,exp_log (by positivity)]
  have hprice : ((K:ℝ)+3)*(2*(intensity K*K/32)) ≤ intensity K*((K:ℝ)^2/4) := by
    nlinarith [mul_nonneg (show 0 ≤ (K:ℝ)-1 by linarith)
      (show 0 ≤ intensity K*K by positivity)]
  linarith [one_le_pow₀ (n:=222) h1]

theorem relative (hk : 30 ≤ K) (hl : 12000000 ≤ log K) (ht : t ≤ K) :
    let m := K*(K+1)/2+t
    let S := greedySum lmCap (K+1) t
    |approx K m S / (2*(Marks.rulers m).ncard) - 1| ≤ exp (-(10*base K^222)) := by
  intro m S
  have hs : m*(K+2) ≤ K^3 := by
    have h : 2*m ≤ K*(K+1)+2*K := by unfold m; omega
    nlinarith [Nat.mul_le_mul_right (K+2) h,Nat.mul_le_mul_right (K^2) hk,
      Nat.mul_le_mul_right K hk]
  have hu : 0 < intensity K := by
    unfold intensity
    have : 0 < log K := by linarith
    positivity
  obtain ⟨hc,hgap⟩ := entropy_gap ht hk hl
  have he : N m S = 2*(classes K t).card := by
    unfold m S
    rw [size,greedy_layer,List.toFinset_card_of_nodup (ExactRuler.no_duplicates _ _ _),
      free_count (by omega)]
  have hcn : (classes K t).card ≤ N m S := by omega
  have hp : 0 < N m S := lt_of_lt_of_le (Nat.cast_pos.mp hc) hcn
  have ho : N m S = 2*(Marks.rulers m).ncard := greedy_count (K:=K) (t:=t) (by omega) hp
  have ha : 0 < (N m S:ℝ) := Nat.cast_pos.mpr hp
  have hr : (2:ℝ)*(Marks.rulers m).ncard = (N m S:ℝ) := by rw [ho]; norm_cast
  rw [hr,div_sub_one ha.ne',abs_div,abs_of_pos ha,div_le_iff₀ ha]
  apply (finite (by omega) hu (ready hk hl) (show m = K*(K+1)/2+t from rfl) hs).trans
  have hprice := price_bound (tax K (intensity K)) ht
  have hle := log_le_log hc (Nat.cast_le.mpr hcn)
  have hp' := mul_pos (price_pos (tax K (intensity K)) (K+2))
    (product_pos (tax K (intensity K)) (greedyList lmCap (K+1) t))
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_div hp'.ne' (exp_pos _).ne',
    log_mul (exp_pos _).ne' ha.ne',log_exp,log_exp,log_pow,log_pow]
  push_cast
  linarith [hgap.2,cost hk hl]

theorem ratio_limit (t : ℕ → ℕ) (ht : ∀ᶠ K in atTop, t K ≤ K) :
    Tendsto (fun K : ℕ => approx K (K*(K+1)/2+t K) (greedySum lmCap (K+1) (t K)) /
      (2*(Marks.rulers (K*(K+1)/2+t K)).ncard)) atTop (𝓝 1) := by
  have he := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (((tendsto_pow_atTop (by decide : (222:ℕ) ≠ 0)).comp base_limit).const_mul_atTop
      (by norm_num : (0:ℝ)<10)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop 30,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 12000000),ht,he.eventually (gt_mem_nhds hε)] with K hk hl ht' hh
  rw [Real.dist_eq]
  exact (relative hk hl ht').trans_lt hh

end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.relative
#print axioms RulerInterval.Relative.Joint.ratio_limit
