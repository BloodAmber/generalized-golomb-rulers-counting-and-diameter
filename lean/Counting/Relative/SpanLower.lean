import Counting.Relative.ScaleTail
import Counting.Relative.SpanOrbits

noncomputable section
namespace RulerInterval.Relative
open Greedy Finset Real LMTransfer
open LMScale (base base_large base_pow entropy_gap classes free_count leading denom_bounds)
variable {K m t : ℕ}

lemma span_width (hk : 30 ≤ K) (ht : t ≤ K) :
    (greedySum lmCap (K+1) t:ℝ) ≤ width K := by
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hb : 3*(greedySum lmCap (K+1) t) ≤ K*(K+1)*(K+2)+3*K*(K+2) := by
    rw [greedySum_lmCap_eq]
    have := Nat.div_mul_le_self (K*(K+1)*(K+2)) 3
    linarith [Nat.mul_le_mul_right (K+2) ht]
  have h : 3*(greedySum lmCap (K+1) t:ℝ) ≤ (K:ℝ)*(K+1)*(K+2)+3*K*(K+2) :=
    by exact_mod_cast hb
  unfold width
  nlinarith

lemma scale_loss (hk : 30 ≤ K) (hl : 12000000 ≤ log K) :
    base K^222 ≤ loss K := by
  have hx : 1 ≤ base K := by nlinarith [base_large K hl]
  have hlog : log K ≤ base K := by nlinarith [base_large K hl]
  rw [loss,le_div_iff₀ (by linarith : 0 < log K)]
  apply (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ base K^222)).trans
  rw [← pow_succ,← base_pow K (by omega),← pow_mul]
  exact pow_le_pow_right₀ hx (by decide)

lemma span_lower (hk : 30 ≤ K) (hl : 12000000 ≤ log K) (ht : t ≤ K)
    (hm : m = K*(K+1)/2+t) :
    exp (mainTerm 1 K-70*loss K) ≤ (N m (greedySum lmCap (K+1) t):ℝ) := by
  obtain ⟨hc,hgap⟩ := entropy_gap ht hk hl
  have hcn : (classes K t).card ≤ N m (greedySum lmCap (K+1) t) := by
    rw [hm,size,greedy_layer,List.toFinset_card_of_nodup (ExactRuler.no_duplicates _ _ _),
      free_count (by omega)]
    omega
  apply le_trans _ (Nat.cast_le.mpr hcn)
  rw [← le_log_iff_exp_le hc]
  have hs := (inventory_size (by omega) ht hm).2.1
  have hlog := log_le_log (show 0 < (K:ℝ)^2 by positivity) hs
  rw [log_pow,Nat.cast_ofNat] at hlog
  have hb : mainTerm 1 K ≤ leading m := by
    unfold mainTerm leading
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*log K-1 by linarith)]
  linarith [(abs_le.mp (denom_bounds hk ht hm)).1, hgap.2, scale_loss hk hl,
    (loss_bounds hk hl).1,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) K)]

end RulerInterval.Relative
#print axioms RulerInterval.Relative.span_lower
