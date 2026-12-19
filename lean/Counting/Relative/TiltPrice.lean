import Counting.Relative.RowTilt

noncomputable section
namespace RulerInterval.Relative
open Greedy Real RulerEntropy

lemma extra (u : ℝ) (d n : ℕ) (hn : n ≤ d) :
    log (product u (List.replicate n d)) ≤
      log (RulerEntropy.cost (List.replicate n d)) + 2*exp u := by
  have hp := price_pos u d
  have hq : 0 < (d:ℝ)+1 := by positivity
  have h := log_le_sub_one_of_pos (div_pos hp hq)
  rw [log_div hp.ne' hq.ne'] at h
  have hl := mul_le_mul_of_nonneg_right h hq.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hq.ne',one_mul] at hl
  have he : (d:ℝ)+1 ≤ price u d := by unfold price; linarith [exp_pos u]
  have hm := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ d+1 by exact_mod_cast hn.trans (Nat.le_succ _))
    (sub_nonneg.mpr (log_le_log hq he))
  simp [product,RulerEntropy.cost,log_pow]
  unfold price at *
  linarith

lemma add_cost (u : ℝ) (l r : List ℕ) :
    log (product u (l++r)) - log (RulerEntropy.cost (l++r)) =
      (log (product u l)-log (RulerEntropy.cost l)) + (log (product u r)-log (RulerEntropy.cost r)) := by
  have h1 : product u (l++r) = product u l * product u r := by simp [product]
  have h2 : RulerEntropy.cost (l++r) = RulerEntropy.cost l * RulerEntropy.cost r := by simp [RulerEntropy.cost]
  rw [h1,h2,log_mul (product_pos u l).ne' (product_pos u r).ne',
    log_mul (cost_pos l).ne' (cost_pos r).ne']
  ring

lemma prefix_price (u : ℝ) (j : ℕ) :
    log (product u (greedyPrefix lmCap j)) - log (RulerEntropy.cost (greedyPrefix lmCap j)) ≤
      j*(2*exp u) := by
  induction j with
  | zero => simp [product,RulerEntropy.cost,greedyPrefix]
  | succ j ih =>
    rw [greedyPrefix,add_cost,Nat.cast_succ]
    linarith [extra u (j+1) (lmCap (j+1)) (Nat.sub_le _ _)]

theorem price_bound (u : ℝ) {K t : ℕ} (ht : t ≤ K) :
    log (price u (K+2)*product u (greedyList lmCap (K+1) t)) ≤
      log (denom K t) + 2+(K+3:ℝ)*(2*exp u) := by
  have h := add_cost u (greedyPrefix lmCap (K+1)) (List.replicate t (K+1+1))
  have hh := prefix_price u (K+1)
  have ht' := extra u (K+1+1) t (by omega)
  rw [log_mul (price_pos _ _).ne' (product_pos _ _).ne',denom,
    log_mul (by positivity) (cost_pos _).ne',greedyList]
  have hu : log (price u (K+2)) ≤ log ((K:ℝ)+1) + 2 + 2*exp u := by
    have hd : 0 < (K:ℝ)+1 := by positivity
    have hr := log_le_sub_one_of_pos (div_pos (price_pos u (K+2)) hd)
    rw [log_div (price_pos _ _).ne' hd.ne'] at hr
    have hb : price u (K+2)/((K:ℝ)+1) ≤ 1+2+2*exp u := by
      rw [div_le_iff₀ hd,price]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (exp_pos u).le]
    linarith
  push_cast at hh ⊢
  linarith

end RulerInterval.Relative
#print axioms RulerInterval.Relative.price_bound
