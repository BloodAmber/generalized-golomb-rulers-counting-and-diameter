import Counting.Complements.StableResidual
import Counting.Optimal.FactorialLog

namespace ComplementPairs.Stage.Threshold
open Polynomial Adjacency Finset Greedy Real
noncomputable section

variable {K t j : ℕ}

lemma coeff_pass (T t j b : ℕ) (h : j+t ≤ b) (L : List (List ℕ)) :
    (poly T t L).coeff j ≤ ((passing T b L).length:ℝ)/L.length := by
  rw [poly,coeff_C_mul,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  induction L with
  | nil => simp [passing]
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons,coeff_add,coeff_X_pow,passing,List.filter_cons]
    unfold passing at ih
    split_ifs with h1 h2 <;> simp only [decide_eq_true_eq,excess,List.length_cons,Nat.cast_add,
      Nat.cast_one] at * <;> first | omega | linarith

def rate (K b : ℕ) : ℝ := b*log (K/(b:ℝ))+b-K

def fraction (K t : ℕ) : ℝ :=
  let L := validWords (K+2) (gaps K t)
  ((passing (K+2) (K+1) L).length:ℝ)/L.length

theorem point_lower (hk : 0 < K)
    (hn : 0 < (validWords (K+2) (gaps K t)).length)
    (hj : j+t ≤ K+1) (hm : (j:ℝ) ≤ expected K t - t) :
    exp (-(K:ℝ)) * (expected K t - t)^j / j.factorial ≤ fraction K t := by
  have hs := sorted K t
  have hp := greedyList_pos lmCap (K+1) t
  have hc : (gaps K t).count (K+2) = t := by simp [gaps,greedyList_count,greedyCount]
  obtain ⟨Q,hQ,he,hh⟩ := residual hs hp hn
  rw [hc] at he hh
  change Q.sum = expected K t - t at hh
  have hz := poly_extra hs hp hn 0
  rw [hc,he,← coeff_zero_eq_eval_zero] at hz
  apply le_trans _ (coeff_pass (K+2) t j (K+1) hj (validWords (K+2) (gaps K t)))
  rw [he,← hh]
  apply le_trans _ (lower_coeff hQ j (by rwa [hh]))
  have hu : 0 ≤ Q.sum := by rw [hh]; exact (Nat.cast_nonneg j).trans hm
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (hz.symm ▸ void_bound hk hn) (by positivity)

lemma log_point (K j : ℕ) (hj : 1 ≤ j) {μ : ℝ} (hm : (j:ℝ) ≤ μ) :
    exp (j*log (μ/j)+j-K-1-log j) ≤ exp (-(K:ℝ))*μ^j / j.factorial := by
  have hp : (0:ℝ) < j := by positivity
  have hu : 0 < μ := hp.trans_le hm
  rw [← log_le_log_iff (by positivity) (by positivity),log_exp,log_div hu.ne' hp.ne',log_div (by positivity)
    (by positivity),log_mul (by positivity) (by positivity),log_exp,log_pow]
  linarith [LMScale.raw_upper j hj]

lemma rate_nonpos (K b : ℕ) (hk : 0 < K) (hb : 1 ≤ b) : rate K b ≤ 0 := by
  have h := log_le_sub_one_of_pos (show 0 < K/(b:ℝ) by positivity)
  have e : (b:ℝ)*(K/(b:ℝ)) = K := by field_simp
  unfold rate
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b)]

theorem matched (hk : 2 ≤ K) (ht : t ≤ K) (ht' : 1 ≤ t)
    (hn : 0 < (validWords (K+2) (gaps K t)).length) :
    let b := K+1-t
    exp (rate K b - (12+9*log K)) ≤ fraction K t ∧
    fraction K t ≤ exp (rate K b + (10+8*log K)) := by
  let b := K+1-t
  have hb : 1 ≤ b := by unfold b; omega
  have hb' : b ≤ K := by unfold b; omega
  have hK : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hL : 0 ≤ log K := log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
  have hbK : (b:ℝ) ≤ K := by exact_mod_cast hb'
  have hB : (0:ℝ) < b := by positivity
  have h0 := rate_nonpos K b (by omega) hb
  let μ := expected K t - t
  obtain ⟨hl,hu⟩ := estimate hk ht hn
  have hlo : (K:ℝ)- (10+8*log K) ≤ μ := by unfold μ; linarith
  have hup : μ ≤ K := by unfold μ; linarith
  have hμ : 0 ≤ μ := by
    obtain ⟨Q,hQ,_,hs⟩ := residual (sorted K t) (greedyList_pos _ _ _) hn
    have hc : (gaps K t).count (K+2) = t := by simp [gaps,greedyList_count,greedyCount]
    rw [hc] at hs
    change Q.sum = μ at hs
    rw [← hs]
    exact Multiset.sum_nonneg (fun p hp => (hQ p hp).1)
  constructor
  · by_cases h : (b:ℝ) ≤ μ
    · apply le_trans _ (point_lower (by omega) hn (j:=b) (by unfold b; omega) h)
      apply le_trans _ (log_point K b hb h)
      apply exp_le_exp.mpr
      have hp := hB.trans_le h
      have ha := log_le_sub_one_of_pos (show 0 < (K:ℝ)/μ by positivity)
      have h1 := mul_le_mul_of_nonneg_left ha hB.le
      have h2 := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ((one_le_div hp).mpr hup))
      have h3 : μ*((K:ℝ)/μ) = K := by field_simp
      rw [log_div hK.ne' hp.ne'] at h1
      change rate K b - _ ≤ _
      rw [rate,log_div hK.ne' hB.ne',log_div hp.ne' hB.ne']
      linarith [log_le_log hB hbK]
    · let j := ⌊μ⌋₊
      have hj : (j:ℝ) ≤ μ := Nat.floor_le hμ
      have hj' : μ < (j:ℝ)+1 := Nat.lt_floor_add_one μ
      have hjb : j ≤ b := by exact_mod_cast (show (j:ℝ) ≤ b by linarith)
      apply le_trans _ (point_lower (by omega) hn (j:=j) (by unfold b at hjb; omega) hj)
      by_cases hz : j = 0
      · rw [hz,Nat.factorial_zero,Nat.cast_one,div_one,pow_zero,mul_one]
        rw [hz,Nat.cast_zero] at hj'
        apply exp_le_exp.mpr
        change rate K b - _ ≤ _
        linarith
      apply le_trans _ (log_point K j (by omega) hj)
      apply exp_le_exp.mpr
      have hp : (0:ℝ) < j := by positivity
      have h1 := log_nonneg ((one_le_div hp).mpr hj)
      change rate K b - _ ≤ _
      linarith [log_le_log hp (hj.trans hup),mul_nonneg hp.le h1]
  · apply le_trans (poisson_tail hk ht ht' hn)
    apply exp_le_exp.mpr
    have he : (b:ℝ) = (K:ℝ)+1-t := by unfold b; rw [Nat.cast_sub (by omega)]; push_cast; rfl
    change price K t ≤ rate K b + _
    simp only [price,rate,← he]
    nlinarith [mul_nonneg (div_nonneg hB.le hK.le) (show 0 ≤ 2+8*(1+log K) by positivity)]

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.matched
