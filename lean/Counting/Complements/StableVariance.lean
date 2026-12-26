import Counting.Complements.StablePoint

namespace ComplementPairs.Stage.Threshold
open Polynomial Adjacency Greedy Real
noncomputable section

def squares (Q : Multiset ℝ) := (Q.map (fun p => p^2)).sum

lemma log_defect {p : ℝ} (h : 0 ≤ p) (hu : p ≤ 1) :
    1-p ≤ exp (-p-p^2/4) := by
  have h1 : 0 ≤ 1-p/2 := by linarith
  have h2 : 0 ≤ 1-p^2/4 := by nlinarith
  have h3 : (1-p/2)^2 ≤ exp (-p) := by
    rw [show -p = 2*(-p/2) by ring,two_mul,exp_add,← sq]
    exact pow_le_pow_left₀ h1 (by linarith [add_one_le_exp (-p/2)]) 2
  rw [sub_eq_add_neg (-p),exp_add]
  apply le_trans _ (mul_le_mul h3 (show 1-p^2/4 ≤ exp (-(p^2/4)) by
    linarith [add_one_le_exp (-(p^2/4))]) h2 (exp_pos _).le)
  nlinarith [mul_nonneg (sq_nonneg p) (show 0 ≤ 1-(1-p/2)^2 by nlinarith)]

lemma void_upper {Q : Multiset ℝ} (hq : probs Q) :
    (pg Q).coeff 0 ≤ exp (-Q.sum-squares Q/4) := by
  induction Q using Multiset.induction_on with
  | empty => simp [pg,squares]
  | @cons p Q ih =>
    obtain ⟨hp,hu⟩ := hq p (by simp)
    have he : probs Q := fun x hx => hq x (by simp [hx])
    rw [pg_coeff,coeff_mul_X_zero,mul_zero,add_zero,Multiset.sum_cons,
      show squares (p ::ₘ Q) = p^2+squares Q by simp [squares],
      show -(p+Q.sum)-(p^2+squares Q)/4 = (-p-p^2/4)+(-Q.sum-squares Q/4) by ring,exp_add]
    exact mul_le_mul (log_defect hp hu) (ih he) (pg_nn he _) (exp_pos _).le

theorem variance_budget {K t : ℕ} (hk : 2 ≤ K) (ht : t ≤ K)
    (hn : 0 < (validWords (K+2) (gaps K t)).length) :
    ∃ Q, probs Q ∧ poly (K+2) t (validWords (K+2) (gaps K t)) = pg Q ∧
      Q.sum = expected K t - t ∧ squares Q ≤ 4*(10+8*log K) ∧
      (K:ℝ)-5*(10+8*log K) ≤ Q.sum-squares Q ∧ Q.sum-squares Q ≤ K := by
  have hs := sorted K t
  have hp := greedyList_pos lmCap (K+1) t
  have hc : (gaps K t).count (K+2) = t := by simp [gaps,greedyList_count,greedyCount]
  obtain ⟨Q,hQ,he,hh⟩ := residual hs hp hn
  rw [hc] at he hh
  change Q.sum = expected K t - t at hh
  have hz := poly_extra hs hp hn 0
  rw [hc,he,← coeff_zero_eq_eval_zero] at hz
  have hv := void_upper hQ
  rw [hz] at hv
  have hu := exp_le_exp.mp ((void_bound (by omega) hn).trans hv)
  have hl : 0 ≤ squares Q := by
    apply Multiset.sum_nonneg
    intro x hx
    obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp hx
    exact sq_nonneg _
  obtain ⟨hm,hb⟩ := estimate hk ht hn
  exact ⟨Q,hQ,he,hh,by linarith,by linarith,by linarith⟩

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.variance_budget
